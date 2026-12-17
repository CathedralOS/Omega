use super::source_request;
use crate::frontend_fixture::{Lexer, parse_syntax_trees_with_id};
use crate::resolver::{ResolutionRequest, resolve_complete};
use crate::side_table::resolve_to_side_table;
use crate::source_inputs::SourceMap;
use std::path::PathBuf;
use std::sync::Arc;
use symbol_resolved_trees::side_table::{CallRouteKind, ResolveRefusalKind};
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::Item;
use syntax_trees::statement::StatementNode;

#[test]
fn side_table_populates_items_types_locals_expressions_and_agrees_with_legacy() {
    let source = "
        data Point { x: i32; y: i32; }
        data AliasPoint = Point;
        const ORIGIN_X: i32 = 0i32;

        machine add_points(first: Point, second: AliasPoint) -> i32 {
            let sum_x: i32 = first.x + second.x + ORIGIN_X;
            transition sum_x > 0i32 {
                true -> {
                    let inner: i32 = sum_x;
                    inner
                },
                false -> sum_x
            }
        }
    ";

    let legacy = resolve_complete(source_request(source))
        .unwrap_or_else(|diagnostics| panic!("legacy Stage 02 failed: {diagnostics:?}"));
    let request = source_request(source);
    let expected_counts = request.syntax.table_counts();
    let program = resolve_to_side_table(request);

    assert!(
        program.is_ok(),
        "expected clean side-table resolution, got refusals: {:?}",
        program.side_table.refusals()
    );
    assert_eq!(program.ast.table_counts(), expected_counts);
    assert_eq!(program.dense_index.table_counts(), expected_counts);

    // Every root declaration item is bound to a distinct non-root SymbolId.
    let mut item_symbols = Vec::new();
    for &item_handle in program.ast.root_item_handles() {
        let sym = program
            .item_symbol(item_handle)
            .expect("root declaration item should be bound in item_syms");
        assert!(!item_symbols.contains(&sym));
        item_symbols.push(sym);
    }
    assert_eq!(item_symbols.len(), 4);
    assert_eq!(legacy.roots.data_definitions.len(), 1);
    assert_eq!(legacy.roots.type_aliases.len(), 1);
    assert_eq!(legacy.roots.const_declarations.len(), 1);
    assert_eq!(legacy.roots.machines.len(), 1);

    // Both `let` statements (sum_x, inner) are bound in local_syms.
    let mut bound_locals = 0usize;
    for (_, statement_handle) in program.dense_index.statements.handles() {
        if matches!(
            program.ast.statements.statement(statement_handle),
            StatementNode::LocalData(_)
        ) {
            assert!(
                program.local_symbol(statement_handle).is_some(),
                "local statement should be bound in local_syms"
            );
            bound_locals += 1;
        }
    }
    assert_eq!(bound_locals, 2);

    // Every named expression (`first`, `second`, `ORIGIN_X`, `sum_x`, `inner`, `local_copy`)
    // is bound in expr_syms, and `sum_x` matches its local symbol!
    let mut sum_x_local_sym = None;
    let mut inner_local_sym = None;
    for (_, stmt_handle) in program.dense_index.statements.handles() {
        if let StatementNode::LocalData(local) = program.ast.statements.statement(stmt_handle) {
            match local.name.as_str(&program.ast) {
                "sum_x" => sum_x_local_sym = program.local_symbol(stmt_handle),
                "inner" => inner_local_sym = program.local_symbol(stmt_handle),
                _ => {}
            }
        }
    }
    assert!(sum_x_local_sym.is_some());
    assert!(inner_local_sym.is_some());
    assert_ne!(sum_x_local_sym, inner_local_sym);

    let mut resolved_name_exprs = 0usize;
    for (_, expr_handle) in program.dense_index.expressions.handles() {
        if let ExpressionNode::Name { members, .. } =
            program.ast.expressions.expression(expr_handle)
        {
            let sym = program
                .expression_symbol(expr_handle)
                .expect("name expression should be bound in expr_syms");
            let name = program
                .ast
                .expressions
                .identifier_path_members(*members)
                .first()
                .map(|ident| ident.as_str(&program.ast));
            if name == Some("sum_x") {
                assert_eq!(Some(sym), sum_x_local_sym);
            } else if name == Some("inner") {
                assert_eq!(Some(sym), inner_local_sym);
            }
            resolved_name_exprs += 1;
        }
    }
    assert!(resolved_name_exprs >= 6);

    // Every named type reference (`i32`, `Point`, `AliasPoint`) is bound in type_syms.
    let mut resolved_type_refs = 0usize;
    for (_, type_handle) in program.dense_index.type_references.handles() {
        if matches!(
            program.ast.type_references.type_reference(type_handle),
            syntax_trees::types::TypeReferenceNode::Named(_)
        ) {
            assert!(
                program.type_symbol(type_handle).is_some(),
                "named type reference should be bound in type_syms"
            );
            resolved_type_refs += 1;
        }
    }
    assert!(resolved_type_refs >= 6);
}

#[test]
fn side_table_resolves_generics_and_arbitrary_width_builtin_types() {
    let source = "
        data Wrapper<T> { item: T; tag: u7; }
        machine identity<T>(value: Wrapper<T>) -> Wrapper<T> {
            value
        }
    ";

    let program = resolve_to_side_table(source_request(source));

    assert!(
        program.is_ok(),
        "generics and u7 should resolve cleanly: {:?}",
        program.side_table.refusals()
    );

    let wrapper_item = program.ast.root_item_handles()[0];
    let wrapper_sym = program.item_symbol(wrapper_item).expect("Wrapper symbol");

    let mut saw_generic_wrapper = false;
    let mut saw_u7 = false;
    for (_, type_handle) in program.dense_index.type_references.handles() {
        match program.ast.type_references.type_reference(type_handle) {
            syntax_trees::types::TypeReferenceNode::Generic { base_name, .. }
                if base_name.as_str(&program.ast) == "Wrapper" =>
            {
                assert_eq!(program.type_symbol(type_handle), Some(wrapper_sym));
                saw_generic_wrapper = true;
            }
            syntax_trees::types::TypeReferenceNode::Named(ident)
                if ident.as_str(&program.ast) == "u7" =>
            {
                assert!(program.type_symbol(type_handle).is_some());
                saw_u7 = true;
            }
            _ => {}
        }
    }
    assert!(saw_generic_wrapper);
    assert!(saw_u7);
}

#[test]
fn side_table_records_free_machine_overloads_and_disambiguates_calls() {
    let source = "
        machine compute(x: i32) -> i32 { x }
        machine compute(x: i32, y: i32) -> i32 { x + y }
        machine caller() -> i32 {
            let one: i32 = compute(1i32);
            let two: i32 = compute(1i32, 2i32);
            one + two
        }
    ";

    let program = resolve_to_side_table(source_request(source));

    assert!(
        program.is_ok(),
        "overloaded free machines should resolve cleanly: {:?}",
        program.side_table.refusals()
    );

    let first_compute = program
        .item_symbol(program.ast.root_item_handles()[0])
        .expect("first compute symbol");
    let second_compute = program
        .item_symbol(program.ast.root_item_handles()[1])
        .expect("second compute symbol");
    assert_ne!(first_compute, second_compute);

    // Both overloads are recorded in machine_overloads with the same group symbol.
    let first_entry = program
        .side_table
        .machine_overload(first_compute)
        .expect("first overload entry");
    let second_entry = program
        .side_table
        .machine_overload(second_compute)
        .expect("second overload entry");
    assert!(first_entry.free);
    assert!(second_entry.free);
    assert_eq!(first_entry.group, first_compute);
    assert_eq!(second_entry.group, first_compute);
    assert_eq!(program.side_table.machine_overloads.len(), 2);

    // Calls to `compute(1i32)` and `compute(1i32, 2i32)` resolve to distinct targets
    // and both record `CallRouteKind::Ordinary`.
    let mut call_targets = Vec::new();
    for (_, expr_handle) in program.dense_index.expressions.handles() {
        if matches!(
            program.ast.expressions.expression(expr_handle),
            ExpressionNode::Call(_)
        ) {
            let route = program
                .call_route_for_expression(expr_handle)
                .expect("call expression must have a CallRoute");
            assert_eq!(route.kind, CallRouteKind::Ordinary);
            let target = program
                .expression_symbol(expr_handle)
                .expect("overloaded call must resolve to a specific candidate");
            call_targets.push(target);
        }
    }
    assert_eq!(call_targets.len(), 2);
    assert!(call_targets.contains(&first_compute));
    assert!(call_targets.contains(&second_compute));
}

#[test]
fn side_table_resolves_multi_file_aliases_and_enforces_public_visibility() {
    let provider_source = "
        public data Token { value: i32; }
        public machine make_token(v: i32) -> Token { Token { value: v } }
        machine private_helper(v: i32) -> i32 { v }
    ";
    let consumer_source = "
        use helper.omg as helper;
        machine use_helper() -> i32 {
            let token: |helper|::Token = |helper|::make_token(42i32);
            token.value
        }
    ";

    let mut sources = SourceMap::default();
    let provider_id = sources
        .add_with_metadata(
            PathBuf::from("pkg_a/helper.omg"),
            provider_source.to_owned(),
            PathBuf::from("pkg_a"),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let consumer_id = sources
        .add_with_metadata(
            PathBuf::from("pkg_b/main.omg"),
            consumer_source.to_owned(),
            PathBuf::from("pkg_b"),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;

    let provider_tokens = Lexer::new(provider_source).tokenize().unwrap();
    let consumer_tokens = Lexer::new(consumer_source).tokenize().unwrap();
    let mut syntax = parse_syntax_trees_with_id(provider_id, &provider_tokens).unwrap();
    let consumer_trees = parse_syntax_trees_with_id(consumer_id, &consumer_tokens).unwrap();
    syntax.begin_page(2);
    syntax.extend_from(&consumer_trees);

    let bindings = crate::fixtures::fixture_file_bindings(
        &sources,
        &[("pkg_b/main.omg", "pkg_a/helper.omg", "helper")],
    );

    let program = resolve_to_side_table(ResolutionRequest {
        syntax,
        sources: Some(Arc::new(sources)),
        top_level_bindings: bindings,
        retained_base: None,
    });

    assert!(
        program.is_ok(),
        "cross-file public alias access should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    assert_eq!(program.side_table.file_aliases.len(), 1);
    let alias_entry = program.side_table.file_aliases[0];
    assert_eq!(alias_entry.importer_source, consumer_id);
    assert!(!alias_entry.same_instance);

    // Cross-package call to `|helper|::make_token(42i32)` records `CallRouteKind::PublicOnly`.
    let make_token_sym = program
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find_map(|handle| match program.ast.root_item(handle) {
            Item::Machine(machine) if machine.name.as_str(&program.ast) == "make_token" => {
                program.item_symbol(handle)
            }
            _ => None,
        })
        .expect("make_token symbol");

    let mut saw_public_only_call = false;
    for (_, expr_handle) in program.dense_index.expressions.handles() {
        if matches!(
            program.ast.expressions.expression(expr_handle),
            ExpressionNode::Call(_)
        ) {
            let route = program
                .call_route_for_expression(expr_handle)
                .expect("call route");
            assert_eq!(route.kind, CallRouteKind::PublicOnly);
            assert_eq!(program.expression_symbol(expr_handle), Some(make_token_sym));
            saw_public_only_call = true;
        }
    }
    assert!(saw_public_only_call);
}

#[test]
fn side_table_imports_require_a_unique_visible_target() {
    use crate::source_symbols::SourceScopedTopLevelBinding;
    use source_provenance::PackageKeyIdentity;

    let consumer = PackageKeyIdentity::from_digest([1; 32]).unwrap();
    let provider = PackageKeyIdentity::from_digest([2; 32]).unwrap();
    let resolve = |path: &str, declaration: &str, targets: &[&str]| {
        let mut sources = SourceMap::default();
        let mut syntax = None;
        let mut page = 1;
        let mut append = |folder: &str, file: &str, owner, text: &str| {
            let source = sources
                .add_with_metadata(
                    PathBuf::from(folder).join(file),
                    text.to_owned(),
                    folder.into(),
                    Some(owner),
                    source_admission::SourceOrigin::User,
                )
                .source_id;
            parse_and_append_unit(&mut syntax, &mut page, source, text).unwrap();
            source
        };
        let importer = append(
            "app",
            "main.omg",
            consumer,
            &format!("use {path} as types; machine read(value: |types|::Token) {{}}"),
        );
        append("app", "types.omg", consumer, "data Token {}");
        append("vendor", "types.omg", provider, declaration);
        append("vendor", "other/mod.omg", provider, "public data Token {}");
        sources.retain_product_dependency_scope([(consumer, "api", provider)]);
        let mut request = ResolutionRequest::new(syntax.unwrap());
        for target in targets {
            let source = sources
                .files()
                .find(|file| file.path == std::path::Path::new(target))
                .unwrap();
            request
                .top_level_bindings
                .push(SourceScopedTopLevelBinding::file_import(
                    importer,
                    source.source_id,
                    "types",
                ));
        }
        request.sources = Some(Arc::new(sources));
        resolve_to_side_table(request)
    };

    let public = "public data Token {}";
    let local = resolve("types.omg", public, &[]);
    assert!(local.is_ok(), "{:?}", local.side_table.refusals());
    assert!(local.side_table.file_aliases[0].same_instance);
    let direct = resolve("{api}/types.omg", public, &[]);
    assert!(direct.is_ok(), "{:?}", direct.side_table.refusals());
    assert!(!direct.side_table.file_aliases[0].same_instance);

    for (case, program) in [
        (
            "missing dependency",
            resolve("{absent}/types.omg", public, &[]),
        ),
        ("missing file", resolve("{api}/other.omg", public, &[])),
        (
            "directory without a dependency",
            resolve("{vendor}/types.omg", public, &[]),
        ),
        (
            "private member",
            resolve("{api}/types.omg", "data Token {}", &[]),
        ),
        (
            "conflicting loader bindings",
            resolve("types.omg", public, &["app/types.omg", "vendor/types.omg"]),
        ),
    ] {
        assert!(
            program
                .side_table
                .refusals()
                .iter()
                .any(|refusal| { refusal.kind == ResolveRefusalKind::UndeclaredType }),
            "{case}: {:?}",
            program.side_table.refusals()
        );
    }
}

#[test]
fn side_table_refusals_agree_with_legacy_resolver() {
    let shared_stage02_refusal_cases: &[(&str, ResolveRefusalKind)] = &[
        (
            "data u7 { value: i32; }",
            ResolveRefusalKind::BindingNameConflict,
        ),
        (
            "data Counter { value: i32; } measure Counter::Rank() -> i32 { 0i32 }",
            ResolveRefusalKind::InvalidComputedMeasure,
        ),
    ];

    for &(source, expected_kind) in shared_stage02_refusal_cases {
        assert!(
            resolve_complete(source_request(source)).is_err(),
            "legacy Stage 02 should also refuse: {source}"
        );
        let program = resolve_to_side_table(source_request(source));
        assert!(
            !program.is_ok(),
            "side-table resolver should refuse `{source}` with {expected_kind:?}"
        );
        assert!(
            program
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == expected_kind),
            "expected refusal {expected_kind:?} for `{source}`, got: {:?}",
            program.side_table.refusals()
        );
    }

    // Fail-closed Stage 02 side-table refusals matching Omega `resolve_syntax.omg`.
    let additive_stage02_refusal_cases: &[(&str, ResolveRefusalKind)] = &[
        (
            "data Pair { x: i32; } data Pair { y: i32; }",
            ResolveRefusalKind::DuplicateDeclaration,
        ),
        (
            "machine dup(a: i32, a: i32) -> i32 { a }",
            ResolveRefusalKind::DuplicateParameter,
        ),
        (
            "data DupField { x: i32; x: i32; }",
            ResolveRefusalKind::DuplicateMember,
        ),
        (
            "machine bad(x: NoSuchType) -> i32 { 0i32 }",
            ResolveRefusalKind::UndeclaredType,
        ),
        (
            "machine bad() -> i32 { unknown_value }",
            ResolveRefusalKind::UndeclaredIdentifier,
        ),
        (
            "machine f(x: i32) -> i32 { x } machine f(x: i32, y: i32) -> i32 { x + y } machine bad() { let ref_f: i32 = f; }",
            ResolveRefusalKind::AmbiguousName,
        ),
        (
            "data Sum { case Present(value: i32); } machine bad() -> Sum { MissingType { value: 1i32 } }",
            ResolveRefusalKind::InvalidConstructorApplication,
        ),
        (
            "data Sum { case Present(value: i32); } data SumAlias = Sum; machine bad() -> Sum { SumAlias::Absent { value: 1i32 } }",
            ResolveRefusalKind::InvalidConstructorApplication,
        ),
        (
            "data Ghost {} machine Ghost::method(value: i32) -> i32 { value }",
            ResolveRefusalKind::DataOwnedMachine,
        ),
    ];

    for &(source, expected_kind) in additive_stage02_refusal_cases {
        let program = resolve_to_side_table(source_request(source));
        assert!(
            !program.is_ok(),
            "side-table resolver should refuse `{source}` with {expected_kind:?}"
        );
        assert!(
            program
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == expected_kind),
            "expected refusal {expected_kind:?} for `{source}`, got: {:?}",
            program.side_table.refusals()
        );
    }
}

#[test]
fn side_table_resolves_attached_machines_conformances_and_generic_call_args() {
    let source = "
        data Point { x: i32; y: i32; }
        data Line { length: i32; }
        domain Point::Active requires true;
        domain Line::Span requires true;

        machine Active::measure(point: @Point) -> i32 { point.x + point.y }
        machine Span::measure(line: @Line) -> i32 { line.length }

        trait Measurable<T> {
            machine score(value: @T) -> i32;
        }

        PointMeasurable satisfies Measurable<Point> {
            machine score(value: @Point) -> i32 { value.x }
        }

        machine identity<T>(value: T) -> T { value }

        machine driver(p: Point, l: Line) -> i32 {
            let a: i32 = Active::measure(@p);
            let b: i32 = Span::measure(@l);
            let c: i32 = identity::<i32>(a + b);
            c
        }
    ";

    let program = resolve_to_side_table(source_request(source));
    assert!(
        program.is_ok(),
        "attached machines, conformances, and generic call args should resolve cleanly: {:?}",
        program.side_table.refusals()
    );

    // Both `Point::measure` and `Line::measure` are bound to distinct symbols without colliding.
    let mut measure_symbols = Vec::new();
    for &item_handle in program.ast.root_item_handles() {
        if let Item::Machine(machine) = program.ast.root_item(item_handle)
            && machine.name.as_str(&program.ast).ends_with("measure")
        {
            let sym = program
                .item_symbol(item_handle)
                .expect("attached machine should be bound in item_syms");
            assert!(!measure_symbols.contains(&sym));
            measure_symbols.push(sym);
        }
    }
    assert_eq!(measure_symbols.len(), 2);
}

#[test]
fn side_table_records_build_selection_call_routes() {
    let source = "
        data Root {}
        data Product {}
        machine configure(root: Root, product: Product) {
            root.file(\"main.omg\");
            product.executable(\"app\");
        }
    ";

    let program = resolve_to_side_table(source_request(source));
    assert!(
        program.is_ok(),
        "build selection calls should resolve cleanly: {:?}",
        program.side_table.refusals()
    );

    let mut saw_root_path = false;
    let mut saw_product = false;
    for (_, expr_handle) in program.dense_index.expressions.handles() {
        if let Some(route) = program.call_route_for_expression(expr_handle) {
            match route.kind {
                CallRouteKind::RootPath => saw_root_path = true,
                CallRouteKind::Product => saw_product = true,
                _ => {}
            }
        }
    }
    assert!(saw_root_path, "expected RootPath call route");
    assert!(saw_product, "expected Product call route");
}

#[test]
fn side_table_resolves_ensures_result_and_unqualified_domain_names() {
    let source = "
        domain u16::Small requires self <= 10;

        machine headroom(value: u16) -> u16
            requires value in Small
            ensures result <= 10
        {
            10 - value
        }

        machine check_qualified(value: u16) -> bool {
            let bare: bool = value in Small;
            let qualified: bool = value in u16::Small;
            bare && qualified
        }
    ";

    let program = resolve_to_side_table(source_request(source));
    assert!(
        program.is_ok(),
        "ensures `result` and bare/qualified domain names should resolve cleanly: {:?}",
        program.side_table.refusals()
    );

    let domain_sym = program
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find_map(|handle| match program.ast.root_item(handle) {
            Item::Domain(_) => program.item_symbol(handle),
            _ => None,
        })
        .expect("domain symbol should be bound");

    let mut membership_symbols = Vec::new();
    for (_, expr_handle) in program.dense_index.expressions.handles() {
        if matches!(
            program.ast.expressions.expression(expr_handle),
            ExpressionNode::Membership(_)
        ) {
            membership_symbols.push(
                program
                    .expression_symbol(expr_handle)
                    .expect("membership expression should bind domain symbol"),
            );
        }
    }
    assert_eq!(membership_symbols, vec![domain_sym, domain_sym]);
}

#[test]
fn side_table_resolves_named_conformance_members_and_discard_assignments() {
    let source = "
        data CombineOp = machine(left: u64, right: u64) -> u64;

        trait WeightedCombine {
            machine combine(left: u64, right: u64) -> u64;
        }

        UnitCombine satisfies WeightedCombine {
            machine combine(left: u64, right: u64) -> u64 {
                left + right
            }
        }

        OtherCombine satisfies WeightedCombine {
            machine combine(left: u64, right: u64) -> u64 {
                right + left
            }
        }

        machine helper(value: u64) -> u64 { value }

        machine main() -> u64 {
            let first: CombineOp = UnitCombine::combine;
            let second: CombineOp = OtherCombine::combine;
            _ = helper(first(1u64, 2u64));
            second(3u64, 4u64)
        }
    ";

    let program = resolve_to_side_table(source_request(source));
    assert!(
        program.is_ok(),
        "named conformance members and discard assignments should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
}

#[test]
fn side_table_resolves_toolchain_proof_foundation_fixed_core_declarations() {
    let foundation_text = "// Proof kernel foundation.\n";
    let consumer_text = "
        use proof/foundation.omg as proof;

        machine reflexive(value: u64) -> u64
        ensures |proof|::Identity::<u64>(result, value)
        {
            value
        }
    ";

    let mut sources = SourceMap::default();
    let core_root = PathBuf::from("core");
    let foundation_id = sources
        .add_with_metadata(
            core_root.join("proof/foundation.omg"),
            foundation_text.to_owned(),
            core_root.clone(),
            None,
            source_admission::SourceOrigin::Toolchain,
        )
        .source_id;
    let consumer_id = sources
        .add_with_metadata(
            core_root.join("math/sample.omg"),
            consumer_text.to_owned(),
            core_root,
            None,
            source_admission::SourceOrigin::Toolchain,
        )
        .source_id;

    let consumer_tokens = Lexer::new(consumer_text).tokenize().expect("lex consumer");
    let foundation_tokens = Lexer::new(foundation_text)
        .tokenize()
        .expect("lex foundation");
    let mut syntax = parse_syntax_trees_with_id(consumer_id, &consumer_tokens).unwrap();
    let foundation_trees = parse_syntax_trees_with_id(foundation_id, &foundation_tokens).unwrap();
    syntax.begin_page(2);
    syntax.extend_from(&foundation_trees);

    let mut request = ResolutionRequest::new(syntax);
    request.sources = Some(Arc::new(sources));
    let program = resolve_to_side_table(request);
    assert!(
        program.is_ok(),
        "toolchain proof/foundation.omg declarations should resolve via |proof|::Identity: {:?}",
        program.side_table.refusals()
    );
}

#[test]
fn side_table_resolves_conformance_nested_states_open_const_impls_and_generic_value_args() {
    let source = "
        data Configuration [copy] { minimum: u64; }
        const SEVEN: Configuration = Configuration { minimum: 7 };
        data Token<const Setting: Configuration> [copy] { marker: u8; }
        data Index<Limit: u32> [copy] requires value < Limit { value: u32; }

        trait Reading<const Minimum: u64> {
            machine read() -> u64 ensures result >= Minimum;
        }
        Selected<const Value: u64> satisfies Reading<Value> {
            machine read() -> u64 ensures result == Value {
                transition Value > 0 {
                    true -> done(),
                    false -> fallback()
                }
                machine done() -> u64 { Value }
                machine fallback() -> u64 { 0 }
            }
        }

        trait StepContract {
            machine step(value: u64) -> u64;
        }
        data Nondecreasing = machine(value: u64) -> u64;

        machine forward<const F: Nondecreasing>(x: u64) -> u64
        ensures F::ensures(x, result)
        { F(x) }

        machine walk<const Step: StepContract::step>(value: u64) -> u64 { Step(value) }

        machine selected<const Minimum: u64, const Implementation: Reading<Minimum>>() -> u64 {
            Implementation::read()
        }

        data Cell [copy] { value: u64; }
        domain Cell::Ready requires self.value >= 73u64;

        data Main { cell32: AtomicU32; }
        machine probe(limit: u32, cell: @Cell, m: @mutable Main) -> u64 reaches MachineControl {
            let _tok: Token<SEVEN> = Token { marker: 1 };
            let _idx: Index<limit> = Index { value: 0 };
            m.cell32.store(1, GlobalOrder);
            let _sz: u64 = size_of::<Main>();
            let _sel: u64 = selected::<3, Selected<3>>();
            match cell {
                Cell::Ready -> cell.value,
                _ -> 0u64
            }
        }
    ";

    let program = resolve_to_side_table(source_request(source));
    assert!(
        program.is_ok(),
        "conformance nested states, open const impls, generic value/const args, F::ensures, StepContract::step, domain match arms, atomics, and size_of should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
}

#[test]
fn side_table_resolves_inherited_trait_defaults_nested_data_dependent_fields_and_carrier_domains() {
    let source = "
        trait Reading {
            machine floor() -> u64 ensures result >= 7;
        }
        Seven satisfies Reading {
            machine floor() -> u64 ensures result >= 7 { 7 }
        }
        trait Carrier<Mark, const Reader: Reading, Tag> {
            machine floor() -> u64 ensures result >= 7 {
                Reading::floor::<Reader>()
            }
        }
        Chosen satisfies Carrier<u64, Seven, i32> {}

        data ReadingRecord [copy] {
            #1 common: u64;
            #2 kind: data Kind [copy] {
                #90 case Sample(#1 value: u64);
                #7 case Empty;
            };
        }

        data Tree<Nodes: u64, Total: u64> {
            case Empty;
            case Fork(
                left_nodes: u64,
                left_total: u64,
                left [erased]: Tree<left_nodes, left_total>
            );
        }

        domain [u8; 31]::Utf8 requires true;
        domain [u8; 4]::Utf8 requires true;

        machine step(left_nodes: u64, left_total: u64, left [erased]: Tree<left_nodes, left_total>) -> u64 {
            let _v: u64 = Chosen::floor();
            let _k: ReadingRecord = ReadingRecord { common: 1, kind: ReadingRecord::Kind::Sample { value: 2 } };
            left_nodes + left_total
        }
    ";

    let program = resolve_to_side_table(source_request(source));
    assert!(
        program.is_ok(),
        "inherited trait defaults, nested inline data types, dependent variant/param scopes, and carrier-scoped domains should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
}

#[test]
fn side_table_resolves_qualified_fields_nested_entry_overloads_and_address_bound() {
    let source = "
        data DirectoryCursor { handle: u64; }
        data Progress [copy] { outer: u64; inner: u64; }
        measure Progress::Steps lexicographic { outer, inner }

        data Indexed<Limit: u32> { value: u32; }
        machine produce(payload: u32, bound: u32) -> Indexed<bound> {
            Indexed { value: payload }
        }

        trait Forward<Value> {
            machine forward<const Count: u64>(value: Value) -> Value { value }
        }
        Selected<const Count: u64> satisfies Forward<u64> {}

        domain f64::TravelTime requires true;
        machine flight(offset: f64) -> f64 { offset }
        machine flight(offset: f64) -> f64 in TravelTime { offset as +TravelTime }

        machine quiet_nan<T>(value: T) -> T { value }
        machine quiet_nan<T>(value: T, payload: u32) -> u32 { payload }

        machine release_stack(remaining: u64) {
            transition remaining > 0 { true -> entry(remaining), _ -> done() }
            machine entry(remaining: u64) { transition { _ -> done() } }
            machine done() {}
        }

        machine probe(base: address, length: u64) -> u64
            requires embed(base) + embed(length) <= address::Bound
        {
            let _f: u64 = DirectoryCursor::handle;
            let _v: u64 = Selected::<3u64>::forward::<17u64>(42u64);
            _v
        }
    ";

    let program = resolve_to_side_table(source_request(source));
    assert!(
        program.is_ok(),
        "qualified fields, lexicographic measures, dependent state returns, generic conformance calls, generic/constrained free overloads, nested entry states, and address::Bound should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
}

fn unescape_rust_string_literal(raw: &str) -> String {
    let inner = raw
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .expect("expected double-quoted string literal");
    let mut output = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(character) = chars.next() {
        if character != '\\' {
            output.push(character);
            continue;
        }
        match chars.next().expect("unterminated escape") {
            'n' => output.push('\n'),
            'r' => output.push('\r'),
            't' => output.push('\t'),
            '\\' => output.push('\\'),
            '"' => output.push('"'),
            '\'' => output.push('\''),
            '0' => output.push('\0'),
            other => panic!("unexpected escape \\{other} in installed_prelude.omg"),
        }
    }
    output
}

fn load_installed_build_prelude(repo_root: &std::path::Path) -> Vec<(String, String)> {
    let prelude_path = repo_root.join(
        "source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed_prelude.omg",
    );
    let text = std::fs::read_to_string(&prelude_path)
        .unwrap_or_else(|error| panic!("failed reading {}: {error}", prelude_path.display()));
    let mut paths = Vec::new();
    let mut sources = Vec::new();
    let mut in_paths = false;
    let mut in_sources = false;
    let mut expect_source_line = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("public machine unit_path(") {
            in_paths = true;
            in_sources = false;
            continue;
        }
        if trimmed.starts_with("public machine unit_source(") {
            in_paths = false;
            in_sources = true;
            continue;
        }
        if in_paths && let Some((_, rhs)) = trimmed.split_once("->") {
            let rhs = rhs.trim().trim_end_matches(',');
            if rhs != "\"\"" && rhs.starts_with('"') {
                paths.push(unescape_rust_string_literal(rhs));
            }
        }
        if in_sources {
            if expect_source_line {
                let literal = trimmed.trim_end_matches(',');
                sources.push(unescape_rust_string_literal(literal));
                expect_source_line = false;
            } else if trimmed.ends_with("->") && !trimmed.starts_with('_') {
                expect_source_line = true;
            }
        }
    }
    assert_eq!(paths.len(), 9, "expected 9 build prelude unit paths");
    assert_eq!(sources.len(), 9, "expected 9 build prelude unit sources");
    paths.into_iter().zip(sources).collect()
}

fn collect_build_omg_files(dir: &std::path::Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut children: Vec<PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .collect();
    children.sort();
    for path in children {
        if path.is_dir() {
            collect_build_omg_files(&path, out);
        } else if path.file_name().and_then(|name| name.to_str()) == Some("build.omg") {
            out.push(path);
        }
    }
}

fn parse_and_append_unit(
    syntax: &mut Option<syntax_trees::SyntaxTrees>,
    page_counter: &mut u32,
    source_id: source_text::SourceId,
    source_text: &str,
) -> Result<(), String> {
    let tokens = Lexer::new(source_text)
        .tokenize()
        .map_err(|error| format!("lex error: {error:?}"))?;
    let trees = parse_syntax_trees_with_id(source_id, &tokens)
        .map_err(|error| format!("parse error: {error:?}"))?;
    match syntax {
        None => *syntax = Some(trees),
        Some(existing) => {
            *page_counter += 1;
            existing.begin_page(*page_counter);
            existing.extend_from(&trees);
        }
    }
    Ok(())
}

fn resolve_build_import_file(
    repo_root: &std::path::Path,
    importer_root: &std::path::Path,
    importer_origin: source_admission::SourceOrigin,
    importer_scope: source_provenance::DependencyScope,
    use_root: Option<&str>,
    components: &[String],
) -> Option<(
    PathBuf,
    PathBuf,
    source_admission::SourceOrigin,
    source_provenance::DependencyScope,
)> {
    let joined = components.join("/");
    let (base_dir, relative, origin, scope) = match use_root {
        None => (
            importer_root.to_path_buf(),
            joined.as_str(),
            importer_origin,
            importer_scope,
        ),
        Some("omega") => {
            if let Some(core_rel) = joined.strip_prefix("language/core/") {
                (
                    repo_root.join("source/library/core"),
                    core_rel,
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Build,
                )
            } else if let Some(build_rel) = joined.strip_prefix("build/") {
                (
                    repo_root.join("source/library/build"),
                    build_rel,
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Build,
                )
            } else {
                (
                    repo_root.join("source/library"),
                    joined.as_str(),
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Build,
                )
            }
        }
        Some(pkg_name) => {
            let bundled_pkg = repo_root.join("source/library").join(pkg_name);
            if bundled_pkg.is_dir() {
                (
                    bundled_pkg,
                    joined.as_str(),
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Product,
                )
            } else {
                let sibling_pkg = importer_root.join(pkg_name);
                if sibling_pkg.is_dir() {
                    (
                        sibling_pkg,
                        joined.as_str(),
                        source_admission::SourceOrigin::User,
                        source_provenance::DependencyScope::Product,
                    )
                } else {
                    return None;
                }
            }
        }
    };

    let candidates = [
        base_dir.join(relative),
        base_dir.join(format!("{relative}.omg")),
        base_dir.join(relative).join("mod.omg"),
    ];
    for candidate in candidates {
        if candidate.is_file() {
            return Some((candidate, base_dir, origin, scope));
        }
    }
    None
}

#[test]
#[ignore = "full 2,047-file samples/**/build.omg sweep; run with -- --ignored --nocapture"]
fn side_table_resolves_samples_build_omg_sweep() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../..")
        .canonicalize()
        .expect("canonical repo root");
    let prelude_units = load_installed_build_prelude(&repo_root);

    // Pre-lex and pre-parse the 9 `<build-prelude>` units + their transitive `{omega}` imports ONCE.
    let mut base_sources = SourceMap::default();
    let mut base_syntax: Option<syntax_trees::SyntaxTrees> = None;
    let mut base_page = 1u32;
    let mut prelude_decls_source_id = source_text::SourceId(0);
    let mut prelude_modules: Vec<(String, source_text::SourceId)> = Vec::new();
    let mut loaded_paths: Vec<PathBuf> = Vec::new();

    for (unit_path, unit_source) in &prelude_units {
        let path_buf = PathBuf::from(unit_path);
        let source_id = base_sources
            .add_checked_instance(
                path_buf.clone(),
                unit_source.clone(),
                PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        parse_and_append_unit(&mut base_syntax, &mut base_page, source_id, unit_source)
            .unwrap_or_else(|error| panic!("failed parsing {unit_path}: {error}"));
        loaded_paths.push(path_buf);
        if unit_path == source_admission::source_identity::BUILD_PRELUDE_ROOT {
            prelude_decls_source_id = source_id;
        } else if let Some(rest) = unit_path
            .strip_prefix(source_admission::source_identity::BUILD_PRELUDE_ROOT)
            .and_then(|s| s.strip_prefix('/'))
            .and_then(|s| s.strip_suffix("/mod.omg"))
        {
            prelude_modules.push((rest.to_owned(), source_id));
        }
    }

    // Load transitive `{omega}` imports referenced by `<build-prelude>` into the base snapshot.
    let mut pending_imports: Vec<(
        PathBuf,
        PathBuf,
        source_admission::SourceOrigin,
        source_provenance::DependencyScope,
    )> = Vec::new();
    if let Some(syntax) = base_syntax.as_ref() {
        for &item_handle in syntax.root_item_handles() {
            if let Item::Use(use_item) = syntax.root_item(item_handle) {
                let root = use_item.root.as_ref().map(|r| r.as_str(syntax));
                let components: Vec<String> = syntax
                    .items
                    .identifier_path_members(use_item.components)
                    .iter()
                    .map(|c| c.as_str(syntax).to_owned())
                    .collect();
                if let Some(found) = resolve_build_import_file(
                    &repo_root,
                    &repo_root,
                    source_admission::SourceOrigin::Toolchain,
                    source_provenance::DependencyScope::Build,
                    root,
                    &components,
                ) {
                    pending_imports.push(found);
                }
            }
        }
    }
    while let Some((file_path, pkg_root, origin, scope)) = pending_imports.pop() {
        if loaded_paths.contains(&file_path) {
            continue;
        }
        let Ok(file_text) = std::fs::read_to_string(&file_path) else {
            continue;
        };
        let source_id = base_sources
            .add_checked_instance(
                file_path.clone(),
                file_text.clone(),
                pkg_root.clone(),
                None,
                origin,
                source_admission::SourceResolutionStratum::Base,
                scope,
            )
            .source_id;
        let tokens = Lexer::new(&file_text)
            .tokenize()
            .expect("lex core prelude dep");
        let trees = parse_syntax_trees_with_id(source_id, &tokens).expect("parse core prelude dep");
        for &item_handle in trees.root_item_handles() {
            if let Item::Use(use_item) = trees.root_item(item_handle) {
                let root = use_item.root.as_ref().map(|r| r.as_str(&trees));
                let components: Vec<String> = trees
                    .items
                    .identifier_path_members(use_item.components)
                    .iter()
                    .map(|c| c.as_str(&trees).to_owned())
                    .collect();
                let importer_root = file_path
                    .ancestors()
                    .find(|dir| *dir == pkg_root.as_path())
                    .unwrap_or(&pkg_root);
                if let Some(found) = resolve_build_import_file(
                    &repo_root,
                    importer_root,
                    origin,
                    scope,
                    root,
                    &components,
                ) {
                    pending_imports.push(found);
                }
            }
        }
        base_page += 1;
        let existing = base_syntax.as_mut().expect("base syntax");
        existing.begin_page(base_page);
        existing.extend_from(&trees);
        loaded_paths.push(file_path);
    }

    let mut build_files = Vec::new();
    collect_build_omg_files(&repo_root.join("samples"), &mut build_files);
    assert!(
        build_files.len() >= 2000,
        "expected >= 2000 samples/**/build.omg files, found {}",
        build_files.len()
    );

    let mut passed = 0usize;
    let mut parse_skipped = 0usize;
    let mut failed = 0usize;
    let mut failure_buckets: Vec<(String, usize, String)> = Vec::new();
    let base_syntax = base_syntax.expect("base syntax");

    for build_path in &build_files {
        let Ok(build_text) = std::fs::read_to_string(build_path) else {
            parse_skipped += 1;
            continue;
        };
        let mut sources = base_sources.clone();
        let mut syntax = base_syntax.clone();
        let mut page = base_page;
        let mut sample_loaded = loaded_paths.clone();
        let sample_dir = build_path.parent().unwrap_or(&repo_root);

        let build_source_id = sources
            .add_checked_instance(
                build_path.clone(),
                build_text.clone(),
                sample_dir.to_path_buf(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;

        let Ok(build_tokens) = Lexer::new(&build_text).tokenize() else {
            parse_skipped += 1;
            continue;
        };
        let Ok(build_trees) = parse_syntax_trees_with_id(build_source_id, &build_tokens) else {
            parse_skipped += 1;
            continue;
        };

        let mut import_queue: Vec<(
            PathBuf,
            PathBuf,
            source_admission::SourceOrigin,
            source_provenance::DependencyScope,
        )> = Vec::new();
        for &item_handle in build_trees.root_item_handles() {
            if let Item::Use(use_item) = build_trees.root_item(item_handle) {
                let root = use_item.root.as_ref().map(|r| r.as_str(&build_trees));
                let components: Vec<String> = build_trees
                    .items
                    .identifier_path_members(use_item.components)
                    .iter()
                    .map(|c| c.as_str(&build_trees).to_owned())
                    .collect();
                if let Some(found) = resolve_build_import_file(
                    &repo_root,
                    sample_dir,
                    source_admission::SourceOrigin::User,
                    source_provenance::DependencyScope::Build,
                    root,
                    &components,
                ) {
                    import_queue.push(found);
                }
            }
        }
        page += 1;
        syntax.begin_page(page);
        syntax.extend_from(&build_trees);
        sample_loaded.push(build_path.clone());

        while let Some((file_path, pkg_root, origin, scope)) = import_queue.pop() {
            if sample_loaded.contains(&file_path) {
                continue;
            }
            let Ok(file_text) = std::fs::read_to_string(&file_path) else {
                continue;
            };
            let source_id = sources
                .add_checked_instance(
                    file_path.clone(),
                    file_text.clone(),
                    pkg_root.clone(),
                    None,
                    origin,
                    source_admission::SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;

            let Ok(tokens) = Lexer::new(&file_text).tokenize() else {
                continue;
            };
            let Ok(parsed_trees) = parse_syntax_trees_with_id(source_id, &tokens) else {
                continue;
            };
            for &item_handle in parsed_trees.root_item_handles() {
                if let Item::Use(use_item) = parsed_trees.root_item(item_handle) {
                    let root = use_item.root.as_ref().map(|r| r.as_str(&parsed_trees));
                    let components: Vec<String> = parsed_trees
                        .items
                        .identifier_path_members(use_item.components)
                        .iter()
                        .map(|c| c.as_str(&parsed_trees).to_owned())
                        .collect();
                    if let Some(found) = resolve_build_import_file(
                        &repo_root,
                        &pkg_root,
                        origin,
                        scope,
                        root,
                        &components,
                    ) {
                        import_queue.push(found);
                    }
                }
            }
            page += 1;
            syntax.begin_page(page);
            syntax.extend_from(&parsed_trees);
            sample_loaded.push(file_path);
        }

        // Attach the exact `<build-prelude>` bindings created by `build/inputs/source/assembly/toolchain.rs`.
        let mut top_level_bindings = vec![crate::source_symbols::SourceScopedTopLevelBinding::new(
            build_source_id,
            prelude_decls_source_id,
            "Build",
        )];
        for file in sources.selected_files() {
            if file.dependency_scope == source_provenance::DependencyScope::Build {
                for (namespace, module_source_id) in &prelude_modules {
                    top_level_bindings.push(
                        crate::source_symbols::SourceScopedTopLevelBinding::prelude_module(
                            file.source_id,
                            *module_source_id,
                            namespace,
                        ),
                    );
                }
            }
        }

        let program = resolve_to_side_table(ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources.clone())),
            top_level_bindings,
            retained_base: None,
        });

        if program.is_ok() {
            passed += 1;
        } else {
            failed += 1;
            let first = &program.side_table.refusals()[0];
            let snippet = sources
                .get(first.span.source_id)
                .and_then(|file| {
                    let text = file.source.as_ref();
                    let start = first.span.span.start.min(text.len());
                    let end = first.span.span.end.min(text.len());
                    text.get(start..end).map(|s| {
                        let rel = file
                            .path
                            .file_name()
                            .and_then(|n| n.to_str())
                            .unwrap_or("?");
                        format!("{:?} @ {rel}: `{}`", first.kind, s.replace('\n', " "))
                    })
                })
                .unwrap_or_else(|| format!("{:?}", first.kind));
            if let Some(entry) = failure_buckets.iter_mut().find(|(k, _, _)| k == &snippet) {
                entry.1 += 1;
            } else {
                let sample_rel = build_path
                    .strip_prefix(&repo_root)
                    .unwrap_or(build_path)
                    .display()
                    .to_string();
                failure_buckets.push((snippet, 1, sample_rel));
            }
        }
    }

    failure_buckets.sort_by_key(|bucket| std::cmp::Reverse(bucket.1));
    eprintln!(
        "=== build.omg Stage 02 sweep: total={} passed={} failed={} parse_skipped={} ===",
        build_files.len(),
        passed,
        failed,
        parse_skipped
    );
    for (bucket, count, example) in failure_buckets.iter().take(40) {
        eprintln!("  [{count:4}] {bucket}  (e.g. {example})");
    }
}

#[test]
fn side_table_resolves_representative_build_omg_samples_and_refuses_invalid() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../..")
        .canonicalize()
        .expect("canonical repo root");
    let prelude_units = load_installed_build_prelude(&repo_root);

    let representative_samples = [
        "samples/programs/algorithms/binary_search_viz/build.omg",
        "samples/spec/build/external_leaf_binding/build.omg",
        "samples/programs/uefi/uefi_hello/build.omg",
        "samples/spec/build/progress_provider/build.omg",
        "samples/spec/support/reading_provider/build.omg",
        "samples/spec/build/foreign_nested_record_backing/arrays/controls/computed_completions/build.omg",
    ];

    for relative_build_path in representative_samples {
        let mut sources = SourceMap::default();
        let mut syntax: Option<syntax_trees::SyntaxTrees> = None;
        let mut page = 1u32;
        let mut prelude_decls_source_id = source_text::SourceId(0);
        let mut prelude_modules: Vec<(String, source_text::SourceId)> = Vec::new();
        let mut loaded_paths: Vec<PathBuf> = Vec::new();

        for (unit_path, unit_source) in &prelude_units {
            let path_buf = PathBuf::from(unit_path);
            let source_id = sources
                .add_checked_instance(
                    path_buf.clone(),
                    unit_source.clone(),
                    PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
                    None,
                    source_admission::SourceOrigin::Toolchain,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Build,
                )
                .source_id;
            parse_and_append_unit(&mut syntax, &mut page, source_id, unit_source).unwrap();
            loaded_paths.push(path_buf);
            if unit_path == source_admission::source_identity::BUILD_PRELUDE_ROOT {
                prelude_decls_source_id = source_id;
            } else if let Some(rest) = unit_path
                .strip_prefix(source_admission::source_identity::BUILD_PRELUDE_ROOT)
                .and_then(|s| s.strip_prefix('/'))
                .and_then(|s| s.strip_suffix("/mod.omg"))
            {
                prelude_modules.push((rest.to_owned(), source_id));
            }
        }

        let build_path = repo_root.join(relative_build_path);
        let build_text = std::fs::read_to_string(&build_path).unwrap();
        let sample_dir = build_path.parent().unwrap();
        let build_source_id = sources
            .add_checked_instance(
                build_path.clone(),
                build_text.clone(),
                sample_dir.to_path_buf(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        parse_and_append_unit(&mut syntax, &mut page, build_source_id, &build_text).unwrap();
        loaded_paths.push(build_path.clone());

        let mut import_queue = Vec::new();
        if let Some(s) = syntax.as_ref() {
            for &item_handle in s.root_item_handles() {
                if let Item::Use(use_item) = s.root_item(item_handle) {
                    let root = use_item.root.as_ref().map(|r| r.as_str(s));
                    let components: Vec<String> = s
                        .items
                        .identifier_path_members(use_item.components)
                        .iter()
                        .map(|c| c.as_str(s).to_owned())
                        .collect();
                    let importer_file = sources.get(use_item.span.source_id);
                    let importer_root = importer_file
                        .map(|f| f.package_root.as_path())
                        .unwrap_or(&repo_root);
                    let importer_origin = importer_file
                        .map(|f| f.origin)
                        .unwrap_or(source_admission::SourceOrigin::Toolchain);
                    let importer_scope = importer_file
                        .map(|f| f.dependency_scope)
                        .unwrap_or(source_provenance::DependencyScope::Build);
                    if let Some(found) = resolve_build_import_file(
                        &repo_root,
                        importer_root,
                        importer_origin,
                        importer_scope,
                        root,
                        &components,
                    ) {
                        import_queue.push(found);
                    }
                }
            }
        }
        while let Some((file_path, pkg_root, origin, scope)) = import_queue.pop() {
            if loaded_paths.contains(&file_path) {
                continue;
            }
            let Ok(file_text) = std::fs::read_to_string(&file_path) else {
                continue;
            };
            let source_id = sources
                .add_checked_instance(
                    file_path.clone(),
                    file_text.clone(),
                    pkg_root.clone(),
                    None,
                    origin,
                    source_admission::SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            let tokens = Lexer::new(&file_text).tokenize().unwrap();
            let trees = parse_syntax_trees_with_id(source_id, &tokens).unwrap();
            for &item_handle in trees.root_item_handles() {
                if let Item::Use(use_item) = trees.root_item(item_handle) {
                    let root = use_item.root.as_ref().map(|r| r.as_str(&trees));
                    let components: Vec<String> = trees
                        .items
                        .identifier_path_members(use_item.components)
                        .iter()
                        .map(|c| c.as_str(&trees).to_owned())
                        .collect();
                    if let Some(found) = resolve_build_import_file(
                        &repo_root,
                        &pkg_root,
                        origin,
                        scope,
                        root,
                        &components,
                    ) {
                        import_queue.push(found);
                    }
                }
            }
            page += 1;
            let existing = syntax.as_mut().unwrap();
            existing.begin_page(page);
            existing.extend_from(&trees);
            loaded_paths.push(file_path);
        }

        let mut top_level_bindings = vec![crate::source_symbols::SourceScopedTopLevelBinding::new(
            build_source_id,
            prelude_decls_source_id,
            "Build",
        )];
        for file in sources.selected_files() {
            if file.dependency_scope == source_provenance::DependencyScope::Build {
                for (namespace, module_source_id) in &prelude_modules {
                    top_level_bindings.push(
                        crate::source_symbols::SourceScopedTopLevelBinding::prelude_module(
                            file.source_id,
                            *module_source_id,
                            namespace,
                        ),
                    );
                }
            }
        }
        let program = resolve_to_side_table(ResolutionRequest {
            syntax: syntax.unwrap(),
            sources: Some(Arc::new(sources.clone())),
            top_level_bindings,
            retained_base: None,
        });
        assert!(
            program.is_ok(),
            "expected {relative_build_path} to resolve cleanly, got refusals: {:?}",
            program.side_table.refusals()
        );
    }

    // Negative twin 1: unknown `Build::nonexistent_op` and private `Build::request_dependency`
    // called from `build.omg` must fail closed.
    let invalid_build_sources = [
        (
            "unknown Build operation",
            "machine build(builder: @mutable BuildPlan) { Build::nonexistent_op(builder); }",
        ),
        (
            "private Build prelude helper",
            "machine build(builder: @mutable BuildPlan) { Build::retry_artifact(builder); }",
        ),
    ];
    for (label, invalid_build_src) in invalid_build_sources {
        let mut sources = SourceMap::default();
        let mut syntax: Option<syntax_trees::SyntaxTrees> = None;
        let mut page = 1u32;
        let mut prelude_modules = Vec::new();
        for (unit_path, unit_source) in &prelude_units {
            if unit_path == "<build-prelude>" || unit_path == "<build-prelude>/Build/mod.omg" {
                let source_id = sources
                    .add_checked_instance(
                        PathBuf::from(unit_path),
                        unit_source.clone(),
                        PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
                        None,
                        source_admission::SourceOrigin::Toolchain,
                        source_admission::SourceResolutionStratum::Base,
                        source_provenance::DependencyScope::Build,
                    )
                    .source_id;
                parse_and_append_unit(&mut syntax, &mut page, source_id, unit_source).unwrap();
                if unit_path == "<build-prelude>/Build/mod.omg" {
                    prelude_modules.push(("Build", source_id));
                }
            }
        }
        let build_id = sources
            .add_checked_instance(
                PathBuf::from("pkg/build.omg"),
                invalid_build_src.to_owned(),
                PathBuf::from("pkg"),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        parse_and_append_unit(&mut syntax, &mut page, build_id, invalid_build_src).unwrap();
        let bindings: Vec<_> = prelude_modules
            .iter()
            .map(|&(ns, target)| {
                crate::source_symbols::SourceScopedTopLevelBinding::prelude_module(
                    build_id, target, ns,
                )
            })
            .collect();
        let program = resolve_to_side_table(ResolutionRequest {
            syntax: syntax.unwrap(),
            sources: Some(Arc::new(sources)),
            top_level_bindings: bindings,
            retained_base: None,
        });
        assert!(
            program.side_table.refusals().iter().any(|refusal| {
                refusal.span.source_id == build_id
                    && refusal.kind == ResolveRefusalKind::UndeclaredIdentifier
            }),
            "negative twin ({label}) must fail closed with UndeclaredIdentifier in build.omg, got: {:?}",
            program.side_table.refusals()
        );
    }

    // Negative twin 2: a Product-scope file must NOT see `<build-prelude>` declarations unqualified.
    let product_using_build_plan = "machine main(builder: @mutable BuildPlan) {}";
    let mut sources = SourceMap::default();
    let mut syntax: Option<syntax_trees::SyntaxTrees> = None;
    let mut page = 1u32;
    let (prelude_path, prelude_text) = &prelude_units[0];
    let prelude_id = sources
        .add_checked_instance(
            PathBuf::from(prelude_path),
            prelude_text.clone(),
            PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .source_id;
    parse_and_append_unit(&mut syntax, &mut page, prelude_id, prelude_text).unwrap();
    let product_id = sources
        .add_checked_instance(
            PathBuf::from("pkg/main.omg"),
            product_using_build_plan.to_owned(),
            PathBuf::from("pkg"),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    parse_and_append_unit(&mut syntax, &mut page, product_id, product_using_build_plan).unwrap();
    let program = resolve_to_side_table(ResolutionRequest {
        syntax: syntax.unwrap(),
        sources: Some(Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    });
    assert!(
        program.side_table.refusals().iter().any(|refusal| {
            refusal.span.source_id == product_id
                && refusal.kind == ResolveRefusalKind::UndeclaredType
        }),
        "Product-scope file referencing BuildPlan must fail closed with UndeclaredType, got: {:?}",
        program.side_table.refusals()
    );
}

#[test]
fn side_table_resolves_minimal_build_bind_same_package_and_refuses_cross_package_private() {
    let prelude = "
        public data Build {}
        public boundary trait BuildBindingOperations {
            machine prepare(builder: @Build) -> u64 reaches none;
            machine bind(activation: u64) reaches none;
        }
        public machine build_selection_receiver<'activation>(builder: @'activation mutable Build) -> @'activation mutable Build {
            builder
        }
    ";
    let build_text = "
        use main.omg as entries;
        machine build(builder: @mutable Build) {
            Build::bind(builder, linux_x86_64::ProgramEntry, |entries|::one);
        }
    ";
    let main_text = "machine one() reaches none {}";

    // Positive: same-package Build -> Product private entry `|entries|::one` and `Build::bind`
    // with minimal `<build-prelude>` (no separate `<build-prelude>/Build/mod.omg`) resolve cleanly.
    let mut sources = SourceMap::default();
    let build_id = sources
        .add_checked_instance(
            PathBuf::from("package/build.omg"),
            build_text.to_owned(),
            PathBuf::from("package"),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .source_id;
    let prelude_id = sources
        .add_checked_instance(
            PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
            prelude.to_owned(),
            PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .source_id;
    let product_id = sources
        .add_checked_instance(
            PathBuf::from("package/main.omg"),
            main_text.to_owned(),
            PathBuf::from("package"),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;

    let mut syntax = None;
    let mut page = 1u32;
    parse_and_append_unit(&mut syntax, &mut page, build_id, build_text).unwrap();
    parse_and_append_unit(&mut syntax, &mut page, prelude_id, prelude).unwrap();
    parse_and_append_unit(&mut syntax, &mut page, product_id, main_text).unwrap();

    let program = resolve_to_side_table(ResolutionRequest {
        syntax: syntax.unwrap(),
        sources: Some(Arc::new(sources)),
        top_level_bindings: vec![
            crate::source_symbols::SourceScopedTopLevelBinding::new(build_id, prelude_id, "Build"),
            crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                build_id, product_id, "entries",
            ),
        ],
        retained_base: None,
    });
    assert!(
        program.is_ok(),
        "minimal Build::bind with same-package non-public Product entry must resolve cleanly, got: {:?}",
        program.side_table.refusals()
    );

    // Negative twin: cross-package private entry must still fail closed.
    let mut cross_sources = SourceMap::default();
    let cross_build_id = cross_sources
        .add_checked_instance(
            PathBuf::from("pkg_a/build.omg"),
            build_text.to_owned(),
            PathBuf::from("pkg_a"),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .source_id;
    let cross_prelude_id = cross_sources
        .add_checked_instance(
            PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
            prelude.to_owned(),
            PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .source_id;
    let cross_product_id = cross_sources
        .add_checked_instance(
            PathBuf::from("pkg_b/main.omg"),
            main_text.to_owned(),
            PathBuf::from("pkg_b"),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;

    let mut cross_syntax = None;
    let mut cross_page = 1u32;
    parse_and_append_unit(
        &mut cross_syntax,
        &mut cross_page,
        cross_build_id,
        build_text,
    )
    .unwrap();
    parse_and_append_unit(
        &mut cross_syntax,
        &mut cross_page,
        cross_prelude_id,
        prelude,
    )
    .unwrap();
    parse_and_append_unit(
        &mut cross_syntax,
        &mut cross_page,
        cross_product_id,
        main_text,
    )
    .unwrap();

    let cross_program = resolve_to_side_table(ResolutionRequest {
        syntax: cross_syntax.unwrap(),
        sources: Some(Arc::new(cross_sources)),
        top_level_bindings: vec![
            crate::source_symbols::SourceScopedTopLevelBinding::new(
                cross_build_id,
                cross_prelude_id,
                "Build",
            ),
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                cross_build_id,
                cross_product_id,
                "entries",
            ),
        ],
        retained_base: None,
    });
    assert!(
        cross_program.side_table.refusals().iter().any(|refusal| {
            refusal.span.source_id == cross_build_id
                && refusal.kind == ResolveRefusalKind::UndeclaredIdentifier
        }),
        "cross-package private Product entry must fail closed with UndeclaredIdentifier, got: {:?}",
        cross_program.side_table.refusals()
    );
}
