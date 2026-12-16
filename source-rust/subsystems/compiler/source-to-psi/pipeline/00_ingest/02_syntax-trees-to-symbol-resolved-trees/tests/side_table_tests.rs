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

    let _legacy = resolve_complete(source_request(source))
        .unwrap_or_else(|diagnostics| panic!("legacy Stage 02 failed: {diagnostics:?}"));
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

    let _legacy = resolve_complete(source_request(source))
        .unwrap_or_else(|diagnostics| panic!("legacy Stage 02 failed: {diagnostics:?}"));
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
            "machine Ghost::method(value: i32) -> i32 { value }",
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

        machine Point::measure(point: @Point) -> i32 { point.x + point.y }
        machine Line::measure(line: @Line) -> i32 { line.length }

        trait Measurable<T> {
            machine score(value: @T) -> i32;
        }

        PointMeasurable satisfies Measurable<Point> {
            machine score(value: @Point) -> i32 { value.x }
        }

        machine identity<T>(value: T) -> T { value }

        machine driver(p: Point, l: Line) -> i32 {
            let a: i32 = Point::measure(@p);
            let b: i32 = Line::measure(@l);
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
