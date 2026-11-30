/*
    `machine kit::work` names its callable state `work`. The static pass
    used to ask only for a child named `entry` and left `kit::work()`
    with no target. The call keeps that `work` state.
*/

use crate::resolution::frontend_fixture::Lexer;
use crate::resolution::{ResolutionRequest, resolve};
use crate::source_resolved::expression::ExpressionNode;
use symbols::SymbolKind;

#[test]
fn compiler_queries_resolve_to_declarations_without_stealing_authored_calls() {
    let text = "machine chosen() -> u32 { 1 }\n\
                machine expose(value: @u32) -> address { address_of(value) }\n\
                machine describe() { let layout: CodeLayout = code_layout::<chosen>(); }";
    for query in ["address_of", "code_layout"] {
        let call = resolved_call(text, query);
        assert!(call.target_symbol.is_valid(), "{query} has no declaration");
        assert_eq!(call.symbols_kind, SymbolKind::BuiltinFunction);
    }
    for query in ["address_of", "code_layout"] {
        let text = format!(
            "machine {query}() -> u32 {{ 7 }}\n\
             machine caller() -> u32 {{ {query}() }}"
        );
        let authored = resolved_call(&text, query);
        assert_eq!(authored.symbols_kind, SymbolKind::State);
        assert_eq!(authored.machine_name, query);
    }
    for operation in ["Quotient::lift", "Quotient::define"] {
        // Resolution answers the declaration even when its owning operation
        // must later reject the deliberately missing theorem arguments.
        let query = resolved_call(&format!("machine caller() {{ {operation}(); }}"), operation);
        assert_eq!(query.symbols_kind, SymbolKind::BuiltinFunction);
        let authored = resolved_call_in(
            "Quotient",
            &format!(
                "machine {operation}() -> u32 {{ 7 }} \
                 machine caller() -> u32 {{ {operation}() }}"
            ),
            operation,
        );
        assert_eq!(authored.symbols_kind, SymbolKind::State);
        assert_eq!(authored.machine_name, operation);
    }
}

#[test]
fn root_owned_qualified_calls_retain_the_callable_without_a_value_receiver() {
    let text = r#"
        machine names::identity(value: u32) -> u32 { value }
        machine caller() -> u32 { names::identity(42) }
        machine shadow(names: u32) -> u32 { names::identity(42) }
    "#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources.add("main.omg".into(), text.to_owned()).source_id;
    let tokens = Lexer::new(text).tokenize().expect("tokenize");
    let syntax =
        crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
            .expect("parse");
    let program = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .expect("resolve");
    let expressions = &program.tables.bodies.expressions;
    let calls: Vec<_> = expressions
        .iter_expressions()
        .filter_map(|(_, node)| {
            if let ExpressionNode::Call(call) = node {
                Some(call)
            } else {
                None
            }
        })
        .collect();
    let selected = calls
        .iter()
        .find(|call| call.target.as_str() == "names::identity")
        .expect("root-owned static call");
    assert!(!selected.receiver.is_valid());
    assert_eq!(
        program.symbols.get(selected.target_symbol).kind,
        SymbolKind::State
    );
    let owner = program.symbols.get(selected.target_symbol).parent;
    assert_eq!(program.symbols.name(owner), "names::identity");
    let shadow = calls
        .iter()
        .find(|call| call.receiver.is_valid())
        .expect("the shadowing value stays a runtime receiver");
    let ExpressionNode::Name(path) = expressions.expression(shadow.receiver) else {
        panic!("the actual parameter reference");
    };
    assert!(path.symbol.is_valid());
    assert_eq!(program.symbols.name(path.symbol), "names");
    assert_ne!(program.symbols.get(path.symbol).kind, SymbolKind::Module);
}

#[test]
fn static_module_call_keeps_the_state_named_the_call_target() {
    let text = r#"
        machine kit::work() -> i32 { 1 }
        machine caller() -> i32 { kit::work() }
    "#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_with_metadata(
            "root/kit/main.omg".into(),
            text.to_owned(),
            "root".into(),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let tokens = Lexer::new(text).tokenize().expect("tokenize");
    let syntax =
        crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
            .expect("parse");
    let program = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .expect("resolve");
    let call = program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str() == "kit::work" => Some(call),
            _ => None,
        })
        .expect("the qualified call");
    assert!(
        call.target_symbol.is_valid(),
        "the static pass dropped the state named the call target"
    );
    assert_eq!(
        program.symbols.get(call.target_symbol).kind,
        SymbolKind::State
    );
    assert_eq!(program.symbols.name(call.target_symbol), "work");
    assert_eq!(
        program
            .symbols
            .name(program.symbols.get(call.target_symbol).parent),
        "kit::work"
    );
}

/*
    `kit.work()` resolves its receiver to the module. The old arm looked
    for a child stored as `work`, then a state named `entry`.
    `machine kit::work` is stored as `kit::work`, so the call had no
    target, while `kit::work()` kept the state `work`. Both calls now
    keep that state.
*/
#[test]
fn module_receiver_call_keeps_the_state_named_the_call_target() {
    let text = r#"
        machine kit::work() -> i32 { 1 }
        machine caller() -> i32 { kit.work() }
    "#;
    let call = resolved_call_in("kit", text, "work");
    assert!(
        call.target_symbol.is_valid(),
        "the module receiver dropped the state named the call target"
    );
    assert_eq!(call.symbols_kind, SymbolKind::State);
    assert_eq!(call.state_name, "work");
    assert_eq!(call.machine_name, "kit::work");
}

#[test]
fn file_qualified_machine_call_keeps_the_generated_entry_state() {
    let call = resolved_file_call("machine work() -> i32 { 1 }", "|kit|::work");
    assert_eq!(call.symbols_kind, SymbolKind::State);
    assert_eq!(call.state_name, "entry");
    assert_eq!(call.machine_name, "work");
    assert!(source_is_rejected(
        r"machine caller() -> i32 { kit\work() }"
    ));
}

/*
    A statement call uses the same module receiver as an expression call.
    `kit.work();` keeps the state named `work`.
*/
#[test]
fn module_receiver_statement_matches_the_static_pass() {
    let text = r#"
        machine kit::work() -> i32 { 1 }
        machine caller() { kit.work(); }
    "#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_with_metadata(
            "root/kit/main.omg".into(),
            text.to_owned(),
            "root".into(),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let tokens = Lexer::new(text).tokenize().expect("tokenize");
    let syntax =
        crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
            .expect("parse");
    let program = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .expect("resolve");
    let call = program
        .tables
        .declarations
        .state_statements
        .iter()
        .find_map(|(_, statement)| match statement {
            crate::source_resolved::statement::Statement::Call(call)
                if call.target.as_str() == "work" =>
            {
                Some(call)
            }
            _ => None,
        })
        .expect("the statement call");
    assert!(call.target_symbol.is_valid());
    assert_eq!(
        program.symbols.get(call.target_symbol).kind,
        SymbolKind::State
    );
    assert_eq!(program.symbols.name(call.target_symbol), "work");
    assert_eq!(
        program
            .symbols
            .name(program.symbols.get(call.target_symbol).parent),
        "kit::work"
    );
}

// Selecting a file member in a call leaves ordinary value receivers local.
#[test]
fn file_qualified_calls_and_value_receivers_have_distinct_owners() {
    let library = "public machine work() -> u64 { 7 } public machine sibling() -> u64 { 8 }";
    let caller = r#"
        use {omega}/language/core/kit/work.omg as kit;
        machine expression() -> u64 { |kit|::work() }
        machine statement() { |kit|::work(); }
        machine parameter_shadow(kit: u64) { kit.work(); }
        machine local_shadow() { let kit: u64 = 0; kit.work(); }
        machine unimported() { sibling(); }
    "#;
    let mut sources = crate::source_inputs::SourceMap::default();
    let library_id = sources
        .add_with_metadata(
            "toolchain/kit/work.omg".into(),
            library.into(),
            "toolchain".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
        )
        .source_id;
    let caller_id = sources
        .add_with_metadata(
            "app/main.omg".into(),
            caller.into(),
            "app".into(),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let mut syntax = syntax_trees::SyntaxTrees::new(caller_id);
    for (id, text) in [(library_id, library), (caller_id, caller)] {
        let tokens = Lexer::new(text).tokenize().expect("tokenize retained unit");
        crate::resolution::frontend_fixture::parse(&mut syntax, id, &tokens)
            .expect("parse retained unit");
    }
    let program = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: vec![
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                caller_id, library_id, "kit",
            ),
        ],
        retained_base: None,
    })
    .expect("resolve exact imported callable");
    let work = program
        .machines
        .iter()
        .find(|machine| {
            machine.name.as_str() == "work" && machine.name.source_span().source_id == library_id
        })
        .unwrap();
    let [state] = program.machine_state_handles(work.states) else {
        panic!("one actual supplied work entry")
    };
    let expected = program.machine_state(*state).symbol;
    let expression = program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) if call.target.as_str() == "|kit|::work" => Some(call),
            _ => None,
        })
        .expect("the imported expression call");
    assert_eq!(expression.target_symbol, expected);
    assert!(!expression.receiver.is_valid());
    assert!(
        program
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                "kit",
                &[SymbolKind::Module],
                expression.target.source_span(),
            )
            .is_none(),
        "the import did not expose the namespace itself"
    );
    for (name, shadow) in [
        ("statement", None),
        ("parameter_shadow", Some(SymbolKind::Parameter)),
        ("local_shadow", Some(SymbolKind::Local)),
        ("unimported", None),
    ] {
        let machine = program
            .machines
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        let calls = program
            .machine_state_handles(machine.states)
            .iter()
            .flat_map(|state| {
                program.construction_statements(
                    program.machine_state(*state).construction_statement_span(),
                )
            })
            .filter_map(|node| match node {
                crate::source_resolved::statement::Statement::Call(call) => Some(call),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [call] = calls.as_slice() else {
            panic!("one actual call in {name}")
        };
        if name == "statement" {
            assert_eq!(call.target_symbol, expected);
            assert!(call.receiver.is_empty());
        } else {
            assert!(
                !call.target_symbol.is_valid(),
                "{name} cannot borrow the imported declaration"
            );
            if let Some(kind) = shadow {
                assert!(!call.receiver.is_empty());
                assert!(
                    call.receiver_root_symbol.is_valid(),
                    "{name} keeps its lexical value"
                );
                assert_eq!(program.symbols.get(call.receiver_root_symbol).kind, kind);
            } else {
                assert!(call.receiver.is_empty());
            }
        }
    }
}

/*
    `operator kit::combine` stores the joined path. `kit.combine()` asks
    the module receiver for that spelling and keeps the operator itself.
*/
#[test]
fn module_receiver_call_resolves_a_qualified_operator() {
    let call = resolved_call_in(
        "kit",
        r#"
        operator kit::combine(left: i32, right: i32) -> i32;
        machine caller() -> i32 { kit.combine() }
        "#,
        "combine",
    );
    assert!(call.target_symbol.is_valid());
    assert_eq!(call.symbols_kind, SymbolKind::Operator);
    assert_eq!(call.state_name, "kit::combine");
}

#[test]
fn file_qualified_call_selects_its_operator() {
    let call = resolved_file_call(
        "operator combine(left: i32, right: i32) -> i32;",
        "|kit|::combine",
    );
    assert_eq!(call.symbols_kind, SymbolKind::Operator);
    assert_eq!(call.state_name, "combine");
}

#[test]
fn file_qualified_call_selects_its_proposition() {
    let call = resolved_file_call(
        "proposition holds(a: i32, b: i32) = a == b;",
        "|kit|::holds",
    );
    assert_eq!(call.symbols_kind, SymbolKind::Proposition);
    assert_eq!(call.state_name, "holds");
}

#[test]
fn qualified_proposition_name_is_not_a_declaration() {
    assert!(
        source_is_rejected(
            r#"
            proposition kit::holds(a: i32, b: i32) = a == b;
            "#
        ),
        "a proposition path parsed, so a qualified spelling can be stored"
    );
}

#[test]
fn file_qualified_call_selects_its_mathematical_definition() {
    let call = resolved_file_call("let holds(value: i32): i32 = value;", "|kit|::holds");
    assert_eq!(call.symbols_kind, SymbolKind::MathematicalDefinition);
    assert_eq!(call.state_name, "holds");
}

#[test]
fn qualified_mathematical_name_is_not_a_declaration() {
    assert!(
        source_is_rejected(
            r#"
            let kit::holds(value: i32): i32 = value;
            "#
        ),
        "a mathematical path parsed, so a qualified spelling can be stored"
    );
}

/*
    A static argument reads in the role of the binder it fills. With
    `const u16: u64` in scope, the type binder of `identity` reads the
    builtin type `u16` and the `const` binder of `count` reads the
    constant; before, both read the constant. A parameter `u16` hides the
    constant for the value binder, the type never fills a missing value,
    and a const binder spelled `u16` never hides the type.
*/
#[test]
fn a_static_argument_is_read_by_its_binder_role() {
    let roles = "const u16: u64 = 3;\n\
                 machine identity<T>(value: T) -> T { value }\n\
                 machine count<const N: u64>() -> u64 { N }\n\
                 machine main() {\n\
                     let number: u16 = identity::<u16>(7u16);\n\
                     let n: u64 = count::<u16>();\n\
                 }";
    assert_eq!(
        static_argument_kinds(roles),
        [
            ("identity", Some(SymbolKind::BuiltinType)),
            ("count", Some(SymbolKind::Const)),
        ]
    );
    let hidden = "const u16: u64 = 3;\n\
                  machine count<const N: u64>() -> u64 { N }\n\
                  machine helper(u16: u64) -> u64\n\
                      requires count::<u16>() == 3\n\
                  { count::<u16>() }";
    assert_eq!(
        static_argument_kinds(hidden),
        [
            ("count", Some(SymbolKind::Parameter)),
            ("count", Some(SymbolKind::Parameter)),
        ]
    );
    let missing = "machine count<const N: u64>() -> u64 { N }\n\
                   machine main() { let n: u64 = count::<u16>(); }";
    assert_eq!(static_argument_kinds(missing), [("count", None)]);
    let binder = "machine identity<T>(value: T) -> T { value }\n\
                  machine wrap<const u16: u64>(value: u16) -> u16 { identity::<u16>(value) }";
    assert_eq!(
        static_argument_kinds(binder),
        [("identity", Some(SymbolKind::BuiltinType))]
    );
    let record = "trait Step { machine apply(); }\n\
                  Hold satisfies Step { machine apply() { } }\n\
                  machine count<const Selected: Step>() -> u64 { 0u64 }\n\
                  machine relay<const Selected: Step>() -> u64 { count::<Selected>() }\n\
                  machine main() -> u64 { count::<Hold>() }";
    assert_eq!(
        static_argument_kinds(record),
        [
            ("count", Some(SymbolKind::TypeParameter)),
            ("count", Some(SymbolKind::Conformance)),
        ]
    );
}

/* Each call's target and the kind its first static argument selected. */
fn static_argument_kinds(text: &str) -> Vec<(&'static str, Option<SymbolKind>)> {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources.add("main.omg".into(), text.to_owned()).source_id;
    let tokens = Lexer::new(text).tokenize().expect("tokenize");
    let syntax =
        crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
            .expect("parse");
    let program = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .expect("resolve");
    let mut kinds = program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .filter_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) => {
                let argument = call.machine_arguments.first()?;
                let target = ["identity", "count"]
                    .into_iter()
                    .find(|name| call.target.as_str() == *name)?;
                Some((
                    call.target.source_span(),
                    target,
                    argument
                        .symbol
                        .is_valid()
                        .then(|| program.symbols.get(argument.symbol).kind),
                ))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    kinds.sort_by_key(|(span, _, _)| span.span.start);
    kinds
        .into_iter()
        .map(|(_, target, kind)| (target, kind))
        .collect()
}

struct ResolvedCall {
    symbols_kind: SymbolKind,
    state_name: String,
    machine_name: String,
    target_symbol: symbols::SymbolHandle,
}

#[test]
fn typed_const_record_members_keep_the_declared_schema_requirement() {
    for schema in ["Step", "Child"] {
        for body in ["Selected::apply()", "Selected::apply();"] {
            let text = format!(
                "trait Step {{ machine apply(); }} trait Child: Step {{}} trait Other {{ machine apply(); }} machine relay<const Selected: {schema}>() {{ {body} }}"
            );
            let call = resolved_call(&text, "apply");
            assert_eq!(call.symbols_kind, SymbolKind::State);
            assert_eq!(call.machine_name, "Step");
            assert_eq!(call.state_name, "apply");
        }
    }
}

fn resolved_call(text: &str, target: &str) -> ResolvedCall {
    resolved_call_in("", text, target)
}

fn resolved_call_in(directory: &str, text: &str, target: &str) -> ResolvedCall {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_with_metadata(
            std::path::Path::new("root")
                .join(directory)
                .join("main.omg"),
            text.to_owned(),
            "root".into(),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let tokens = Lexer::new(text).tokenize().expect("tokenize");
    let syntax =
        crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
            .expect("parse");
    let program = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .expect("resolve");
    selected_call(&program, target)
}

fn resolved_file_call(declaration: &str, target: &str) -> ResolvedCall {
    let caller = format!("use api/kit.omg; machine caller() -> i32 {{ {target}() }}");
    let mut sources = crate::source_inputs::SourceMap::default();
    let mut syntax = syntax_trees::SyntaxTrees::default();
    for (path, text) in [
        ("root/api/kit.omg", declaration),
        ("root/main.omg", caller.as_str()),
    ] {
        let source = sources.add_with_metadata(
            path.into(),
            text.to_owned(),
            "root".into(),
            None,
            source_admission::SourceOrigin::User,
        );
        let tokens = Lexer::new(text).tokenize().unwrap();
        crate::resolution::frontend_fixture::parse(&mut syntax, source.source_id, &tokens).unwrap();
    }
    let program = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    })
    .unwrap();
    selected_call(&program, target)
}

fn selected_call(
    program: &crate::source_resolved::SymbolResolvedTrees,
    target: &str,
) -> ResolvedCall {
    let target_symbol = program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .find_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str() == target => {
                Some(call.target_symbol)
            }
            _ => None,
        })
        .or_else(|| {
            program.machines.iter().find_map(|machine| {
                program
                    .machine_state_handles(machine.states)
                    .iter()
                    .find_map(|state| {
                        program
                            .construction_statements(
                                program.machine_state(*state).construction_statement_span(),
                            )
                            .iter()
                            .find_map(|statement| match statement {
                                crate::source_resolved::statement::Statement::Call(call)
                                    if call.target.as_str() == target =>
                                {
                                    Some(call.target_symbol)
                                }
                                _ => None,
                            })
                    })
            })
        })
        .unwrap_or_else(|| panic!("the call `{target}`"));
    ResolvedCall {
        symbols_kind: program.symbols.get(target_symbol).kind,
        state_name: program.symbols.name(target_symbol).to_owned(),
        machine_name: program
            .symbols
            .name(program.symbols.get(target_symbol).parent)
            .to_owned(),
        target_symbol,
    }
}

fn source_is_rejected(text: &str) -> bool {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_with_metadata(
            "root/kit/main.omg".into(),
            text.to_owned(),
            "root".into(),
            None,
            source_admission::SourceOrigin::User,
        )
        .source_id;
    let tokens = Lexer::new(text).tokenize().expect("tokenize");
    crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).is_err()
}

/*
    A Build operand names a declaration the way any other source name does
    (modules spec, "Resolution"). Two files each declare Clock. A provider
    and its required operation must come from the explicitly selected file.
*/
#[test]
fn build_operands_follow_imports_and_refuse_ambiguity() {
    let clock = "public boundary trait Clock { \
                 machine now() -> u64 reaches none crashes none; }";
    let caller = r#"
        data Fixed {}
        machine build(builder: u64) {
            select_provider::<Clock, Fixed>(builder);
            group::<Clock::now>(builder);
        }
    "#;
    let resolve_with = |imports: &[&str], alias: &str| {
        let caller = caller.replace("Clock", &format!("|{alias}|::Clock"));
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut units = Vec::new();
        for path in ["toolchain/a/clock.omg", "toolchain/b/clock.omg"] {
            let id = sources
                .add_with_metadata(
                    path.into(),
                    clock.to_owned(),
                    "toolchain".into(),
                    None,
                    source_admission::SourceOrigin::Toolchain,
                )
                .source_id;
            units.push((id, clock));
        }
        let caller_id = sources
            .add_with_metadata(
                "app/build.omg".into(),
                caller.clone(),
                "app".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        units.push((caller_id, caller.as_str()));
        let mut syntax = syntax_trees::SyntaxTrees::new(caller_id);
        for (id, text) in &units {
            let tokens = Lexer::new(text).tokenize().expect("tokenize unit");
            crate::resolution::frontend_fixture::parse(&mut syntax, *id, &tokens)
                .expect("parse unit");
        }
        let bindings = imports
            .iter()
            .map(|module| {
                let index = if *module == "a" { 0 } else { 1 };
                crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                    caller_id,
                    units[index].0,
                    *module,
                )
            })
            .collect();
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: bindings,
            retained_base: None,
        })
        .expect("resolve Build operands");
        let operand = |target: &str| {
            let symbol = program
                .tables
                .declarations
                .state_statements
                .iter()
                .find_map(|(_, statement)| match statement {
                    crate::source_resolved::statement::Statement::Call(call)
                        if call.target.as_str() == target =>
                    {
                        Some(call.machine_arguments[0].symbol)
                    }
                    _ => None,
                })
                .or_else(|| {
                    program
                        .tables
                        .bodies
                        .expressions
                        .iter_expressions()
                        .find_map(|(_, node)| match node {
                            ExpressionNode::Call(call) if call.target.as_str() == target => {
                                Some(call.machine_arguments[0].symbol)
                            }
                            _ => None,
                        })
                })
                .expect("the Build operation call");
            symbol.is_valid().then(|| {
                let owner = if program.symbols.get(symbol).kind == SymbolKind::Trait {
                    symbol
                } else {
                    program.symbols.get(symbol).parent
                };
                let module = program.symbols.symbol_module(owner);
                (
                    program.symbols.get(symbol).kind,
                    program.symbols.name(module).to_owned(),
                )
            })
        };
        (operand("select_provider"), operand("group"))
    };

    assert_eq!(
        resolve_with(&["a", "b"], "a"),
        (
            Some((SymbolKind::Trait, "a".to_owned())),
            Some((SymbolKind::State, "a".to_owned()))
        ),
        "the imported Clock is the operand"
    );
    assert_eq!(
        resolve_with(&["a", "b"], "b"),
        (
            Some((SymbolKind::Trait, "b".to_owned())),
            Some((SymbolKind::State, "b".to_owned()))
        ),
        "the selected alias determines the operand"
    );
    assert_eq!(
        resolve_with(&["b"], "a"),
        (None, None),
        "the selected alias must have its own binding"
    );
    assert_eq!(
        resolve_with(&[], "a"),
        (None, None),
        "an unimported Clock is unnamed"
    );
}
