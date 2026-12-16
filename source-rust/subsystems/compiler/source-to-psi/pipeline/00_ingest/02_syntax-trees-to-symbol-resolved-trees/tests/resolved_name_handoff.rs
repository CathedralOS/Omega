//! Name resolution must hand typing the declaration each written name selects.
//! Typing reads `TableNamePath::symbol` and never looks a name up again, so a
//! name bound to the wrong declaration becomes a program that reads the wrong
//! value or calls the wrong machine, and still type-checks when the two have
//! the same type.
//!
//! The spec rules are in `wiki/spec/language/machines.md` (nested machines
//! cannot capture runtime values from enclosing machines) and
//! `wiki/spec/language/constants.md`, "Evaluation".
//!
//! Each program is built so that the wrong choice is a different, valid
//! binding: a local and a package constant with the same name, and a local
//! with the same name as the value its initializer reads.

use crate::frontend_fixture::Lexer;
use crate::resolver::{ResolutionRequest, resolve_complete as resolve};
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::expression::ExpressionNode;
use symbols::SymbolHandle;

fn resolved_side_table(
    files: &[(&str, &str)],
) -> symbol_resolved_trees::side_table::ResolvedSyntaxProgram {
    crate::side_table::resolve_to_side_table(request_in(
        crate::source_inputs::SourceMap::default(),
        files,
    ))
}

fn side_table_uses(
    program: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    text: &str,
) -> Vec<(
    (usize, usize),
    Option<symbol_resolved_trees::side_table::SymbolId>,
)> {
    let mut found: Vec<_> = program
        .dense_index
        .expressions
        .handles()
        .filter_map(|(_, handle)| {
            let syntax_trees::expression::ExpressionNode::Name { members, .. } =
                program.ast.expressions.expression(handle)
            else {
                return None;
            };
            let member_idents = program.ast.expressions.identifier_path_members(*members);
            let spelled: Vec<&str> = member_idents
                .iter()
                .map(|member| member.as_str(&program.ast))
                .collect();
            let joined = spelled.join("::");
            (joined == text || spelled.join("\\") == text).then(|| {
                let span = member_idents[0].source_span();
                (
                    (span.source_id.0, span.span.start),
                    program.expression_symbol(handle),
                )
            })
        })
        .filter(|((_, start), _)| *start != 0)
        .collect();
    found.sort_by_key(|(at, _)| *at);
    found
}

/// Resolve `files`, each `(path, text)` under the package directory `app`.
fn resolved(files: &[(&str, &str)]) -> SymbolResolvedTrees {
    resolved_in(crate::source_inputs::SourceMap::default(), files)
}

fn resolved_in(
    sources: crate::source_inputs::SourceMap,
    files: &[(&str, &str)],
) -> SymbolResolvedTrees {
    resolve(request_in(sources, files))
        .unwrap_or_else(|refusal| panic!("resolution refused: {refusal:?}"))
}

fn request_in(
    mut sources: crate::source_inputs::SourceMap,
    files: &[(&str, &str)],
) -> ResolutionRequest {
    let mut syntax = syntax_trees::SyntaxTrees::default();
    for (path, text) in files {
        let source = sources
            .add_checked_instance(
                format!("app/{path}").into(),
                *text,
                "app".into(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = Lexer::new(text).tokenize().unwrap();
        let unit = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens)
            .unwrap_or_else(|error| panic!("{path} does not parse: {}", error.message));
        syntax.extend_from(&unit);
    }
    ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    }
}

/// What a name selects: its kind, its path, and where the selected
/// declaration is written as `(file, offset)`, or `None` when it selects
/// nothing.
type Selection = Option<(String, String, (usize, usize))>;

fn selection(trees: &SymbolResolvedTrees, symbol: SymbolHandle) -> Selection {
    symbol.is_valid().then(|| {
        let span = trees
            .symbols
            .symbol_source_span(symbol)
            .expect("a declared symbol has a source span");
        (
            format!("{:?}", trees.symbols.get(symbol).kind),
            trees.symbols.display_path(symbol, "\\"),
            (span.source_id.0, span.span.start),
        )
    })
}

/// The selection of every written name with this text, in source order of
/// `(file, offset)`.
fn uses(trees: &SymbolResolvedTrees, text: &str) -> Vec<((usize, usize), Selection)> {
    let table = &trees.tables.bodies.expressions;
    let mut found: Vec<_> = table
        .iter_expressions()
        .filter_map(|(handle, node)| {
            let ExpressionNode::Name(name) = node else {
                return None;
            };
            let members = table.name_path_members(name.members);
            let spelled: Vec<_> = members.iter().map(|member| member.as_str()).collect();
            (spelled.join("\\") == text).then(|| {
                let span = table.source_span(handle);
                (
                    (span.source_id.0, span.span.start),
                    selection(trees, name.symbol),
                )
            })
        })
        .filter(|((_, start), _)| *start != 0)
        .collect();
    found.sort_by_key(|(at, _)| *at);
    found
}

#[test]
fn a_machine_parameter_uses_the_type_bound_at_an_explicit_universe() {
    use crate::source_resolved::types::TypeReference;

    let mut sources = crate::source_inputs::SourceMap::default();
    let core =
        bundled_declarations::bytes(language_core::bundled_files::BundledFile::CoreFoundation);
    sources.add_with_metadata(
        "core/proof/foundation.omg".into(),
        std::str::from_utf8(core).unwrap().into(),
        "core".into(),
        None,
        source_admission::SourceOrigin::Toolchain,
    );
    let trees = resolved_in(
        sources,
        &[(
            "main.omg",
            r#"use {omega}/language/core/proof/foundation.omg as logic;
           data A {}
           public machine pick<u: |logic|::Level, A: |logic|::Type<u>>(x [erased]: A) {}"#,
        )],
    );
    let machine = trees
        .machines
        .iter()
        .find(|row| row.name.as_str() == "pick")
        .unwrap();
    let selected_binder = trees.data_type_parameters(machine.type_parameters)[1].symbol;
    let state = trees.machine_state(trees.machine_state_handles(machine.states)[0]);
    let TypeReference::Named { symbol, .. } =
        &trees.state_parameters(state.parameters)[0].type_reference
    else {
        panic!("the parameter has a named type");
    };
    assert!(selected_binder.is_valid());
    assert_eq!(*symbol, selected_binder);
}

#[test]
fn a_trait_value_argument_reads_the_providers_parameter_or_the_visible_constant() {
    use crate::source_resolved::types::TypeReference;

    let trees = resolved(&[(
        "main.omg",
        r#"
data K { }
const Tag: u64 = 29u64;
public boundary trait Reading<const N: u64> { machine total() -> u64 reaches none; }
Own<const K: u64> satisfies Reading<K> { machine total() -> u64 { 1u64 } }
Fixed satisfies Reading<Tag> { machine total() -> u64 { 2u64 } }
"#,
    )]);
    let global = trees
        .const_declarations
        .iter()
        .find(|row| trees.symbols.name(row.symbol) == "Tag")
        .unwrap()
        .symbol;
    assert!(global.is_valid());
    assert_eq!(trees.roots.conformances.len(), 2);
    for provider in trees.roots.conformances.iter() {
        let [TypeReference::Named { symbol, .. }] = trees.child_type_references(provider.arguments)
        else {
            panic!("expected a named value argument");
        };
        let expected = match trees.data_type_parameters(provider.type_parameters) {
            [formal] => {
                assert!(formal.symbol.is_valid() && formal.symbol != global);
                formal.symbol
            }
            [] => global,
            _ => panic!("unexpected parameters on provider"),
        };
        assert_eq!(*symbol, expected);
    }
}

/// `default_port` is nested in `connect`, which has a local also named
/// `port`. A nested machine cannot read its enclosing machine's runtime
/// values, so its `port` selects the package constant. The read stays a name
/// for that declaration, and later stages read the value it stores.
#[test]
fn a_constant_read_in_a_nested_machine_selects_the_package_constant() {
    let source = "const port: u32 = 1; machine connect() -> u32 { let port: u32 = 99; \
        default_port() machine default_port() -> u32 { port } }";
    let program = resolved_side_table(&[("main.omg", source)]);
    assert!(
        program.is_ok(),
        "nested constant read should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    let const_symbol = program
        .ast
        .root_item_handles()
        .iter()
        .find_map(|&handle| match program.ast.root_item(handle) {
            syntax_trees::item::Item::Const(constant)
                if constant.name.as_str(&program.ast) == "port" =>
            {
                program.item_symbol(handle)
            }
            _ => None,
        })
        .expect("const port symbol");
    let at = source.rfind("port }").unwrap();
    assert_eq!(
        side_table_uses(&program, "port"),
        [((0, at), Some(const_symbol))]
    );
}

/// `mutable total` introduces one local. The assignment, the read on
/// its right-hand side and the tail all select it, and `seed` selects the
/// parameter.
#[test]
fn every_use_of_a_mutable_local_selects_its_declaration() {
    let source =
        "machine step(seed: u8) -> u8 { mutable total: u8 = seed; total = total + 1; total }";
    let program = resolved_side_table(&[("main.omg", source)]);
    assert!(
        program.is_ok(),
        "mutable local uses should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    let mut totals = source.match_indices("total").map(|(offset, _)| offset);
    let _decl_offset = totals.next().unwrap();
    let expected_offsets: Vec<(usize, usize)> = totals.map(|offset| (0, offset)).collect();
    let total_uses = side_table_uses(&program, "total");
    assert_eq!(total_uses.len(), 3);
    let total_symbol = total_uses[0].1.expect("mutable local symbol");
    assert_eq!(
        total_uses,
        expected_offsets
            .into_iter()
            .map(|at| (at, Some(total_symbol)))
            .collect::<Vec<_>>()
    );
    let seed_uses = side_table_uses(&program, "seed");
    assert_eq!(seed_uses.len(), 1);
    assert_eq!(seed_uses[0].0, (0, source.rfind("seed").unwrap()));
    let seed_symbol = seed_uses[0].1.expect("seed parameter symbol");
    assert_ne!(seed_symbol, total_symbol);
}

/// A local is in scope only after its initializer. In `let x: u32 = x;` the
/// initializer's `x` selects nothing (there is no other `x`), and the tail
/// selects the local. In the control, the initializer reads the parameter
/// and the tail reads the local.
#[test]
fn a_local_is_not_in_scope_in_its_own_initializer() {
    use symbol_resolved_trees::side_table::ResolveRefusalKind;

    let source = "machine read_count(count: u32) -> u32 { let x: u32 = x; x }";
    let program = resolved_side_table(&[("main.omg", source)]);
    assert!(
        program
            .side_table
            .refusals()
            .iter()
            .any(
                |refusal| refusal.kind == ResolveRefusalKind::UndeclaredIdentifier
                    && refusal.span.span.start == 53
            ),
        "self-referencing initializer must refuse with UndeclaredIdentifier: {:?}",
        program.side_table.refusals()
    );
    let x_uses = side_table_uses(&program, "x");
    assert_eq!(x_uses.len(), 2);
    assert_eq!(x_uses[0], ((0, 53), None));
    assert_eq!(x_uses[1].0, (0, 56));
    assert!(x_uses[1].1.is_some());

    let control = "machine read_count(count: u32) -> u32 { let saved: u32 = count; saved }";
    let program = resolved_side_table(&[("main.omg", control)]);
    assert!(
        program.is_ok(),
        "control local initializer should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    let count_uses = side_table_uses(&program, "count");
    let saved_uses = side_table_uses(&program, "saved");
    assert_eq!(count_uses.len(), 1);
    assert_eq!(count_uses[0].0, (0, 57));
    assert_eq!(saved_uses.len(), 1);
    assert_eq!(saved_uses[0].0, (0, 64));
    assert_ne!(count_uses[0].1.unwrap(), saved_uses[0].1.unwrap());
}

/// `use limits.omg;` binds the alias `limits` to that file, and
/// `|limits|::LIMIT` selects the constant it declares
/// (`wiki/spec/language/modules.md`, "Names and imports"). Name resolution
/// binds the file itself when no compiler loader supplied the alias, so a
/// program checked from its sources alone reads the same declaration the
/// Build would bind. In the twins only the import changes: under another
/// alias, or with no import at all, `|limits|::LIMIT` selects nothing, and
/// the read never falls back to the file's declaration by its name.
#[test]
fn a_file_alias_selects_the_declaration_of_the_file_it_imports() {
    use symbol_resolved_trees::side_table::ResolveRefusalKind;

    let value = ("limits.omg", "public const LIMIT: u8 = 7;\n");
    let read = "machine read() -> u8 { |limits|::LIMIT }\n";
    let imported = format!("use limits.omg;\n{read}");
    let program = resolved_side_table(&[("main.omg", &imported), value]);
    assert!(
        program.is_ok(),
        "imported file alias should resolve cleanly: {:?}",
        program.side_table.refusals()
    );
    let limit_symbol = program
        .ast
        .root_item_handles()
        .iter()
        .find_map(|&handle| match program.ast.root_item(handle) {
            syntax_trees::item::Item::Const(constant)
                if constant.name.as_str(&program.ast) == "LIMIT" =>
            {
                program.item_symbol(handle)
            }
            _ => None,
        })
        .expect("public const LIMIT symbol");
    assert_eq!(
        side_table_uses(&program, "|limits|::LIMIT"),
        [((0, imported.rfind("|limits|").unwrap()), Some(limit_symbol))]
    );
    for twin in [format!("use limits.omg as other;\n{read}"), read.to_owned()] {
        let program = resolved_side_table(&[("main.omg", &twin), value]);
        assert!(
            program
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == ResolveRefusalKind::UndeclaredIdentifier),
            "{twin}: expected UndeclaredIdentifier, got {:?}",
            program.side_table.refusals()
        );
        assert_eq!(
            side_table_uses(&program, "|limits|::LIMIT"),
            [((0, twin.rfind("|limits|").unwrap()), None)],
            "{twin}"
        );
    }
}

#[test]
fn a_file_alias_may_use_a_builtin_type_spelling_without_competing_with_the_type() {
    let value = ("u8.omg", "public const LIMIT: u8 = 7;\n");
    let read = "machine read() -> u8 { |u8|::LIMIT }\n";
    for (import, files) in [
        ("use u8.omg;\n", vec![value]),
        (
            "use limits.omg as u8;\n",
            vec![("limits.omg", "public const LIMIT: u8 = 7;\n")],
        ),
    ] {
        let main = format!("{import}{read}");
        let mut sources = vec![("main.omg", main.as_str())];
        sources.extend(files);
        let program = resolved_side_table(&sources);
        assert!(
            program.is_ok(),
            "{import}: builtin-spelled file alias should resolve cleanly: {:?}",
            program.side_table.refusals()
        );
        let limit_symbol = program
            .ast
            .root_item_handles()
            .iter()
            .find_map(|&handle| match program.ast.root_item(handle) {
                syntax_trees::item::Item::Const(constant)
                    if constant.name.as_str(&program.ast) == "LIMIT" =>
                {
                    program.item_symbol(handle)
                }
                _ => None,
            })
            .expect("public const LIMIT symbol");
        assert_eq!(
            side_table_uses(&program, "|u8|::LIMIT"),
            [((0, main.rfind("|u8|").unwrap()), Some(limit_symbol))],
            "{import}"
        );
    }
}

#[test]
fn native_callback_binders_require_the_selected_operation_even_without_a_provider() {
    use crate::source_resolved::data::{MachineParameterContract, TypeParameterKind};
    let handler = ("handler.omg", "public trait Handler { machine run(); }");
    let registrar = |bound: &str| {
        format!(
            "use handler.omg as h; trait Handler {{ machine run(); }}
         boundary trait Registrar {{ machine install<const Selected: {bound}>(
             native callback entry from Selected) reaches none; }}"
        )
    };
    let main = registrar("|h|::Handler::run");
    let program = resolved(&[("main.omg", &main), handler]);
    let owner = program
        .traits
        .iter()
        .find(|owner| owner.is_boundary)
        .unwrap();
    let operation = &program.trait_machine_signatures(owner.machines)[0];
    let TypeParameterKind::Machine {
        contract: MachineParameterContract::Nominal { requirement, .. },
    } = program.data_type_parameters(operation.type_parameters)[0].kind
    else {
        panic!("expected a nominal callback");
    };
    assert_eq!(
        program
            .symbols
            .symbol_source_span(requirement)
            .unwrap()
            .source_id
            .0,
        1
    );

    for bound in ["|h|::Missing::run", "|missing|::Handler::run", "u64"] {
        let main = registrar(bound);
        let errors = resolve(request_in(
            Default::default(),
            &[("main.omg", &main), handler],
        ))
        .unwrap_err();
        let error = &errors[0];
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Resolution(
                diagnostics::ResolutionRefusalKind::InvalidRequirementReference
            )),
            "{errors:?}"
        );
        let span = error.source_span.unwrap().span;
        assert_eq!(&main[span.start..span.end], bound);
    }
}

#[test]
fn native_callback_positions_use_distinct_local_binders_and_names() {
    use diagnostics::ResolutionRefusalKind::{DuplicateParameter, InvalidRequirementReference};
    let registrar = |parameters: &str| {
        format!(
            "trait Handler {{ machine run(); }}
         boundary trait Registrar {{ machine install<const A: Handler::run, const B: Handler::run>(
             {parameters}) reaches none; }}"
        )
    };
    resolved(&[(
        "main.omg",
        &registrar("native callback first from B, x: u8, native callback last from A"),
    )]);
    for (parameters, kind, site) in [
        (
            "native callback entry from Missing",
            InvalidRequirementReference,
            "Missing",
        ),
        (
            "native callback first from A, native callback last from A",
            DuplicateParameter,
            "A",
        ),
        ("x: u8, native callback x from B", DuplicateParameter, "x"),
    ] {
        let main = registrar(parameters);
        let errors = resolve(super::source_request(&main)).unwrap_err();
        assert_eq!(
            errors[0].refusal_kind,
            Some(diagnostics::RefusalKind::Resolution(kind)),
            "{errors:?}"
        );
        let span = errors[0].source_span.unwrap().span;
        assert_eq!(span.start, main.rfind(site).unwrap());
        assert_eq!(&main[span.start..span.end], site);
    }
}

#[test]
fn evidence_binder_children_belong_to_the_imported_trait() {
    let east = (
        "east/schema.omg",
        "use east/parent.omg as base; public trait Reading: |base|::Parent { machine east() -> u32; }",
    );
    let west = (
        "west/schema.omg",
        "use west/parent.omg as base; public trait Reading: |base|::Parent { machine west() -> u32; }",
    );
    for selected in ["east", "west"] {
        let other = if selected == "east" { "west" } else { "east" };
        let importing = format!(
            "use east/schema.omg as east; use west/schema.omg as west;
             machine apply<const Reader: |{selected}|::Reading>() -> u32 {{
                 Reader::{selected}() + Reader::{other}()
             }}"
        );
        for [first, second] in [[east, west], [west, east]] {
            let trees = resolved(&[
                ("main.omg", &importing),
                first,
                second,
                (
                    "east/parent.omg",
                    "public trait Parent { machine from_east() -> u32; }",
                ),
                (
                    "west/parent.omg",
                    "public trait Parent { machine from_west() -> u32; }",
                ),
            ]);
            let machine = trees
                .machines
                .iter()
                .find(|machine| machine.name.as_str() == "apply")
                .unwrap();
            let [reader] = trees.machine_type_parameters(machine) else {
                panic!("one const implementation binder")
            };
            let crate::source_resolved::data::TypeParameterKind::Const {
                type_reference:
                    crate::source_resolved::types::TypeReference::Named {
                        symbol: reading_trait,
                        ..
                    },
            } = &reader.kind
            else {
                panic!("expected named trait type for Reader");
            };
            assert!(reading_trait.is_valid());
            let calls = trees
                .tables
                .bodies
                .expressions
                .iter_expressions()
                .filter_map(|(_, expr)| {
                    let ExpressionNode::Call(call) = expr else {
                        return None;
                    };
                    let receiver_symbol = if call.receiver.is_valid() {
                        match trees.tables.bodies.expressions.expression(call.receiver) {
                            ExpressionNode::Name(path) => path.symbol,
                            _ => SymbolHandle::invalid(),
                        }
                    } else {
                        SymbolHandle::invalid()
                    };
                    Some((call.target.as_str(), receiver_symbol, call.target_symbol))
                })
                .collect::<Vec<_>>();
            assert_eq!(calls.len(), 2);
            for (name, receiver, target) in calls {
                assert_eq!(receiver, reader.symbol);
                if name.ends_with(selected) {
                    assert!(target.is_valid());
                    assert_eq!(trees.symbols.get(target).parent, *reading_trait);
                    assert_eq!(trees.symbols.name(target), selected);
                } else {
                    assert!(name.ends_with(other));
                    assert!(!target.is_valid(), "another trait's method was selected");
                }
            }
        }
    }
}

#[test]
fn machine_identity_arguments_require_callable_declarations() {
    use language_core::bundled_files::BundledFile;

    let reflect =
        std::str::from_utf8(bundled_declarations::bytes(BundledFile::CoreReflect)).unwrap();
    let option = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/types/option.omg"
    ));
    let numeric_policy =
        std::str::from_utf8(bundled_declarations::bytes(BundledFile::CoreNumericPolicy)).unwrap();
    let request_for = |main: &str| {
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut ids = Vec::new();
        for (path, text, origin) in [
            (
                "core/types/option.omg",
                option,
                source_admission::SourceOrigin::Toolchain,
            ),
            (
                "core/math/numeric_policy.omg",
                numeric_policy,
                source_admission::SourceOrigin::Toolchain,
            ),
            (
                "core/types/reflect.omg",
                reflect,
                source_admission::SourceOrigin::Toolchain,
            ),
            ("app/main.omg", main, source_admission::SourceOrigin::User),
        ] {
            let root = if origin == source_admission::SourceOrigin::Toolchain {
                "core"
            } else {
                "app"
            };
            let id = sources
                .add_with_metadata(path.into(), text.into(), root.into(), None, origin)
                .source_id;
            ids.push(id);
            let tokens = Lexer::new(text).tokenize().unwrap();
            let unit = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
            syntax.extend_from(&unit);
        }
        let bindings = vec![
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                ids[2], ids[0], "option",
            ),
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                ids[2],
                ids[1],
                "numeric_policy",
            ),
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                ids[3], ids[2], "reflect",
            ),
        ];
        ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: bindings,
            retained_base: None,
        }
    };
    let source = |argument: &str| {
        format!(
            "use {{omega}}/language/core/types/reflect.omg as reflect;
         trait Callback {{ machine read() -> u32; }}
         trait Holds<const Requirement: |reflect|::CallableInfo> {{}}
         data Wrapper<T> {{ item: T; }}
         machine free() -> u32 {{ 1u32 }}
         Binding satisfies Holds<{argument}> {{}}"
        )
    };
    for argument in [
        "|reflect|::callable(Callback::read)",
        "|reflect|::callable(free)",
    ] {
        let trees = resolve(request_for(&source(argument))).unwrap();
        let binding = trees.conformances.iter().next().unwrap();
        let [crate::source_resolved::types::TypeReference::ConstExpression(expr)] =
            trees.child_type_references(binding.arguments)
        else {
            panic!("callable description expression: {argument}")
        };
        assert!(expr.expression.is_valid(), "{argument}");
    }
    for argument in [
        "Callback::read",
        "free",
        "[u8; 4]",
        "@u8",
        "()",
        "Wrapper<u32> ",
        "4u32",
        "true",
    ] {
        let text = source(argument);
        let Err(errors) = resolve(request_for(&text)) else {
            panic!("resolved a non-callable declaration identity: {argument}");
        };
        let diagnostic = errors
            .iter()
            .find(|error| {
                error.refusal_kind
                    == Some(diagnostics::RefusalKind::Resolution(
                        diagnostics::ResolutionRefusalKind::NonCallableRequirementArgument,
                    ))
            })
            .unwrap_or_else(|| {
                panic!("{argument}: expected NonCallableRequirementArgument, got {errors:?}")
            });
        let span = diagnostic.source_span.expect("conformance trait span").span;
        assert_eq!(&text[span.start..span.end], "Holds");
    }
}

#[test]
fn a_copied_trait_default_reads_its_static_binder_even_beside_a_matching_constant() {
    let trees = resolved(&[(
        "main.omg",
        "const Count: u64 = 37u64;
         trait Stamp<const Count: u64> {
             machine value() -> u64 { Count }
         }
         Selected satisfies Stamp<7u64> {}",
    )]);
    let definition = trees
        .traits
        .iter()
        .find(|declaration| declaration.name.as_str() == "Stamp")
        .unwrap();
    let parameter = &trees.trait_type_parameters(definition)[0];
    let expected = selection(&trees, parameter.symbol);
    let reads = uses(&trees, "Count");
    assert!(!reads.is_empty());
    assert!(
        reads.iter().all(|(_, selected)| *selected == expected),
        "{reads:?}"
    );
}

#[test]
fn a_computed_parent_trait_argument_selects_its_written_machine() {
    let trees = resolved(&[(
        "main.omg",
        "machine size() -> u64 { 7u64 }
         trait Parent<const Count: u64> {}
         trait Child: Parent<size()> {}",
    )]);
    let expressions = &trees.tables.bodies.expressions;
    let calls = expressions
        .iter_expressions()
        .filter_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str() == "size" => {
                Some(call.target_symbol)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let size = trees
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "size")
        .unwrap();
    let [target] = calls.as_slice() else {
        panic!("expected one call to size: {calls:?}");
    };
    let entry = trees.symbols.get(*target);
    assert_eq!(entry.kind, symbols::SymbolKind::State);
    assert_eq!(entry.parent, size.symbol);
}

#[test]
fn indexed_record_parameters_and_evidence_bounds_read_their_own_machine_binders() {
    use crate::source_resolved::data::TypeParameterKind;
    use crate::source_resolved::types::TypeReference;

    let trees = resolved(&[(
        "main.omg",
        "const K: u8 = 9u8;
         trait Reading<const Count: u8> {}
         machine check<const K: u8, const Source: Reading<K>>() -> u8 { K }
         machine second<const K: u8, const Source: Reading<K>>() -> u8 { K }",
    )]);
    let check = trees
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "check")
        .unwrap();
    let [index, record] = trees.machine_type_parameters(check) else {
        panic!("expected two static parameters")
    };
    let TypeParameterKind::Const {
        type_reference: TypeReference::Generic(reading),
    } = &record.kind
    else {
        panic!("expected an applied record carrier")
    };
    let [TypeReference::Named { symbol, .. }] = trees.child_type_references(reading.arguments)
    else {
        panic!("expected one indexed argument")
    };
    assert!(index.symbol.is_valid());
    assert_eq!(*symbol, index.symbol);

    let second = trees
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "second")
        .unwrap();
    let [second_index, second_record] = trees.machine_type_parameters(second) else {
        panic!("expected two static parameters on second")
    };
    let TypeParameterKind::Const {
        type_reference: TypeReference::Generic(second_reading),
    } = &second_record.kind
    else {
        panic!("expected an applied record carrier on second")
    };
    let [TypeReference::Named { symbol, .. }] =
        trees.child_type_references(second_reading.arguments)
    else {
        panic!("expected one indexed argument on second")
    };
    assert!(second_index.symbol.is_valid());
    assert_ne!(index.symbol, second_index.symbol);
    assert_eq!(*symbol, second_index.symbol);
}

#[test]
fn conformance_const_parameters_resolve_their_own_type_and_trait_symbols() {
    use crate::source_resolved::data::TypeParameterKind;
    use crate::source_resolved::types::TypeReference;

    let trees = resolved(&[(
        "main.omg",
        "trait Policy<T> { machine check(value: T) -> bool; }
         trait Holder<T, const P: Policy<T>> {}
         Bound<T, const P: Policy<T>> satisfies Holder<T, P> {}",
    )]);
    let policy = trees
        .traits
        .iter()
        .find(|declaration| declaration.name.as_str() == "Policy")
        .unwrap();
    let bound = trees.conformances.iter().next().unwrap();
    let [t_param, p_param] = trees.data_type_parameters(bound.type_parameters) else {
        panic!("expected T and const P: Policy<T> on conformance")
    };
    let TypeParameterKind::Const {
        type_reference: TypeReference::Generic(applied),
    } = &p_param.kind
    else {
        panic!("expected const Policy<T> parameter on conformance")
    };
    assert_eq!(applied.base_symbol, policy.symbol);
    let [TypeReference::Named { symbol: arg, .. }] = trees.child_type_references(applied.arguments)
    else {
        panic!("expected T argument in Policy<T>")
    };
    assert_eq!(*arg, t_param.symbol);
    let [
        TypeReference::Named { symbol: t_arg, .. },
        TypeReference::Named { symbol: p_arg, .. },
    ] = trees.child_type_references(bound.arguments)
    else {
        panic!("expected T and P arguments to Holder<T, P>")
    };
    assert_eq!(*t_arg, t_param.symbol);
    assert_eq!(*p_arg, p_param.symbol);
}

#[test]
fn computed_indexes_in_callable_schemas_select_the_authored_machine() {
    let trees = resolved(&[(
        "main.omg",
        "trait Reading<const Count: u64> {}
         machine size() -> u64 { 7u64 }
         machine stored<const S: Reading<size()>>() {}
         machine bounded<const S: Reading<size()>>() {}",
    )]);
    let size = trees
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "size")
        .unwrap();
    let calls = trees
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .filter_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target.as_str() == "size" => {
                Some(call.target_symbol)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 2);
    for target in calls {
        assert!(target.is_valid());
        let state = trees.symbols.get(target);
        assert_eq!(state.kind, symbols::SymbolKind::State);
        assert_eq!(state.parent, size.symbol);
    }
}
