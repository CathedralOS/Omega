mod assembly_tests;
mod call_result_selection_tests;
mod constant_use_tests;
mod domain_lookup_tests;
mod equation_specialization_tests;
mod nested_data_tests;
mod package_type_tests;
mod pattern_binding_name_tests;
mod primitive_family_binding_tests;
mod resolved_name_handoff;
mod side_table_tests;

/// Supply the exact authored file used both to parse and to resume body resolution.
pub(super) fn source_request(text: &str) -> super::ResolutionRequest {
    use crate::frontend_fixture::{Lexer, parse_syntax_trees_with_id};
    let mut files = crate::source_inputs::SourceMap::default();
    let id = files.add("test/main.omg".into(), text.to_owned()).source_id;
    let tokens = Lexer::new(text).tokenize().unwrap();
    super::ResolutionRequest {
        syntax: parse_syntax_trees_with_id(id, &tokens).unwrap(),
        sources: Some(std::sync::Arc::new(files)),
        top_level_bindings: Vec::new(),
        retained_base: None,
    }
}

pub(super) fn resolve_side_table(
    text: &str,
) -> symbol_resolved_trees::side_table::ResolvedSyntaxProgram {
    crate::side_table::resolve_to_side_table(source_request(text))
}

pub(super) fn resolve_side_table_with_core(
    source_text: &str,
) -> symbol_resolved_trees::side_table::ResolvedSyntaxProgram {
    use crate::frontend_fixture::Lexer;
    let tokens = Lexer::new(source_text).tokenize().expect("tokens");
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add("domain-lookup/main.omg".into(), source_text.to_owned())
        .source_id;
    let syntax =
        crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).expect("parse");
    let core = std::path::Path::new("core");
    sources.add_with_metadata(
        core.join("proof/foundation.omg"),
        std::str::from_utf8(bundled_declarations::bytes(
            language_core::bundled_files::BundledFile::CoreFoundation,
        ))
        .unwrap()
        .into(),
        core.into(),
        None,
        source_admission::SourceOrigin::Toolchain,
    );
    let imports = crate::fixtures::fixture_local_and_core_imports(&syntax, &sources, core);
    crate::side_table::resolve_to_side_table(super::ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: imports,
        retained_base: None,
    })
}

#[test]
fn a_named_proof_condition_demands_the_helper_it_calls() {
    let source = "machine observed(x: u8) -> bool { x == 0u8 }
let zero(x: u8): bool = observed(x);
let required(x: u8): bool = zero(x);
machine caller(x: u8) requires required(x) {}
machine unused(x: u8) -> bool { x == 1u8 }";
    let frontier = crate::resolver::resolve_deferred(source_request(source)).unwrap();
    let trees = frontier.trees();
    let symbol = |name| {
        trees
            .machines
            .iter()
            .find(|m| trees.symbols.name(m.symbol) == name)
            .unwrap()
            .symbol
    };
    let (caller, observed, unused) = (symbol("caller"), symbol("observed"), symbol("unused"));
    let frontier = frontier
        .complete_machine_bodies(&[caller])
        .unwrap()
        .into_resolved_frontier();
    let demand = frontier.body_demand(&[caller], &[], None).unwrap();
    assert!(demand.deferred_machines.contains(&observed));
    assert!(!demand.deferred_machines.contains(&unused));
}

#[test]
fn computed_measures_require_one_subject_and_a_result_type() {
    use symbol_resolved_trees::side_table::ResolveRefusalKind;
    let owner = "data Counter { value: i32; }";
    for declaration in [
        "measure Counter::Rank(subject: Counter) -> i32 { 0 }",
        "measure Counter::Rank lexicographic { value }",
    ] {
        let source = format!("{owner} {declaration}");
        let program = resolve_side_table(&source);
        assert!(
            program.is_ok(),
            "{declaration}: {:?}",
            program.side_table.refusals()
        );
        let measure_count = program
            .ast
            .root_item_handles()
            .iter()
            .filter(|&&handle| {
                matches!(
                    program.ast.root_item(handle),
                    syntax_trees::item::Item::Measure(_)
                ) && program.item_symbol(handle).is_some()
            })
            .count();
        assert_eq!(measure_count, 1);
    }

    for declaration in [
        "measure Counter::Rank() -> i32 { 0 }",
        "measure Counter::Rank(a: Counter, b: Counter) -> i32 { 0 }",
        "measure Counter::Rank(subject: Counter) { 0 }",
    ] {
        let source = format!("{owner} {declaration}");
        let program = resolve_side_table(&source);
        let refusal = program
            .side_table
            .refusals()
            .iter()
            .find(|refusal| refusal.kind == ResolveRefusalKind::InvalidComputedMeasure)
            .unwrap_or_else(|| {
                panic!(
                    "{declaration}: expected InvalidComputedMeasure, got {:?}",
                    program.side_table.refusals()
                )
            });
        let span = refusal.span.span;
        assert_eq!(&source[span.start..span.end], "Rank");
    }
}

/// The symbols a definition's result type names at its arguments, beside the
/// definition's own binders.
fn definition_result_arguments(
    source: &str,
) -> (Vec<symbols::SymbolHandle>, Vec<symbols::SymbolHandle>) {
    use crate::source_resolved::mathematical::MathematicalType;
    use crate::source_resolved::types::TypeReference;
    let trees = crate::resolver::resolve_complete(source_request(source))
        .unwrap_or_else(|diagnostics| panic!("{source}: {diagnostics:?}"));
    let declarations = &trees.tables.declarations;
    let definition = trees
        .roots
        .mathematical_definitions
        .iter()
        .next()
        .expect("the definition");
    let binders = declarations
        .data_type_parameters
        .span_or_empty(definition.binders)
        .iter()
        .map(|binder| binder.symbol)
        .collect();
    let MathematicalType::Ordinary(TypeReference::Generic(generic)) =
        declarations.mathematical_types.get(definition.result)
    else {
        panic!("the result applies data")
    };
    let named = generic
        .arguments
        .handles()
        .map(
            |argument| match declarations.child_type_references.get(argument) {
                TypeReference::Named { symbol, .. } => *symbol,
                other => panic!("a bare name: {other:?}"),
            },
        )
        .collect();
    (binders, named)
}

#[test]
fn a_definition_names_its_value_binders_inside_its_types() {
    // `Vector` takes a value at both positions, so `Length` and `Total`
    // there are the definition's own binders. Left unresolved, the package
    // review refuses the program for a stale declaration in a carried type.
    let (binders, named) = definition_result_arguments(
        "data Vector<Length: u64, Total: u64> { case Nil; } \
         let retain<Length: u64, Total: u64>(value: Vector<Length, Total>): \
         Vector<Length, Total> = value;",
    );
    assert_eq!(binders.len(), 2);
    assert_eq!(named, binders);
}

#[test]
fn a_value_binder_does_not_stand_where_data_takes_a_type() {
    // `Box` takes a type, and a value binder never hides one.
    let (binders, named) = definition_result_arguments(
        "data Box<T> { value: T; } \
         let keep<Length: u64>(value: Box<Length>): Box<Length> = value;",
    );
    assert_eq!(binders.len(), 1);
    assert_ne!(named, binders);
}

#[test]
fn struct_literals_diagnose_unknown_constructors_and_cases_while_preserving_valid_forms() {
    let valid = "
        data Record { value: i32; }
        data Sum { case Present(value: i32); case Absent; }
        data SumAlias = Sum;
        trait Ops { machine step(value: i32) -> i32; }
        machine impl_step(value: i32) -> i32 { value }
        machine take_ops(ops: Ops) {}
        machine valid_forms() {
            let record: Record = Record { value: 1i32 };
            let variant: Sum = Sum::Present { value: 2i32 };
            let aliased: SumAlias = SumAlias::Present { value: 3i32 };
            take_ops(Ops { step: impl_step });
        }
    ";
    crate::resolver::resolve_complete(source_request(valid)).unwrap_or_else(|diagnostics| {
        panic!("valid struct literals must resolve: {diagnostics:?}")
    });

    for (snippet, expected_case_name, expected_span_text, expect_valid_type) in [
        (
            "data Sum { case Present(value: i32); } machine bad() -> Sum { MissingType { value: 1i32 } }",
            None,
            "MissingType",
            false,
        ),
        (
            "data Sum { case Present(value: i32); } machine bad() -> Sum { Sum::Executable { value: 1i32 } }",
            Some("Executable"),
            "Executable",
            true,
        ),
        (
            "data Sum { case Present(value: i32); } data SumAlias = Sum; machine bad() -> Sum { SumAlias::Executable { value: 1i32 } }",
            Some("Executable"),
            "Executable",
            true,
        ),
    ] {
        use crate::declaration_selection::{
            AuthoredDeclarationSelectionKind as Kind,
            AuthoredDeclarationSelectionLateBinding as LateBinding,
            AuthoredDeclarationSelectionTarget as Target,
        };
        use crate::source_resolved::expression::ExpressionNode;

        let trees = crate::resolver::resolve_complete(source_request(snippet))
            .unwrap_or_else(|diagnostics| panic!("{snippet}: {diagnostics:?}"));
        let (handle, literal) = trees
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .find_map(|(handle, node)| match node {
                ExpressionNode::StructLiteral(literal) => Some((handle, literal)),
                _ => None,
            })
            .expect("struct literal present");
        assert_eq!(
            literal.type_symbol.is_valid(),
            expect_valid_type,
            "{snippet}"
        );
        assert_eq!(
            literal.case_name.as_ref().map(|name| name.as_str()),
            expected_case_name,
            "{snippet}"
        );
        if expect_valid_type {
            assert_eq!(literal.case_symbol, Some(symbols::SymbolHandle::invalid()));
        }
        let selections: Vec<_> = trees
            .tables
            .bodies
            .expressions
            .authored_selection_occurrences(handle)
            .filter_map(|occurrence| trees.authored_declaration_selections().get(occurrence))
            .collect();
        let target_selection = if expect_valid_type {
            selections
                .iter()
                .find(|row| row.kind() == Kind::StructLiteralCase)
                .expect("case selection recorded")
        } else {
            selections
                .iter()
                .find(|row| row.kind() == Kind::StructLiteralType)
                .expect("type selection recorded")
        };
        assert_eq!(
            target_selection.target(),
            Target::LateBound(if expect_valid_type {
                LateBinding::CheckedStructLiteralCase
            } else {
                LateBinding::CheckedStructLiteralType
            })
        );
        let span = target_selection.source_span().span;
        assert_eq!(&snippet[span.start..span.end], expected_span_text);
    }
}
