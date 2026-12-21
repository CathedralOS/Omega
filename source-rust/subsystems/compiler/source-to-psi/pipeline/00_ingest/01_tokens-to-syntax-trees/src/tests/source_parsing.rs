// Tests multi-file `SyntaxTrees` page adoption, source-text custody, import and package path parsing, and `|alias|::` file-qualifier role classification.

use crate::frontend_fixture::Lexer;
use crate::{parse_into as parse, parse_with_shared_source};
use source_text::{SourceId, SourcePosition};
use std::path::PathBuf;
use std::sync::Arc;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::Item;

fn lex_owned(text: &str) -> (Arc<str>, tokens::TokenStream<'static>) {
    let source: Arc<str> = Arc::from(text);
    let tokens = source_lexer::lex_unit_reusing(&source, &mut tokens::TokenScratch::default())
        .unwrap()
        .retain_source(source.clone());
    (source, tokens)
}

#[test]
fn appending_sources_preserves_root_handles_and_source_identity() {
    let mut trees = SyntaxTrees::new(SourceId(11));
    let first_tokens = Lexer::new("data First {} /* trailing trivia */")
        .tokenize()
        .unwrap();
    let first = parse(&mut trees, SourceId(11), &first_tokens)
        .unwrap()
        .items;
    let original = trees.root_item(first[0]).clone();
    let (backing, second_tokens) = lex_owned("data Second {} data Third {}");
    assert!(Arc::ptr_eq(second_tokens.source_owner().unwrap(), &backing));
    let mut page = SyntaxTrees::new_with_generation(SourceId(22), 2);
    let appended =
        parse_with_shared_source(&mut page, SourceId(22), backing.clone(), &second_tokens).unwrap();
    trees.adopt_page(page);
    let second = &appended.items;

    assert_eq!(first.len(), 1);
    assert_eq!(second.len(), 2);
    assert_eq!(trees.root_item_handles(), [first[0], second[0], second[1]]);
    assert!(syntax_trees::SyntaxEquivalent::same_syntax(
        trees.root_item(first[0]),
        &original,
        &trees.text,
        &trees.text
    ));
    for (handle, expected_source) in [(first[0], SourceId(11)), (second[0], SourceId(22))] {
        let Item::Data(data) = trees.root_item(handle) else {
            panic!("data root")
        };
        assert_eq!(data.name.source_span().source_id, expected_source);
    }
    let trivia = Lexer::new(" // no declarations\n ").tokenize().unwrap();
    assert!(
        parse(&mut trees, SourceId(33), &trivia)
            .unwrap()
            .items
            .is_empty()
    );
    assert_eq!(trees.root_item_count(), 3);
}

#[test]
fn parser_retains_one_worker_page_identity_through_nested_handles() {
    const PAGE_IDENTITY: u32 = 7;
    let source_id = SourceId(44);
    let tokens =
        Lexer::new("machine read(value: u64) -> u64 { let selected: u64 = value; selected }")
            .tokenize()
            .unwrap();
    let mut trees = SyntaxTrees::new_with_generation(source_id, PAGE_IDENTITY);
    let roots = parse(&mut trees, source_id, &tokens).unwrap().items;

    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0].generation(), PAGE_IDENTITY);
    assert!(
        trees
            .expressions
            .iter_expressions()
            .all(|(handle, _)| handle.generation() == PAGE_IDENTITY)
    );

    let Item::Machine(machine) = trees.root_item(roots[0]) else {
        panic!("machine root")
    };
    assert_eq!(machine.states.start().generation(), PAGE_IDENTITY);
    for state in trees.items.state_handles(machine.states) {
        assert_eq!(state.generation(), PAGE_IDENTITY);
        let state = trees.items.state(*state);
        assert_eq!(state.parameters.start().generation(), PAGE_IDENTITY);
        assert_eq!(state.statements.start().generation(), PAGE_IDENTITY);
        for parameter in trees.items.state_parameters(state.parameters) {
            assert_eq!(parameter.generation(), PAGE_IDENTITY);
            assert_eq!(
                trees
                    .items
                    .state_parameter(*parameter)
                    .type_reference
                    .generation(),
                PAGE_IDENTITY
            );
        }
        assert!(
            trees
                .items
                .statements(state.statements)
                .iter()
                .all(|statement| statement.generation() == PAGE_IDENTITY)
        );
    }
}

#[test]
fn parse_file_error_reports_source_location_without_affecting_adopted_trees() {
    let mut trees = SyntaxTrees::new(SourceId(11));
    let tokens = Lexer::new("data Retained {} ;").tokenize().unwrap();
    let error = parse(&mut trees, SourceId(22), &tokens).unwrap_err();
    assert_eq!(error.source_span.source_id, SourceId(22));
    assert_eq!(error.source_span.span.start, 17);
    assert_eq!(trees.root_item_count(), 1);
    let Item::Data(data) = trees.root_items().next().unwrap() else {
        panic!("data root")
    };
    assert_eq!(data.name.as_str(&trees), "Retained");

    let mut page = SyntaxTrees::new_with_generation(SourceId(33), 2);
    let (failing_source, failing_tokens) = lex_owned("data Another {}\n  ;");
    let parse_error = parse_with_shared_source(
        &mut page,
        SourceId(33),
        failing_source.clone(),
        &failing_tokens,
    )
    .unwrap_err();
    let position = SourcePosition::of(&failing_source, parse_error.source_span.span.start);
    let error = parse_error
        .with_location(PathBuf::from("appended.omg"), position)
        .into_diagnostic();
    assert!(error.message.starts_with("appended.omg:2:3: "));
    assert_eq!(trees.root_item_count(), 1);
    let Item::Data(data) = trees.root_items().next().unwrap() else {
        panic!("existing syntax remains intact");
    };
    assert_eq!(data.name.as_str(&trees), "Retained");
    assert_eq!(data.name.source_span().source_id, SourceId(22));
}

#[test]
fn import_bounds_preserve_interleaved_root_ordinals() {
    let cases = [
        ("", 0..0, vec![]),
        ("data Only {}", 0..0, vec![]),
        ("use alpha.omg; data Tail {}", 0..1, vec![0]),
        ("data Head {} use alpha.omg;", 1..2, vec![1]),
        (
            "data Head {} use alpha.omg; let pi(): |alpha|::Real = term; data Middle {} use beta.omg; data Tail {}",
            1..4,
            vec![1, 3],
        ),
    ];
    for (text, expected_range, expected_ordinals) in cases {
        let mut trees = SyntaxTrees::default();
        let (source_arc, tokens) = lex_owned(text);
        let roots =
            parse_with_shared_source(&mut trees, SourceId(27), source_arc, &tokens).unwrap();
        assert_eq!(roots.import_range, expected_range);
        let actual = roots.items[roots.import_range.clone()]
            .iter()
            .enumerate()
            .filter_map(|(offset, root)| {
                matches!(trees.root_item(*root), Item::Use(_))
                    .then_some(roots.import_range.start + offset)
            })
            .collect::<Vec<_>>();
        assert_eq!(actual, expected_ordinals);
    }
}

#[test]
fn syntax_names_remain_valid_after_all_token_and_source_rows_are_released() {
    let (source_arc, tokens) = lex_owned("data Retained {}");
    let mut syntax = SyntaxTrees::default();
    let parsed = parse_with_shared_source(&mut syntax, SourceId(55), source_arc, &tokens).unwrap();
    let root = parsed.items[0];
    drop(tokens);
    drop(parsed);
    let Item::Data(data) = syntax.root_item(root) else {
        panic!("data root")
    };
    assert_eq!(data.name.as_str(&syntax), "Retained");
    assert_eq!(data.name.source_span().source_id, SourceId(55));
    let retained_name = data.name.clone();
    let retained_text = syntax.text.clone();
    drop(syntax);
    assert_eq!(retained_name.as_str(&retained_text), "Retained");
}

#[test]
fn float_spellings_share_forest_custody_and_survive_cross_forest_copy() {
    use syntax_trees::expression::ExpressionNode;
    let source: Arc<str> = Arc::from(
        "machine numbers() { let first: f32 = 1.25f32; let second: f64 = -2.5e-2f64; first }",
    );
    let tokens = crate::frontend_fixture::lex_retained(source.clone()).unwrap();
    let syntax = crate::parse_syntax_trees(&tokens).unwrap();
    drop(tokens);
    assert_eq!(
        Arc::strong_count(&source),
        2,
        "one forest owner, no literal owners"
    );
    let original = syntax
        .expressions
        .iter_expressions()
        .filter_map(|(handle, node)| matches!(node, ExpressionNode::Float(_)).then_some(handle))
        .collect::<Vec<_>>();
    assert_eq!(
        original.len(),
        3,
        "positive, unsigned operand, folded negative"
    );
    let expected = original
        .iter()
        .map(|handle| {
            (
                syntax.display_expression_name(*handle),
                syntax.expressions.source_span(*handle),
            )
        })
        .collect::<Vec<_>>();
    assert!(
        expected
            .iter()
            .any(|(spelling, _)| spelling == "-2.5e-2f64")
    );
    let mut copied = SyntaxTrees::default();
    let handles = original
        .iter()
        .map(|handle| copied.copy_expression_from(&syntax, *handle))
        .collect::<Vec<_>>();
    assert_eq!(
        Arc::strong_count(&source),
        3,
        "copies retain one page, not one owner per literal"
    );
    drop(syntax);
    assert_eq!(Arc::strong_count(&source), 2);
    drop(source);
    for (handle, (spelling, span)) in handles.into_iter().zip(expected) {
        assert_eq!(copied.display_expression_name(handle), spelling);
        assert_eq!(copied.expressions.source_span(handle), span);
    }
}

#[test]
fn a_file_used_for_a_product_entry_can_also_be_used_as_build_code() {
    use syntax_trees::item::UseItem;
    let text = r#"
use main.omg as app;
use helper.omg as helper;
use slot.omg;
use provider.omg;
use local.omg;
use types.omg;
use leaf.omg;
machine build(builder: @mutable Build) {
    Build::bind(builder, |helper|::Entry, |app|::main);
    Build::select_provider::<|slot|::Reading<|types|::Row<|leaf|::Word>>, |provider|::Selected<|leaf|::Word>>(builder);
    Helpers::select_provider::<|local|::Reader>(builder);
    |helper|::configure(builder);
}"#;
    let mut trees = SyntaxTrees::new(SourceId(1));
    let tokens = Lexer::new(text).tokenize().unwrap();
    let roots = parse(&mut trees, SourceId(1), &tokens).unwrap();
    let imports = roots
        .items
        .iter()
        .filter_map(|root| match trees.root_item(*root) {
            Item::Use(UseItem {
                alias, qualifiers, ..
            }) => Some((
                alias.as_str(&trees),
                !qualifiers.is_empty()
                    && trees
                        .items
                        .file_qualifiers(*qualifiers)
                        .iter()
                        .all(|usage| usage.role == syntax_trees::item::FileQualifierRole::Product),
            )),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        imports,
        [
            ("app", true),
            ("helper", false),
            ("slot", true),
            ("provider", true),
            ("local", false),
            ("types", true),
            ("leaf", true),
        ]
    );
}

#[test]
fn test_group_registration_marks_requirement_and_adapter_as_product_qualifiers() {
    use syntax_trees::item::{FileQualifierRole, UseItem};
    let text = r#"
use req.omg as req;
use adapter.omg as adapter;
use service.omg as svc;
use other.omg as other;
machine build(builder: @mutable BuildPlan) {
    _ = builder.tests.group::<|req|::Tests::run, |adapter|::with_fixture>();
    _ = builder.tests.service::<|svc|::Svc>();
    _ = |other|::helper();
}"#;
    let mut trees = SyntaxTrees::new(SourceId(1));
    let tokens = Lexer::new(text).tokenize().unwrap();
    let roots = parse(&mut trees, SourceId(1), &tokens).unwrap();
    let imports = roots
        .items
        .iter()
        .filter_map(|root| match trees.root_item(*root) {
            Item::Use(UseItem {
                alias, qualifiers, ..
            }) => Some((
                alias.as_str(&trees),
                trees
                    .items
                    .file_qualifiers(*qualifiers)
                    .iter()
                    .map(|usage| usage.role)
                    .collect::<Vec<_>>(),
            )),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        imports,
        [
            ("req", vec![FileQualifierRole::Product]),
            ("adapter", vec![FileQualifierRole::Product]),
            ("svc", vec![FileQualifierRole::Code]),
            ("other", vec![FileQualifierRole::Code]),
        ]
    );
}

#[test]
fn a_description_uses_the_file_selected_by_the_query_alias() {
    use syntax_trees::item::{FileQualifierRole::*, UseItem};
    let text = "use {omega}/language/core/types/reflect.omg as describe;
        use fake.omg as reflect;
        use {package}/types.omg as types;
        machine run() {
            _ = |describe|::field(|types|::Table::item);
            _ = | /* query */ describe |::field(|types|::Table::item);
            _ = |describe|::parameter(|types|::Reader::run::size);
            _ = |describe|::case_of(|types|::Status::Ready);
            _ = |reflect|::case_of(|types|::Status::Ready);
            _ = |reflect|::field(|types|::Table::item);
            _ = |describe|::field(|types|::compute());
        }";
    let mut trees = SyntaxTrees::new(SourceId(1));
    let tokens = Lexer::new(text).tokenize().unwrap();
    let roots = parse(&mut trees, SourceId(1), &tokens).unwrap();
    let Item::Use(UseItem { qualifiers, .. }) = trees.root_item(roots.items[2]) else {
        panic!("expected the types file import");
    };
    assert_eq!(
        trees
            .items
            .file_qualifiers(*qualifiers)
            .iter()
            .map(|usage| usage.role)
            .collect::<Vec<_>>(),
        [
            Description,
            Description,
            Description,
            Description,
            Code,
            Code,
            Code
        ]
    );
}

#[test]
fn import_qualifiers_follow_their_syntax_page_and_copy_in_source_order() {
    let source = "use z.omg; use idle.omg; use a.omg;
        machine run() { |a|::first(); |z|::second(); |a|::third(); }";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let mut page = SyntaxTrees::new_with_generation(SourceId(2), 2);
    let roots = parse(&mut page, SourceId(2), &tokens).unwrap();
    let mut trees = SyntaxTrees::new(SourceId(1));
    trees.adopt_page(page);
    let mut copied = SyntaxTrees::new(SourceId(3));
    for (index, alias) in ["z", "idle", "a"].into_iter().enumerate() {
        let item = trees.root_item(roots.items[index]);
        let Item::Use(import) = item else {
            panic!("expected import")
        };
        let rows = trees.items.file_qualifiers(import.qualifiers);
        assert!(
            rows.iter().map(|usage| usage.offset).eq(source
                .match_indices(&format!("|{alias}|"))
                .map(|(offset, _)| offset))
        );
        let Item::Use(copy) = copied.copy_item_from(&trees, item) else {
            panic!("expected import")
        };
        assert_eq!(copied.items.file_qualifiers(copy.qualifiers), rows);
        if alias == "idle" {
            assert_eq!(copy.qualifiers, Default::default());
        } else {
            assert_ne!(copy.qualifiers, import.qualifiers);
        }
    }
}

#[test]
fn file_qualifiers_keep_their_enclosing_declaration() {
    use syntax_trees::item::UseItem;
    let source = "use util.omg; machine first(a: |util|::Byte) -> u8 {
        nested()
        machine nested() -> u8 { |util|::one() } }
        machine second() -> u8 { |util|::two() }";
    let mut trees = SyntaxTrees::new(SourceId(1));
    let tokens = Lexer::new(source).tokenize().unwrap();
    let roots = parse(&mut trees, SourceId(1), &tokens).unwrap();
    let Item::Use(UseItem { qualifiers, .. }) = trees.root_item(roots.items[0]) else {
        panic!("expected the file import");
    };
    let owners: Vec<_> = trees
        .items
        .file_qualifiers(*qualifiers)
        .iter()
        .map(|usage| {
            assert!(usage.declaration.end <= usage.offset);
            (
                &source[usage.declaration.start..usage.declaration.end],
                usage.in_machine_body,
            )
        })
        .collect();
    assert_eq!(
        owners,
        [("first", false), ("nested", true), ("second", true)]
    );
}

#[test]
fn refused_package_paths_leave_the_next_span_contiguous() {
    let mut trees = SyntaxTrees::new_with_generation(SourceId(1), 3);
    let retained = Lexer::new("package foundation;").tokenize().unwrap();
    let original = parse(&mut trees, SourceId(1), &retained).unwrap();
    for (source, expected_site) in [
        ("package graphics.", 17..17),
        ("package graphics::self;", 18..22),
        ("package graphics.color:: /* gap */ ;", 35..36),
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        let error = parse(&mut trees, SourceId(2), &tokens).unwrap_err();
        let site = error.source_span.span;
        assert_eq!(site.start..site.end, expected_site);
    }

    let tokens = Lexer::new("package graphics /* gap */ . public :: palette; package layout")
        .tokenize()
        .unwrap();
    let parsed = parse(&mut trees, SourceId(3), &tokens).unwrap();
    assert_eq!(parsed.items.len(), 2);
    for (handle, start, names) in [
        (original.items[0], 1, &["foundation"][..]),
        (parsed.items[0], 2, &["graphics", "public", "palette"][..]),
        (parsed.items[1], 5, &["layout"][..]),
    ] {
        let Item::Package(declaration) = trees.root_item(handle) else {
            panic!("expected a package declaration");
        };
        assert_eq!(declaration.path.start().arena_index(), start);
        assert_eq!(declaration.path.start().generation(), 3);
        let members = trees.items.identifier_path_members(declaration.path);
        assert_eq!(members.len(), names.len());
        for (member, name) in members.iter().zip(names) {
            assert_eq!(member.as_str(&trees), *name);
        }
    }
}

#[test]
fn refused_imports_leave_the_identifier_page_ready_for_the_next_file() {
    let mut trees = SyntaxTrees::new(SourceId(1));
    let first = Lexer::new("use retained.omg;").tokenize().unwrap();
    let roots = parse(&mut trees, SourceId(1), &first).unwrap();
    for source in [
        "use library/;",
        "use library/reader.other;",
        "use library/value-cell.omg;",
        "use library/reader.omg as machine;",
        "use library/value-cell.omg as chosen",
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        parse(&mut trees, SourceId(2), &tokens).unwrap_err();
    }
    let next = Lexer::new("use library/writer.omg;").tokenize().unwrap();
    let appended = parse(&mut trees, SourceId(3), &next).unwrap();
    let Item::Use(retained) = trees.root_item(roots.items[0]) else {
        panic!("expected the original import");
    };
    let Item::Use(writer) = trees.root_item(appended.items[0]) else {
        panic!("expected the following import");
    };
    assert_eq!(
        writer.components.start().arena_index(),
        retained.components.start().arena_index() + 1
    );
    assert_eq!(
        writer.components.start().generation(),
        retained.components.start().generation()
    );
    assert_eq!(
        trees.items.identifier_path_members(retained.components)[0].as_str(&trees),
        "retained"
    );
    let members = trees.items.identifier_path_members(writer.components);
    assert_eq!(members.len(), 2);
    assert_eq!(members[0].as_str(&trees), "library");
    assert_eq!(members[1].source_span(), writer.alias.source_span());
    assert_eq!(writer.alias.as_str(&trees), "writer");
}

#[test]
fn file_imports_keep_their_roots_filenames_and_local_aliases() {
    let text = "use math/vector.omg; use {geometry}/math/value-cell.omg as chosen; use missing/u8.omg; use missing/value.omg as i32; use machine.omg as definitions;";
    let mut trees = SyntaxTrees::new(SourceId(1));
    let tokens = Lexer::new(text).tokenize().unwrap();
    let roots = parse(&mut trees, SourceId(1), &tokens).unwrap();
    let expected = [
        (None, &["math", "vector"][..], "vector"),
        (Some("geometry"), &["math", "value-cell"][..], "chosen"),
        (None, &["missing", "u8"][..], "u8"),
        (None, &["missing", "value"][..], "i32"),
        (None, &["machine"][..], "definitions"),
    ];
    assert_eq!(roots.items.len(), expected.len());
    for (handle, (root, components, alias)) in roots.items.iter().zip(expected) {
        let Item::Use(import) = trees.root_item(*handle) else {
            panic!("expected a file import");
        };
        assert_eq!(import.root.as_ref().map(|name| name.as_str(&trees)), root);
        let members = trees.items.identifier_path_members(import.components);
        assert_eq!(members.len(), components.len());
        for (member, spelling) in members.iter().zip(components) {
            assert_eq!(member.as_str(&trees), *spelling);
        }
        assert_eq!(import.alias.as_str(&trees), alias);
    }
}

#[test]
fn only_the_catalog_path_is_reserved_for_packed_instruction_contracts() {
    for source in [
        "use {omega}/language/core/hardware/assembly_packed_integer.omg;",
        "use omega/language/core/hardware/assembly_packed_integer.omg as other;",
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        let error = parse(&mut SyntaxTrees::new(SourceId(1)), SourceId(1), &tokens).unwrap_err();
        assert_eq!(error.kind, diagnostics::ParseRefusalKind::InvalidImport);
        assert!(
            error
                .message
                .contains("cannot import `assembly_packed_integer.omg`")
        );
        assert_eq!(error.source_span.span.start, 4);
        assert_eq!(error.source_span.span.end, source.len() - 1);
    }
    for source in [
        "use {other}/language/core/hardware/assembly_packed_integer.omg;",
        "use language/core/hardware/assembly_packed_integer.omg;",
        "use {omega}/language/core/assembly_packed_integer.omg;",
        "use omega/language/core/assembly_packed_integer.omg;",
        "use {omega}/language/core/hardware/assembly_packed_integer_extra.omg;",
        "use omegaXlanguage/core/hardware/assembly_packed_integer.omg;",
    ] {
        let tokens = Lexer::new(source).tokenize().unwrap();
        parse(&mut SyntaxTrees::new(SourceId(1)), SourceId(1), &tokens).unwrap();
    }
}

#[test]
fn file_alias_conflicts_follow_spelling_then_source_order() {
    let source =
        "use z.omg; use other.omg as z;\nuse a.omg; use ab.omg; use last.omg as a; use a.omg;";
    let tokens = Lexer::new(source).tokenize().unwrap();
    let error = parse(&mut SyntaxTrees::new(SourceId(1)), SourceId(1), &tokens).unwrap_err();
    assert!(
        error
            .message
            .contains("duplicate file import alias `a`, first imported at line 2, column 5"),
        "{}",
        error.message
    );
    assert_eq!(
        error.source_span.span.start,
        source.find("as a;").unwrap() + 3
    );
    assert_eq!(error.source_span.span.end, error.source_span.span.start + 1);
}

#[test]
fn interleaved_imports_preserve_duplicate_sites_across_inline_capacity() {
    for alias_count in [16, 17] {
        let mut source = String::from("use z.omg; use z.omg; use a.omg; ");
        for ordinal in 0..alias_count - 4 {
            source.push_str(&format!(
                "data Record{ordinal} {{}} use module{ordinal}.omg; "
            ));
        }
        source.push_str("use last.omg as a;");
        let error = crate::tests::parse_error(&source);
        assert!(
            error
                .message
                .contains("duplicate file import alias `a`, first imported at line 1, column 27")
        );
        assert_eq!(error.source_span.span.start, source.rfind("a;").unwrap());
    }
}

#[test]
fn invalid_file_paths_and_aliases_are_refused_at_the_import() {
    let parse_error = |text: &str| {
        let tokens = Lexer::new(text).tokenize().unwrap();
        parse(&mut SyntaxTrees::new(SourceId(1)), SourceId(1), &tokens).unwrap_err()
    };
    let duplicate = parse_error("use audio/text.omg;\nuse {dep}/text.omg;");
    assert!(
        duplicate
            .message
            .contains("duplicate file import alias `text`, first imported at line 1, column 11"),
        "{}",
        duplicate.message
    );
    assert_eq!(duplicate.source_span.span.start, 30);
    for text in [
        "use dir/value-cell.omg;",
        "use dir/value.omg as value-cell;",
        "use /a.omg;",
        "use ./a.omg;",
        "use ../a.omg;",
        "use a/../b.omg;",
        "use helpers;",
        r"use net\wire\Packet;",
        "use net::wire::Packet;",
        "use dir/a;",
        "use dir/a.txt;",
        "use {dep}//x.omg;",
    ] {
        parse_error(text);
    }
}
#[test]
fn a_backslash_cannot_select_an_imported_type_or_machine() {
    for text in [
        r"use net/wire.omg; data Record { field: wire\Packet; }",
        r"use net/wire.omg; machine caller() { wire\send::<u8>(); }",
    ] {
        crate::tests::parse_error(text);
    }
}

#[test]
fn nested_build_binders_keep_the_inner_schema_and_qualifier_owner() {
    use syntax_trees::item::{FileQualifierRole, UseItem};
    let bindings = "Build::bind(builder, |values|::slot, |values|::entry);\n".repeat(6);
    let source = format!(
        r#"
        use values.omg;
        machine outer<const Build: Writer>(builder: @mutable Build) {{
            {bindings}
            machine inner<const Build: u64>(builder: @mutable Build) {{
                Build::bind(builder, |values|::slot, |values|::entry);
            }}
        }}
        trait Writer {{ machine bind(a: u64, b: u64, c: u64); }}
    "#
    );
    let parsed = crate::tests::parse_source(&source);
    let Some(Item::Use(UseItem { qualifiers, .. })) = parsed.root_items().next() else {
        panic!("expected the values import");
    };
    let qualifiers = parsed.items.file_qualifiers(*qualifiers);
    assert_eq!(qualifiers.len(), 14);
    for (index, usage) in qualifiers.iter().enumerate() {
        let (owner, role) = if index < 12 {
            ("outer", FileQualifierRole::Code)
        } else {
            ("inner", FileQualifierRole::Product)
        };
        assert_eq!(
            &source[usage.declaration.start..usage.declaration.end],
            owner
        );
        assert!(usage.in_machine_body);
        assert_eq!(usage.role, role);
    }
}

#[test]
fn root_operand_file_roles_follow_the_declared_build_record() {
    use syntax_trees::item::UseItem;
    for (header, declaration, product_only) in [
        (
            "",
            "Build satisfies Writer { Writer::bind = write; }",
            false,
        ),
        ("<const Build: Writer>", "", false),
        ("<const Build: u64>", "", true),
        ("", "", true),
    ] {
        let text = format!(
            r#"
            use values.omg;
            machine configure{header}(builder: @mutable Build) {{
                Build::bind(builder, |values|::slot, |values|::entry);
            }}
            trait Writer {{ machine bind(a: u64, b: u64, c: u64); }}
            {declaration}
        "#
        );
        let parsed = crate::tests::parse_source(&text);
        let import = parsed.root_items().find_map(|item| match item {
            Item::Use(UseItem { qualifiers, .. }) => Some(
                !qualifiers.is_empty()
                    && parsed
                        .items
                        .file_qualifiers(*qualifiers)
                        .iter()
                        .all(|usage| usage.role == syntax_trees::item::FileQualifierRole::Product),
            ),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        });
        assert_eq!(import, Some(product_only), "{text}");
    }
}

#[test]
fn product_operand_nested_type_arguments_keep_product_file_qualifier_role() {
    use syntax_trees::item::{FileQualifierRole, Item, UseItem};
    let text = r#"
        use main/provider.omg;
        machine configure<const Tag: u64>(builder: @mutable BuildPlan) {
            Build::select_provider::<|provider|::Reading<Tag>, |provider|::FirstReading<[|provider|::Holder<u64>; 2], Tag>>(builder, windows_x86_64);
        }
    "#;
    let parsed = crate::tests::parse_source(text);
    let qualifiers = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Use(UseItem { qualifiers, .. }) => {
                Some(parsed.items.file_qualifiers(*qualifiers))
            }
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .expect("provider use item");
    assert_eq!(qualifiers.len(), 3);
    assert!(
        qualifiers
            .iter()
            .all(|usage| usage.role == FileQualifierRole::Product),
        "{qualifiers:?}"
    );
}

#[test]
fn applied_reflection_records_each_file_qualified_type_in_its_operand() {
    use syntax_trees::item::{FileQualifierRole, Item, UseItem};
    let parsed = crate::tests::parse_source(
        r#"
        use {omega}/language/core/types/reflect.omg as reflection;
        use {api}/types.omg as model;
        machine inspect(input: |model|::Visible) -> |reflection|::FieldInfo {
            |reflection|::field(|model|::Outcome::<[|model|::Visible; 2]>::Ready::value)
        }
    "#,
    );
    let roles = parsed
        .root_items()
        .find_map(|item| match item {
            Item::Use(UseItem {
                alias, qualifiers, ..
            }) if alias.as_str(&parsed) == "model" => Some(
                parsed
                    .items
                    .file_qualifiers(*qualifiers)
                    .iter()
                    .map(|qualifier| qualifier.role)
                    .collect::<Vec<_>>(),
            ),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        })
        .expect("the model file import");
    assert_eq!(
        roles,
        [
            FileQualifierRole::Code,
            FileQualifierRole::Description,
            FileQualifierRole::Description
        ]
    );
}
