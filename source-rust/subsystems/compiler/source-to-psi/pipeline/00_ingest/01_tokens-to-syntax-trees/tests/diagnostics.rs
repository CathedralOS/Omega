// Integration tests verifying structured `ParseRefusalKind` classifications, fault-location spans, and linear-time refusal of unclosed nested argument lists.

use crate::frontend_fixture::Lexer;
use crate::frontend_fixture::parse_syntax_trees;
use diagnostics::{ParseRefusalKind, RefusalKind};

fn parse_error(source: &str) -> parsing::ParseError {
    let tokens = Lexer::new(source)
        .tokenize()
        .expect("tokenization should succeed for diagnostics test");
    parse_syntax_trees(&tokens).expect_err("parse should fail for diagnostics test")
}

fn assert_parse_refusal(source: &str, expected_kind: ParseRefusalKind, expected_slice: &str) {
    let error = parse_error(source);
    assert_eq!(
        error.kind, expected_kind,
        "wrong refusal kind for `{source}` (message: {})",
        error.message
    );
    let actual_slice = &source[error.source_span.span.start..error.source_span.span.end];
    assert_eq!(
        actual_slice, expected_slice,
        "wrong refusal span for `{source}` (message: {})",
        error.message
    );
    let diagnostic = error.into_diagnostic();
    assert_eq!(
        diagnostic.refusal_kind,
        Some(RefusalKind::Parse(expected_kind)),
        "Diagnostic lost structured refusal kind for `{source}`"
    );
}

#[test]
fn retired_ranking_clauses_report_their_replacements() {
    for (clause, expected_slice) in [
        ("terminates { decreases remaining; }", "{"),
        ("decreases remaining;", "decreases"),
        ("increases remaining;", "increases"),
    ] {
        let source = format!("machine walk(remaining: u64) {clause} {{ }}");
        assert_parse_refusal(&source, ParseRefusalKind::RetiredSyntax, expected_slice);
    }
}

#[test]
fn case_payload_field_requires_name_and_type() {
    // Payload fields are NAMED: a bare type with no `name:` is a parse error.
    assert_parse_refusal(
        "data Command { case None; case Say(String); }",
        ParseRefusalKind::UnexpectedToken,
        ")",
    );
}

#[test]
fn bare_variant_member_spelling_is_retired() {
    // The pre-`case` bare `Name;` variant member is no longer accepted.
    assert_parse_refusal(
        "data Direction { North; South; }",
        ParseRefusalKind::RetiredSyntax,
        ";",
    );
}

#[test]
fn incomplete_import_reports_the_missing_filename() {
    assert_parse_refusal("use ", ParseRefusalKind::InvalidImport, "");
}

#[test]
fn retired_state_declaration_names_its_replacement() {
    assert_parse_refusal(
        "machine main { state ready() {} let value: i32; }",
        ParseRefusalKind::RetiredSyntax,
        "state",
    );
}

#[test]
fn raw_bytes_remain_rejected_in_utf16_text_sugar() {
    assert_parse_refusal(
        r#"machine emit() { utf16"\x80" }"#,
        ParseRefusalKind::RawByteStringNotAllowed,
        r#""\x80""#,
    );
}

/// `expressions.md` spells a token-bearing requirement as the ordinary
/// `machine + Name(...)`, the grammar a concrete crowned declaration already
/// uses. The separate `operator` introducer is retired on trait requirements:
/// it refuses with the replacement instead of parsing as an alias.
#[test]
fn a_trait_requirement_carries_its_token_on_the_ordinary_machine_head() {
    let tokens = Lexer::new("trait Ranked { machine < before(left: Self, right: Self) -> bool8; }")
        .tokenize()
        .expect("tokenize");
    parse_syntax_trees(&tokens).expect("a token-bearing trait requirement parses");

    assert_parse_refusal(
        "trait Ranked { operator < before(left: Self, right: Self) -> bool8; }",
        ParseRefusalKind::RetiredSyntax,
        "operator",
    );
}

use source_lexer as lexing;
use source_parser as parsing;

#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;

#[test]
fn authored_module_headers_cannot_replace_a_directory_namespace() {
    for source in [
        "module other; machine check() {}",
        "machine check() {} module other;",
    ] {
        assert_parse_refusal(source, ParseRefusalKind::RetiredSyntax, "module");
    }
}

#[test]
fn module_remains_an_identifier_after_retiring_the_header() {
    let source = "trait Evidence {} module satisfies Evidence {}";
    let tokens = Lexer::new(source).tokenize().expect("tokenize");
    parse_syntax_trees(&tokens).expect("a conformance can be named module");
    assert_parse_refusal("123", ParseRefusalKind::UnexpectedToken, "123");
}

#[test]
fn retired_via_native_binding_syntax_is_refused_and_via_remains_an_identifier() {
    for source in [
        "machine f() satisfies T::m via ForeignBinding::Syscall(1);",
        "machine f() satisfies T::m via ForeignBinding::CompilerIntrinsic;",
        "machine f() satisfies T::m via producer();",
        "machine f() via ForeignBinding::CompilerIntrinsic;",
    ] {
        assert_parse_refusal(source, ParseRefusalKind::RetiredSyntax, "via");
    }

    let source = "machine via(via: u8) -> u8 { via }";
    let tokens = Lexer::new(source).tokenize().expect("tokenize");
    parse_syntax_trees(&tokens).expect("`via` remains an ordinary identifier");
}

#[test]
fn structured_parse_refusal_kinds_distinguish_grammar_families() {
    assert_parse_refusal(
        "machine check(x: u8) -> u8 { transition x { 0 -> 1 1 -> 2 } }",
        ParseRefusalKind::MissingArmComma,
        "1",
    );
    assert_parse_refusal(
        "const LIMIT = 5;",
        ParseRefusalKind::UntypedAnonymousConstant,
        "5",
    );
    assert_parse_refusal(
        "machine f() { let value = 1u32; }",
        ParseRefusalKind::MissingLocalTypeAnnotation,
        "=",
    );
    assert_parse_refusal(
        "machine f() { mutable value = 1u32; }",
        ParseRefusalKind::MissingLocalTypeAnnotation,
        "=",
    );
    assert_parse_refusal(
        "machine f() suspends suspends { }",
        ParseRefusalKind::InvalidClause,
        "suspends",
    );
    assert_parse_refusal(
        "machine f() { asm { nop } }",
        ParseRefusalKind::RetiredSyntax,
        "asm",
    );
}

/// The diagnostic the compiler returns for a file that does not parse, with the
/// `path:line:column:` position and structured refusal kind it reports.
fn parse_file_diagnostic(source: &str) -> diagnostics::Diagnostic {
    let tokens = lexing::lex_unit_reusing(source, &mut tokens::TokenScratch::default())
        .expect("tokenization should succeed for diagnostics test");
    let mut syntax = syntax_trees::SyntaxTrees::default();
    let error = parsing::parse_into(&mut syntax, source_text::SourceId::default(), &tokens)
        .expect_err("parse should fail for diagnostics test");
    let position = source_text::SourcePosition::of(source, error.source_span.span.start);
    error
        .with_location(std::path::PathBuf::from("case.omg"), position)
        .into_diagnostic()
}

/// Each of these errors was once built without a span and so was reported at
/// line 1, column 1 whatever the fault. Every program keeps its fault off the
/// first line, so a position that falls back to the file start fails here.
#[test]
fn errors_found_after_an_expression_is_built_report_where_the_fault_is() {
    let mut wrong = Vec::new();
    for (source, expected_kind, expected_prefix) in [
        (
            "machine main() {\n    let values: [u8; 3] = [1, 2, 3];\n    let tail: @[u8] = values[1..=];\n}\n",
            ParseRefusalKind::InclusiveRangeMissingEnd,
            "case.omg:3:31: ",
        ),
        (
            "machine main() {\n    let values: [u8; 3] = [1, 2, 3];\n    let all: @[u8] = values[..=];\n}\n",
            ParseRefusalKind::InclusiveRangeMissingEnd,
            "case.omg:3:29: ",
        ),
        (
            "machine plan(builder: Build) {\n    builder.roots.bind(slot, entry);\n}\n",
            ParseRefusalKind::RetiredSyntax,
            "case.omg:2:19: ",
        ),
        (
            "machine main() {\n    let size: u64 = (Describe::<u8>)(1);\n}\n",
            ParseRefusalKind::NonCallableDescription,
            "case.omg:2:21: ",
        ),
    ] {
        let reported = parse_file_diagnostic(source);
        if reported.refusal_kind != Some(RefusalKind::Parse(expected_kind)) {
            wrong.push(format!(
                "reported kind `{:?}`, expected `{expected_kind:?}` (message: `{}`)",
                reported.refusal_kind, reported.message
            ));
        }
        if !reported.message.starts_with(expected_prefix) {
            wrong.push(format!(
                "reported `{}`, expected prefix `{expected_prefix}`",
                reported.message
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A source that stops early has no token to blame, so the error points at
/// the end of the file, where the missing token would have been written.
#[test]
fn a_source_that_ends_early_reports_the_end_of_the_file() {
    for (source, expected_prefix) in [
        (
            "machine main() {\n    let size: u64 = 1;\n",
            "case.omg:3:1: ",
        ),
        ("machine main() {\n    let size: u64 =", "case.omg:2:20: "),
    ] {
        let reported = parse_file_diagnostic(source);
        assert_eq!(
            reported.refusal_kind,
            Some(RefusalKind::Parse(ParseRefusalKind::UnexpectedEnd)),
            "unexpected kind for `{source}`: {:?}",
            reported.refusal_kind
        );
        assert!(
            reported.message.starts_with(expected_prefix),
            "reported `{}`, expected prefix `{expected_prefix}`",
            reported.message
        );
    }
}

/// Five unclosed nestings that a parser which tries a generic argument list
/// and rewinds re-reads at every level. Before the parser looked for a
/// list's end ahead of reading it, the first two doubled or worse per level
/// (depth 15 took over ten seconds); each now fails in under a millisecond
/// at depth 60. Depth grows in steps and each step must finish in two
/// seconds, so exponential time fails near depth 20 instead of running for
/// hours, and ordinary load on a shared machine stays far below the bound.
#[test]
fn unclosed_nested_argument_lists_are_refused_without_exponential_rereading() {
    let shapes: [(&str, fn(usize) -> String); 5] = [
        ("type holding expression holding type", |depth| {
            format!("machine f(a: {} !) {{ }}", "A<f::<".repeat(depth))
        }),
        ("the same from an expression", |depth| {
            format!("machine f() {{ _ = {} !; }}", "f::<A<".repeat(depth))
        }),
        ("cast whose type holds a cast", |depth| {
            format!("machine f() {{ _ = {} !; }}", "x as T<".repeat(depth))
        }),
        ("parenthesized pattern holding a match", |depth| {
            format!("machine f() {{ _ = {} !; }}", "match { (".repeat(depth))
        }),
        ("array-shaped argument", |depth| {
            format!("machine f(a: {} !) {{ }}", "A<[".repeat(depth))
        }),
    ];
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            for (name, shape) in shapes {
                for depth in (4..=60).step_by(4) {
                    let source = shape(depth);
                    let tokens = Lexer::new(&source).tokenize().expect("tokenize");
                    let started = std::time::Instant::now();
                    assert!(parse_syntax_trees(&tokens).is_err(), "{name}");
                    let elapsed = started.elapsed();
                    assert!(
                        elapsed < std::time::Duration::from_secs(2),
                        "{name} at depth {depth} took {elapsed:?}"
                    );
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn plain_boolean_reports_storage_choices_at_the_type() {
    for source in [
        "machine f(flag: bool) {}",
        "machine f() -> bool { true }",
        "data Flags { values: [bool; 4]; }",
        "data Container { value: Box<bool>; }",
        "domain bool::Active requires self;",
        "machine f() { take::<bool>(true); }",
        "machine f() { take::<[bool; 1]>([true]); }",
        "machine f() { let flag: bool = false; }",
        "machine f() { let flag: bool8 = true as bool; }",
    ] {
        assert_parse_refusal(source, ParseRefusalKind::RetiredSyntax, "bool");
        assert_eq!(
            parse_error(source).message.as_ref(),
            "Plain `bool` is not supported. Use `bool8` for byte-sized storage or `bool1` for a single bit in a packed layout."
        );
    }
}
