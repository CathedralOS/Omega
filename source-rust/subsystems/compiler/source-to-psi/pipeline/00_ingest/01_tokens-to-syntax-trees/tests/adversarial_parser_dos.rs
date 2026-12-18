//! Adversarial parser resource-exhaustion and stack-overflow regression suite.
//!
//! Runs deeply nested constructs (500-2000 levels) on a bounded 1 MiB thread stack
//! (matching Windows's default stack size) to guarantee every recursive grammar path
//! fails closed with a structured `ParseError` rather than `STATUS_STACK_OVERFLOW`
//! or quadratic blowup.

use source_lexer::lex_unit_reusing;
use source_parser::{ParseError, parse_into};
use source_text::SourceId;
use std::time::Instant;
use syntax_trees::SyntaxTrees;
use tokens::TokenScratch;

fn parse_on_small_stack(label: &str, source: String) -> Result<(), ParseError> {
    let started = Instant::now();
    let label_owned = label.to_owned();
    let handle = std::thread::Builder::new()
        .name(format!("parser-dos-{label}"))
        .stack_size(1024 * 1024)
        .spawn(move || {
            let mut scratch = TokenScratch::default();
            let tokens = lex_unit_reusing(&source, &mut scratch).expect("test input must lex");
            let source_id = SourceId(1);
            let mut syntax_trees = SyntaxTrees::new(source_id);
            parse_into(&mut syntax_trees, source_id, &tokens).map(|_| ())
        })
        .expect("spawn parser worker thread");
    let result = handle
        .join()
        .unwrap_or_else(|_| panic!("{label_owned}: parser thread panicked or overflowed stack"));
    assert!(
        started.elapsed().as_secs() < 2,
        "{label}: parser exceeded 2s budget ({:?})",
        started.elapsed()
    );
    result
}

#[test]
fn deeply_nested_declarations_and_modifiers_fail_closed_without_stack_overflow() {
    let cases = [
        (
            "duplicate_public_2000",
            format!("{}machine main() {{}}", "public ".repeat(2000)),
        ),
        (
            "nested_machines_500",
            format!("{}{}", "machine m() { ".repeat(500), "} ".repeat(500)),
        ),
        (
            "nested_machines_2000",
            format!("{}{}", "machine m() { ".repeat(2000), "} ".repeat(2000)),
        ),
        (
            "nested_data_500",
            format!("{}{}", "data D { ".repeat(500), "} ".repeat(500)),
        ),
        (
            "nested_data_2000",
            format!("{}{}", "data D { ".repeat(2000), "} ".repeat(2000)),
        ),
        (
            "inline_nested_data_500",
            format!(
                "data Root {{ {}value: u32; {} }}",
                "f: data D { ".repeat(500),
                "}; ".repeat(500)
            ),
        ),
    ];

    for (label, source) in cases {
        let error = parse_on_small_stack(label, source)
            .expect_err(&format!("{label}: expected clean depth/modifier refusal"));
        assert!(
            !error.message.is_empty(),
            "{label}: diagnostic message must be non-empty"
        );
    }
}

#[test]
fn deeply_nested_transitions_blocks_and_math_types_fail_closed_without_stack_overflow() {
    let cases = [
        (
            "nested_transitions_500",
            format!(
                "machine main(flag: u32) -> u32 {{ {}0u32{} }}",
                "transition flag { _ -> { ".repeat(500),
                " } }".repeat(500)
            ),
        ),
        (
            "nested_transitions_2000",
            format!(
                "machine main(flag: u32) -> u32 {{ {}0u32{} }}",
                "transition flag { _ -> { ".repeat(2000),
                " } }".repeat(2000)
            ),
        ),
        (
            "nested_math_arrows_500",
            format!("math f: {}u32;", "(item: u32) -> ".repeat(500)),
        ),
        (
            "mutual_type_expr_array_length_500",
            format!(
                "machine main() {{ let item: {}u8{} = 0u8; }}",
                "[u8; (1 as ".repeat(500),
                ")]".repeat(500)
            ),
        ),
        (
            "mutual_expr_type_turbofish_500",
            format!(
                "machine main() {{ let item: u32 = {}0u32{}; }}",
                "callee::<[u8; ".repeat(500),
                "]>()".repeat(500)
            ),
        ),
    ];

    for (label, source) in cases {
        let error = parse_on_small_stack(label, source)
            .expect_err(&format!("{label}: expected clean nesting refusal"));
        assert!(
            !error.message.is_empty(),
            "{label}: diagnostic message must be non-empty"
        );
    }
}

#[test]
fn deeply_nested_expressions_and_types_beyond_1024_fail_closed() {
    let depth = 1500usize;
    let cases = [
        (
            "parens_expr_1500",
            format!(
                "machine main() -> u32 {{ {}1u32{} }}",
                "(".repeat(depth),
                ")".repeat(depth)
            ),
        ),
        (
            "brackets_expr_1500",
            format!(
                "machine main() -> u32 {{ {}1u32{} }}",
                "[".repeat(depth),
                "]".repeat(depth)
            ),
        ),
        (
            "calls_expr_1500",
            format!(
                "machine main() -> u32 {{ {}1u32{} }}",
                "f(".repeat(depth),
                ")".repeat(depth)
            ),
        ),
        (
            "generics_type_1500",
            format!(
                "machine main(item: {}u32{}) {{}}",
                "Wrap<".repeat(depth),
                ">".repeat(depth)
            ),
        ),
        (
            "slices_type_1500",
            format!(
                "machine main(item: {}u8{}) {{}}",
                "[".repeat(depth),
                "]".repeat(depth)
            ),
        ),
    ];

    for (label, source) in cases {
        let error = parse_on_small_stack(label, source)
            .expect_err(&format!("{label}: expected clean depth refusal"));
        assert!(
            error.message.contains("too deep"),
            "{label}: expected depth diagnostic, got `{}`",
            error.message
        );
    }
}

#[test]
fn huge_literals_and_wide_positional_patterns_parse_in_bounded_time() {
    let huge_integer = format!(
        "machine main() {{ let item: u64 = {}; }}",
        "9".repeat(50_000)
    );
    let _ = parse_on_small_stack("huge_integer_50k", huge_integer);

    let huge_float = format!(
        "machine main() {{ let item: f64 = 1.0e{}f64; }}",
        "9".repeat(50_000)
    );
    let _ = parse_on_small_stack("huge_float_50k", huge_float);

    let pattern_fields: Vec<String> = (0..1000).map(|index| format!("field_{index}")).collect();
    let wide_pattern = format!(
        "machine main(pair: u32) {{ let ({}) = pair; }}",
        pattern_fields.join(", ")
    );
    let _ = parse_on_small_stack("wide_positional_pattern_1000", wide_pattern);
}
