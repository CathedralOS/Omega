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
#[test]
fn long_bound_operands_rewrite_on_a_small_stack() {
    for (label, operand) in [
        ("binary", format!("payload{}", " + 1".repeat(8000))),
        ("member", format!("payload{}", ".next".repeat(8000))),
        ("prefix", format!("{}payload", "~".repeat(8000))),
    ] {
        let source = format!(
            "machine inspect() {{ match packet {{ Packet {{ payload }} -> {operand}, _ -> 0 }}; }}"
        );
        parse_on_small_stack(label, source).expect("long pattern binding");
    }
}

#[test]
fn nested_membership_comparisons_and_scoped_constrained_generics_avoid_exponential_backtracking() {
    let parse_measured =
        |label: &str, source: &str| -> Result<(usize, std::time::Duration), ParseError> {
            let mut scratch = TokenScratch::default();
            let tokens = lex_unit_reusing(source, &mut scratch).expect("test input must lex");
            let source_id = SourceId(1);
            let mut syntax_trees = SyntaxTrees::new(source_id);
            let started = Instant::now();
            let outcome = parse_into(&mut syntax_trees, source_id, &tokens);
            let elapsed = started.elapsed();
            assert!(
                elapsed.as_millis() < 500,
                "{label}: exceeded 500ms budget ({elapsed:?})"
            );
            outcome.map(|_| (syntax_trees.syntax_node_count(), elapsed))
        };

    // Family 1: nested `x in D < (...)` comparisons must scale linearly without speculative type reparsing.
    let mut membership_nodes = Vec::new();
    for depth in [8usize, 16, 28, 60] {
        let source = format!(
            "machine f() {{ y = {}1{}; }}",
            "x in D < (".repeat(depth),
            ")".repeat(depth)
        );
        let (nodes, _) = parse_measured(&format!("membership_compare_{depth}"), &source)
            .expect("nested membership comparison must parse cleanly");
        membership_nodes.push((depth, nodes));
    }
    for window in membership_nodes.windows(2) {
        let (d1, n1) = window[0];
        let (d2, n2) = window[1];
        assert!(n2 > n1, "node count must grow with depth ({d1} -> {d2})");
        assert!(
            n2 * d1 <= n1 * d2 * 2,
            "membership node count grew super-linearly: ({d1}, {n1}) -> ({d2}, {n2})"
        );
    }

    // Family 1 variant with closing `>` tokens followed by non-delimiter operands:
    // must reject chained comparisons cleanly in bounded time.
    for depth in [8usize, 16, 28] {
        let source = format!(
            "machine f() {{ y = {}1{}; }}",
            "x in D < (".repeat(depth),
            ") > 0".repeat(depth)
        );
        let error = parse_measured(&format!("membership_compare_with_gt_{depth}"), &source)
            .expect_err("chained comparison without parentheses must fail closed");
        assert!(
            error
                .message
                .contains("comparison operators cannot be chained without parentheses"),
            "depth {depth}: {error:?}"
        );
    }

    // Family 2: nested `T<...>::M in D` scoped constrained types must parse in one pass.
    let mut scoped_nodes = Vec::new();
    for depth in [8usize, 16, 20, 40] {
        let source = format!(
            "data X = {}U{};",
            "T<".repeat(depth),
            ">::M in D".repeat(depth)
        );
        let (nodes, _) = parse_measured(&format!("scoped_constrained_type_{depth}"), &source)
            .expect("nested scoped constrained type must parse cleanly");
        scoped_nodes.push((depth, nodes));
    }
    for window in scoped_nodes.windows(2) {
        let (d1, n1) = window[0];
        let (d2, n2) = window[1];
        assert!(n2 > n1, "node count must grow with depth ({d1} -> {d2})");
        assert!(
            n2 * d1 <= n1 * d2 * 2,
            "scoped constrained type node count grew super-linearly: ({d1}, {n1}) -> ({d2}, {n2})"
        );
    }

    // Beyond MAX_CALL_DEPTH, nested scoped selections fail closed in bounded time.
    let deep_scoped = format!("data X = {}U{};", "T<".repeat(80), ">::M in D".repeat(80));
    let deep_error = parse_on_small_stack("scoped_constrained_type_80", deep_scoped)
        .expect_err("depth 80 exceeds call-stack cap");
    assert!(deep_error.message.contains("too deep"), "{deep_error:?}");

    // Malformed nested variants must also reject in bounded time without exponential fallback.
    let malformed_membership = format!(
        "machine f() {{ y = {}@{}; }}",
        "x in D < (".repeat(28),
        ")".repeat(28)
    );
    parse_measured("malformed_membership_28", &malformed_membership)
        .expect_err("malformed nested membership must fail closed");

    let malformed_scoped = format!("data X = {}@{};", "T<".repeat(24), ">::M in D".repeat(24));
    parse_measured("malformed_scoped_24", &malformed_scoped)
        .expect_err("malformed nested scoped type must fail closed");

    // Ordinary comparisons, applied domain type equalities, and nested generics retain behavior.
    for (label, source) in [
        (
            "ordinary_compare",
            "machine f(a: u64, b: u64) -> bool8 { a < b }",
        ),
        (
            "applied_domain_type_equality",
            "machine f() requires Value in Small<8> == Other {}",
        ),
        (
            "chained_domain_type_equality",
            "machine f() requires Value in Plain & Small<8> == Other {}",
        ),
        (
            "scoped_constrained_type_equality",
            "machine f() requires T<U>::M in Small<8> == Other {}",
        ),
        (
            "nested_generic_with_domain",
            "data Holder { item: Box<Slice<u8> in Aligned<8>>; }",
        ),
    ] {
        parse_measured(label, source).unwrap_or_else(|error| panic!("{label}: {error:?}"));
    }
}

/// Run the executable pinned to one CPU. Leave the first parse cold and
/// reuse the destination page on the remaining repetitions.
#[test]
#[ignore = "manual single-core parser measurement"]
fn arithmetic_throughput() {
    let source: tokens::SlabStr =
        format!("machine compute() -> u32 {{ {}1 }}", "1 + ".repeat(4998)).into();
    let mut scratch = TokenScratch::default();
    let tokens = lex_unit_reusing(&source, &mut scratch).expect("arithmetic input");
    let source_id = SourceId(1);
    let mut trees = SyntaxTrees::new(source_id);
    let mut nodes = 0;
    let started = Instant::now();
    for _ in 0..452 {
        trees.reset_retain_capacity(source_id);
        let roots =
            source_parser::parse_with_shared_source(&mut trees, source_id, source.clone(), &tokens)
                .expect("arithmetic chain");
        std::hint::black_box(roots);
        nodes += trees.syntax_node_count();
    }
    let elapsed = started.elapsed();
    assert_eq!(nodes, 4_520_000);
    println!(
        "{nodes} nodes in {elapsed:?}, {:.0} nodes/s",
        nodes as f64 / elapsed.as_secs_f64()
    );
}
