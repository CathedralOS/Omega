//! Adversarial Stage 02 symbol-resolver depth-hardening regression suite.
//!
//! Verifies that ASTs accepted by the heap-stack Stage 01 parser (such as 500-1000
//! levels of nested parentheses, generic type applications, slice types, or long
//! left-skewed binary operator chains) never overflow the Rust call stack in Stage 02
//! and instead fail closed with `ResolveRefusalKind::DepthLimit`.

use source_lexer::lex_unit_reusing;
use source_parser::parse_into;
use source_text::SourceId;
use std::time::Instant;
use symbol_resolved_trees::side_table::ResolveRefusalKind;
use syntax_trees::SyntaxTrees;
use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};
use tokens::TokenScratch;

fn resolve_on_small_stack(label: &str, source: String) -> Vec<ResolveRefusalKind> {
    let started = Instant::now();
    let label_owned = label.to_owned();
    let handle = std::thread::Builder::new()
        .name(format!("resolver-dos-{label}"))
        .stack_size(1024 * 1024)
        .spawn(move || {
            let mut scratch = TokenScratch::default();
            let tokens = lex_unit_reusing(&source, &mut scratch).expect("input must lex");
            let source_id = SourceId(1);
            let mut syntax_trees = SyntaxTrees::new(source_id);
            parse_into(&mut syntax_trees, source_id, &tokens).expect("input must parse");
            let resolved = resolve_to_side_table(ResolutionRequest {
                syntax: syntax_trees,
                sources: None,
                top_level_bindings: Vec::new(),
            });
            resolved
                .side_table
                .resolve_refusals
                .into_iter()
                .map(|refusal| refusal.kind)
                .collect::<Vec<_>>()
        })
        .expect("spawn resolver worker thread");
    let refusals = handle
        .join()
        .unwrap_or_else(|_| panic!("{label_owned}: resolver panicked or overflowed stack"));
    assert!(
        started.elapsed().as_secs() < 2,
        "{label}: resolver exceeded 2s budget ({:?})",
        started.elapsed()
    );
    refusals
}

#[test]
fn deeply_nested_asts_refuse_cleanly_with_depth_limit_on_1mib_stack() {
    // Parenthesized expressions unwrap during parsing, so 500 nested parens
    // resolve cleanly with zero refusals and zero stack overflow.
    let parens_refusals = resolve_on_small_stack(
        "nested_parens_expr_500",
        format!(
            "machine main() -> u32 {{ {}1u32{} }}",
            "(".repeat(500),
            ")".repeat(500)
        ),
    );
    assert!(
        parens_refusals.is_empty(),
        "nested_parens_expr_500: expected clean resolution, got {parens_refusals:?}"
    );

    // Parser-admitted deep types and expressions up to 1,000 levels resolve iteratively
    // on a 1 MiB worker stack with zero refusals and zero stack overflow.
    let accepted_cases = [
        (
            "nested_slice_types_1000",
            format!(
                "machine main(item: {}u8{}) {{}}",
                "[".repeat(1000),
                "]".repeat(1000)
            ),
        ),
        (
            "nested_generic_types_500",
            format!(
                "data Wrap<T> {{ value: T; }} machine main(item: {}u32{}) {{}}",
                "Wrap<".repeat(500),
                ">".repeat(500)
            ),
        ),
        (
            "binary_chain_expr_1000",
            format!("machine main() -> u32 {{ {}1u32 }}", "1u32 + ".repeat(1000)),
        ),
    ];
    for (label, source) in accepted_cases {
        let refusals = resolve_on_small_stack(label, source);
        assert!(
            refusals.is_empty(),
            "{label}: expected clean iterative resolution on 1 MiB stack, got {refusals:?}"
        );
    }

    // Flat chains exceeding the iterative depth ceiling fail closed with `DepthLimit`
    // without overflowing the 1 MiB stack.
    let refused_cases = [
        (
            "nested_unary_expr_1500",
            format!("machine main() -> bool8 {{ {}true }}", "!".repeat(1500)),
        ),
        (
            "binary_chain_expr_1500",
            format!("machine main() -> u32 {{ {}1u32 }}", "1u32 + ".repeat(1500)),
        ),
    ];

    for (label, source) in refused_cases {
        let refusals = resolve_on_small_stack(label, source);
        assert!(
            refusals.contains(&ResolveRefusalKind::DepthLimit),
            "{label}: expected ResolveRefusalKind::DepthLimit, got {refusals:?}"
        );
    }
}
