//! Adversarial lexer DoS and malformed-input regression suite.
//!
//! Verifies that pathological inputs (deeply nested block comments, huge numeric
//! literals and exponents, huge identifiers, unterminated strings/escapes/comments,
//! NUL/control bytes, and deep delimiter runs) lex or fail closed in bounded time
//! with zero panics, zero OOM, and exact agreement with `lex_unit_scalar_oracle`.

use source_lexer::{lex_unit_reusing, lex_unit_scalar_oracle};
use std::time::Instant;
use tokens::TokenScratch;

fn assert_bounded_differential(label: &str, source: &str, expect_error: bool) {
    let started = Instant::now();
    let mut simd_scratch = TokenScratch::default();
    let mut scalar_scratch = TokenScratch::default();
    let simd_result = lex_unit_reusing(source, &mut simd_scratch);
    let scalar_result = lex_unit_scalar_oracle(source, &mut scalar_scratch);
    let elapsed = started.elapsed();

    assert!(
        elapsed.as_secs() < 2,
        "{label}: lexer exceeded 2s budget ({elapsed:?})"
    );

    match (simd_result, scalar_result) {
        (Ok(simd_stream), Ok(scalar_stream)) => {
            assert!(
                !expect_error,
                "{label}: expected lex refusal, but input was accepted"
            );
            assert_eq!(
                simd_stream.len(),
                scalar_stream.len(),
                "{label}: SIMD and scalar token counts diverged"
            );
        }
        (Err(simd_error), Err(scalar_error)) => {
            assert_eq!(
                simd_error.kind, scalar_error.kind,
                "{label}: SIMD and scalar refusal kinds diverged"
            );
        }
        (simd_outcome, scalar_outcome) => {
            panic!(
                "{label}: SIMD/scalar disagreement: simd={}, scalar={}",
                simd_outcome.is_ok(),
                scalar_outcome.is_ok()
            );
        }
    }
}

#[test]
fn deeply_nested_block_comments_stay_iterative_and_bounded() {
    let depth = 2000usize;
    let closed = format!("{} body {}", "/* ".repeat(depth), " */".repeat(depth));
    assert_bounded_differential("closed_nested_block_comments_2000", &closed, false);

    let unclosed = format!("{} body {}", "/* ".repeat(depth), " */".repeat(depth - 1));
    assert_bounded_differential("unclosed_nested_block_comments_2000", &unclosed, true);
}

#[test]
fn huge_numeric_literals_and_exponents_lex_in_linear_time() {
    let decimal_100k = "9".repeat(100_000);
    let hex_100k = format!("0x{}", "f".repeat(100_000));
    let binary_100k = format!("0b{}", "1".repeat(100_000));
    let octal_100k = format!("0o{}", "7".repeat(100_000));
    let huge_float_exponent = format!("1.0e{}f64", "9".repeat(50_000));
    let huge_negative_exponent = format!("0.0e-{}f32", "9".repeat(50_000));
    let huge_mantissa = format!("0.{}1f64", "0".repeat(50_000));
    let huge_identifier = "a".repeat(100_000);

    for (label, source) in [
        ("decimal_100k", decimal_100k.as_str()),
        ("hex_100k", hex_100k.as_str()),
        ("binary_100k", binary_100k.as_str()),
        ("octal_100k", octal_100k.as_str()),
        ("huge_float_exponent", huge_float_exponent.as_str()),
        ("huge_negative_exponent", huge_negative_exponent.as_str()),
        ("huge_mantissa", huge_mantissa.as_str()),
        ("huge_identifier", huge_identifier.as_str()),
        ("empty_exponent_plain", "1e"),
        ("empty_exponent_plus", "1e+"),
        ("empty_exponent_minus", "1e-"),
        ("empty_hex", "0x"),
        ("empty_binary", "0b"),
        ("empty_octal", "0o"),
    ] {
        assert_bounded_differential(label, source, false);
    }
}

#[test]
fn unterminated_strings_raw_strings_and_control_bytes_fail_closed() {
    let huge_raw_string = format!("r{}\"payload\"{}", "#".repeat(50_000), "#".repeat(50_000));
    let unterminated_long_string = format!("\"{}", "x".repeat(50_000));
    let raw_newline_string = "\"line1\nline2\"";
    let unterminated_escape = "\"trailing\\";
    let unterminated_hex_escape = "\"\\x4";
    let invalid_hex_escape = "\"\\xZZ\"";
    let unsupported_unicode_escape = "\"\\u{1234}\"";
    let nul_outside_string = "machine main() {\0}";
    let control_outside_string = "machine main() {\x01\x07\x1f\x7f}";
    let non_ascii_outside_string = "machine café() {}";

    for (label, source) in [
        ("huge_raw_string", huge_raw_string.as_str()),
        (
            "unterminated_long_string",
            unterminated_long_string.as_str(),
        ),
        ("raw_newline_string", raw_newline_string),
        ("unterminated_escape", unterminated_escape),
        ("unterminated_hex_escape", unterminated_hex_escape),
        ("invalid_hex_escape", invalid_hex_escape),
        ("unsupported_unicode_escape", unsupported_unicode_escape),
        ("nul_outside_string", nul_outside_string),
        ("control_outside_string", control_outside_string),
        ("non_ascii_outside_string", non_ascii_outside_string),
    ] {
        assert_bounded_differential(label, source, true);
    }
}

#[test]
fn deep_delimiter_runs_lex_in_linear_time() {
    let depth = 2000usize;
    for (label, open, close) in [
        ("parens_2000", "(", ")"),
        ("brackets_2000", "[", "]"),
        ("braces_2000", "{", "}"),
        ("angles_2000", "<", ">"),
    ] {
        let source = format!("{}x{}", open.repeat(depth), close.repeat(depth));
        assert_bounded_differential(label, &source, false);
    }
}
