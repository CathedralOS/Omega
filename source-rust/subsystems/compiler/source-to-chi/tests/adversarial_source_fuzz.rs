//! Deterministic adversarial `.omg` source fuzzer for the full `source-compiler` frontend.
//!
//! Feeds 450+ deterministically generated/mutated malformed Omega programs (truncated tokens,
//! 200-deep nested parens/braces/types/expressions, huge/malformed literals, random syntax
//! mutations, and token-soup garbage) through `ParsedStageSources::parse` and
//! `source_compiler::compile`, asserting **zero panics and zero ICEs** on every input.

use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_compiler::compile_product::ProductSourceInputs;
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::{StageSource, compile};
use source_provenance::DependencyScope;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::sync::Arc;

struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        let mut value = self.state;
        value ^= value << 13;
        value ^= value >> 7;
        value ^= value << 17;
        self.state = value;
        value
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

fn compile_source_no_panic(label: &str, text: &str) {
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        let package = PackageKeyIdentity::from_digest([0x42; 32]).expect("valid digest");
        let mut files = SourceMap::default();
        let root = files
            .add_checked_instance(
                Path::new("fuzz").join("main.omg"),
                text,
                "fuzz".into(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;

        let parsed =
            match source_compiler::ParsedStageSources::parse(Arc::new(files), vec![root], vec![]) {
                Ok(parsed) => parsed,
                Err(diags) => return Err(diags),
            };

        let stage = StageSource {
            parsed: std::sync::Arc::new(parsed),
            product: ProductSourceInputs {
                reach_policy: Default::default(),
                build_accounting: None,
                declaration_scope: None,
                build_host: ProductTarget::LinuxX86_64,
                targets: &[],
                realization_targets: &[],
                calling_targets: &[],
                subject: Some(package),
                root_binding_requests: &[],
                policy: Default::default(),
                default_provider_selections: &[],
                native_bindings: Default::default(),
                optimizations: Default::default(),
                proof_index_expansion_terms:
                    lowered_program_to_checked_program::DEFAULT_PROOF_INDEX_EXPANSION_TERMS as u64,
                automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            },
        };
        compile(stage, None).map(|_| ())
    }));

    match outcome {
        Ok(Ok(())) => {}
        Ok(Err(diagnostics)) => {
            for diag in &diagnostics {
                let message = format!("{diag:?}").to_ascii_lowercase();
                assert!(
                    !message.contains("internal compiler error")
                        && !message.contains("panicked at"),
                    "{label}: ICE diagnostic on malformed input:\n{diag:?}\n--- source ---\n{text}"
                );
            }
        }
        Err(payload) => {
            let panic_msg = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("<non-string panic>");
            panic!(
                "{label}: frontend panicked with `{panic_msg}` on input:\n--- source ---\n{text}"
            );
        }
    }
}

const SEED_PROGRAMS: &[&str] = &[
    r#"
data Pair<A, B> { first: A; second: B; }
data Boxed<T, const N: u64> { items: [T; N]; tag: u64; }
machine sum<const N: u64>(b: Boxed<u32, N>) -> u32
requires N > 0u64 && N <= 8u64 {
    transition { _ -> loop_sum(0u64, 0u32) }
    machine loop_sum(idx: u64, acc: u32) -> u32
    requires idx <= N
    terminates by N - idx {
        transition idx < N {
            true -> loop_sum(idx + 1u64, acc +% b.items[idx]),
            false -> acc,
        }
    }
}
machine main() {
    let p: Pair<u32, u64> = Pair::<u32, u64> { first: 1u32, second: 2u64 };
    let _x: u32 = p.first;
}
"#,
    r#"
trait Op<T> {
    machine apply(value: T) -> T reaches none;
}
machine inc(value: u32) -> u32 reaches none { value +% 1u32 }
Inc satisfies Op<u32> { Op::apply = inc; }
machine run_op<T, const F: Op<T>>(value: T) -> T { F::apply(value) }
machine main() { let _y: u32 = run_op::<u32, Inc>(41u32); }
"#,
    r#"
data Option<T> {
    case None;
    case Some(value: T);
}
machine unwrap_or(opt: Option<u32>, fallback: u32) -> u32 {
    transition opt {
        Option::<u32>::None -> fallback,
        Option::<u32>::Some { value } -> value,
    }
}
machine main() { let _v: u32 = unwrap_or(Option::<u32>::Some { value: 7u32 }, 0u32); }
"#,
    r#"
machine check_views(input: @[u8]) -> u8 {
    transition input.length > 0u64 {
        true -> input[0],
        false -> 0u8,
    }
}
machine main() {
    let arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let _b: u8 = check_views(@arr);
}
"#,
];

#[test]
fn truncated_valid_programs_never_panic_or_ice() {
    let mut case_count = 0usize;
    for (seed_index, program) in SEED_PROGRAMS.iter().enumerate() {
        let bytes = program.as_bytes();
        // Test 25 evenly spaced truncation points per seed program (100 total).
        for step in 0..25usize {
            let mut cut = (bytes.len() * step) / 25;
            while cut > 0 && !program.is_char_boundary(cut) {
                cut -= 1;
            }
            let truncated = &program[..cut];
            compile_source_no_panic(&format!("trunc-s{seed_index}-p{step}"), truncated);
            case_count += 1;
        }
    }
    assert_eq!(case_count, 100);
}

#[test]
fn deeply_nested_syntax_constructs_never_panic_or_ice() {
    let mut cases: Vec<(String, String)> = Vec::new();

    // 200-deep nested parentheses in expression
    {
        let open = "(".repeat(200);
        let close = ")".repeat(200);
        cases.push((
            "nested-parens-200".into(),
            format!("machine main() {{ let _x: u32 = {open}1u32{close}; }}"),
        ));
    }

    // 200-deep nested braces in block
    {
        let open = "{ ".repeat(200);
        let close = " }".repeat(200);
        cases.push((
            "nested-braces-200".into(),
            format!("machine main() {open} let _x: u32 = 1u32; {close}"),
        ));
    }

    // 200-deep nested generic type arguments
    {
        let open = "Wrap<".repeat(200);
        let close = ">".repeat(200);
        cases.push((
            "nested-generic-types-200".into(),
            format!("data Wrap<T> {{ v: T; }}\nmachine main(x: {open}u32{close}) {{}}"),
        ));
    }

    // 200-deep nested array brackets
    {
        let open = "[".repeat(200);
        let close = "; 1]".repeat(200);
        cases.push((
            "nested-array-types-200".into(),
            format!("machine main(x: {open}u8{close}) {{}}"),
        ));
    }

    // 200-deep nested reference types
    {
        let refs = "@".repeat(200);
        cases.push((
            "nested-ref-types-200".into(),
            format!("machine main(x: {refs}u32) {{}}"),
        ));
    }

    // 200-deep unclosed parens / braces / brackets / angle brackets
    cases.push(("unclosed-parens-200".into(), "(".repeat(200)));
    cases.push(("unclosed-braces-200".into(), "{".repeat(200)));
    cases.push(("unclosed-brackets-200".into(), "[".repeat(200)));
    cases.push((
        "unclosed-generics-200".into(),
        format!("data A<T> {{ x: {}u32", "A<".repeat(200)),
    ));

    // 200-long binary expression chain
    {
        let mut expr = String::from("1u32");
        for _ in 0..200 {
            expr.push_str(" +% 1u32");
        }
        cases.push((
            "binary-chain-200".into(),
            format!("machine main() {{ let _x: u32 = {expr}; }}"),
        ));
    }

    // 200-long field projection chain
    {
        let mut expr = String::from("a");
        for _ in 0..200 {
            expr.push_str(".b");
        }
        cases.push((
            "field-chain-200".into(),
            format!("machine main() {{ let _x: u32 = {expr}; }}"),
        ));
    }

    // 100-deep nested match expressions
    {
        let mut src = String::from("machine main(flag: bool8) {\nlet _x: u32 = ");
        for _ in 0..100 {
            src.push_str("match flag { true -> ");
        }
        src.push_str("1u32");
        for _ in 0..100 {
            src.push_str(", false -> 0u32 }");
        }
        src.push_str(";\n}");
        cases.push(("nested-match-100".into(), src));
    }

    // 150-deep nested machine declarations
    {
        let mut src = String::from("machine main() {\n");
        for depth in 0..150 {
            src.push_str(&format!("machine m{depth}() {{\n"));
        }
        for _ in 0..150 {
            src.push_str("}\n");
        }
        src.push_str("}\n");
        cases.push(("nested-machines-150".into(), src));
    }

    for (label, source) in &cases {
        compile_source_no_panic(label, source);
    }
    assert!(cases.len() >= 13);
}

#[test]
fn huge_and_malformed_literals_never_panic_or_ice() {
    let huge_digits = "9".repeat(500);
    let huge_hex = "F".repeat(500);
    let huge_bin = "1".repeat(500);
    let huge_ident = "a".repeat(2048);

    let cases: Vec<(&str, String)> = vec![
        (
            "huge-decimal-u64",
            format!("machine main() {{ let _x: u64 = {huge_digits}u64; }}"),
        ),
        (
            "huge-decimal-unsuffixed",
            format!("machine main() {{ let _x: u64 = {huge_digits}; }}"),
        ),
        (
            "huge-hex-u64",
            format!("machine main() {{ let _x: u64 = 0x{huge_hex}u64; }}"),
        ),
        (
            "huge-bin-u64",
            format!("machine main() {{ let _x: u64 = 0b{huge_bin}u64; }}"),
        ),
        (
            "huge-width-suffix",
            "machine main() { let _x: u<99999999999999999999> = 1; }".into(),
        ),
        (
            "zero-width-int",
            "machine main() { let _x: u<0> = 0; }".into(),
        ),
        (
            "huge-array-len",
            "machine main() { let _x: [u8; 999999999999999999] = [0u8; 999999999999999999]; }"
                .into(),
        ),
        (
            "huge-float-exp",
            "machine main() { let _x: f64 = 1.0e999999999999f64; }".into(),
        ),
        (
            "malformed-radix-bin",
            "machine main() { let _x: u32 = 0b2345u32; }".into(),
        ),
        (
            "malformed-radix-hex",
            "machine main() { let _x: u32 = 0xZZZu32; }".into(),
        ),
        (
            "unterminated-string",
            "machine main() { let _s = \"unterminated string literal".into(),
        ),
        (
            "invalid-escape",
            "machine main() { let _s = \"\\q\\xZZ\\u{FFFFFFFF}\"; }".into(),
        ),
        (
            "unterminated-block-comment",
            "/* unterminated /* nested comment machine main() {}".into(),
        ),
        (
            "null-byte-in-source",
            "machine main() { \0 let _x: u32 = 1u32; }".into(),
        ),
        (
            "huge-identifier",
            format!("machine {huge_ident}() {{ let _{huge_ident}: u32 = 1u32; }}"),
        ),
        (
            "negative-const-array",
            "data A<const N: i64> { x: [u8; N]; }\nmachine main() { let _a: A<-5i64>; }".into(),
        ),
        (
            "const-div-by-zero",
            "data A<const N: u64> { x: [u8; N / 0u64]; }\nmachine main() {}".into(),
        ),
        (
            "unicode-identifiers-and-symbols",
            "machine main() { let αβγ: u32 = 1u32; λ → ∀ ∃ }".into(),
        ),
        ("empty-file", String::new()),
        ("whitespace-only", "   \n\t\r\n   ".into()),
    ];

    for (label, source) in &cases {
        compile_source_no_panic(label, source);
    }
}

#[test]
fn deterministic_random_syntax_mutations_never_panic_or_ice() {
    let mut rng = DeterministicRng::new(0x5EED_0011_A4C4_F022);
    let splice_tokens: &[&str] = &[
        "machine",
        "data",
        "trait",
        "satisfies",
        "transition",
        "match",
        "case",
        "let",
        "mutable",
        "const",
        "requires",
        "ensures",
        "terminates",
        "by",
        "crashes",
        "crash",
        "reaches",
        "none",
        "some",
        "use",
        "public",
        "boundary",
        "as",
        "::",
        "->",
        "+%",
        "-%",
        "*%",
        "==",
        "<=",
        ">=",
        "&&",
        "||",
        "@",
        "<",
        ">",
        "{",
        "}",
        "(",
        ")",
        "[",
        "]",
        ";",
        ":",
        ",",
        ".",
        "0u64",
        "999999999999999999999u64",
        "u32",
        "bool8",
        "_",
        "T",
        "N",
        "/*",
        "*/",
        "//",
        "\"str",
        "\0",
    ];

    // 250 deterministic mutations of valid Omega programs.
    for iteration in 0..250usize {
        let base = SEED_PROGRAMS[rng.next_usize(SEED_PROGRAMS.len())];
        let mut mutated = base.to_string();
        let edits = 1 + rng.next_usize(6);
        for _ in 0..edits {
            let op = rng.next_usize(4);
            let len = mutated.len();
            let mut pos = rng.next_usize(len.max(1));
            while pos > 0 && !mutated.is_char_boundary(pos) {
                pos -= 1;
            }
            match op {
                0 => {
                    // Insert random token
                    let token = splice_tokens[rng.next_usize(splice_tokens.len())];
                    mutated.insert_str(pos, token);
                }
                1 => {
                    // Delete a slice
                    if len > 2 {
                        let mut end = (pos + 1 + rng.next_usize(16)).min(len);
                        while end < len && !mutated.is_char_boundary(end) {
                            end += 1;
                        }
                        mutated.drain(pos..end);
                    }
                }
                2 => {
                    // Replace a slice with a random token
                    if len > 2 {
                        let mut end = (pos + 1 + rng.next_usize(10)).min(len);
                        while end < len && !mutated.is_char_boundary(end) {
                            end += 1;
                        }
                        let token = splice_tokens[rng.next_usize(splice_tokens.len())];
                        mutated.replace_range(pos..end, token);
                    }
                }
                _ => {
                    // Duplicate a short slice
                    if len > 4 {
                        let mut end = (pos + 1 + rng.next_usize(12)).min(len);
                        while end < len && !mutated.is_char_boundary(end) {
                            end += 1;
                        }
                        let chunk = mutated[pos..end].to_string();
                        mutated.insert_str(pos, &chunk);
                    }
                }
            }
        }
        compile_source_no_panic(&format!("mutate-{iteration}"), &mutated);
    }

    // 100 pure random token-soup programs.
    for iteration in 0..100usize {
        let token_count = 4 + rng.next_usize(40);
        let mut soup = String::new();
        for _ in 0..token_count {
            soup.push_str(splice_tokens[rng.next_usize(splice_tokens.len())]);
            if rng.next_usize(3) != 0 {
                soup.push(' ');
            }
        }
        compile_source_no_panic(&format!("soup-{iteration}"), &soup);
    }
}
