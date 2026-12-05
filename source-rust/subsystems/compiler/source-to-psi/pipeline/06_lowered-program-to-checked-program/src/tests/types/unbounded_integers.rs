//! Unbounded computational integer carriers `i` and `u`
//! (`wiki/spec/language/numeric_values.md#unbounded-computational-integers`,
//! `wiki/drafts/designs/computational_and_mathematical_integers.md`).
//!
//! Covers suffixes, concrete carriers across fields/parameters/results/constants/joins,
//! same-carrier arithmetic without upper overflow, unsigned subtraction and negation
//! obligations, exact cross-width/signedness comparisons, explicit `as` conversions,
//! fractional-intermediate acknowledgment, values beyond 128 bits, and explicit
//! refusal of unsupported word-width and policy operations.

use crate::RouteVerdict;
use crate::tests::build_purpose::judge_build;

fn try_typed_complete(text: &str) -> Result<crate::source_state::TypedTrees, String> {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x56; 32])
        .expect("nonempty fixture package identity");
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add_checked_instance(
            "unbounded_integers/source.omg".into(),
            text,
            "unbounded_integers".into(),
            Some(package),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .map_err(|err| format!("{err:?}"))?;
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens)
        .map_err(|err| format!("{err:?}"))?;
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .map_err(|errs| {
            errs.into_iter()
                .map(|d| d.message)
                .collect::<Vec<_>>()
                .join("; ")
        })?;
    crate::typing::lower_symbol_resolved_trees(&resolved).map_err(|errs| format!("{errs:?}"))
}

fn accepted_and_runs_i32(text: &str, expected: i32) {
    let verdict =
        judge_build(text).unwrap_or_else(|error| panic!("unexpected error: {error:?}\n{text}"));
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("expected Accepted, got {verdict:?}\n{text}");
    };
    let publication = accepted.publish_invocation().expect("publish Psi");
    let program = terminal_interpreter::TerminalProgram::borrow(publication.artifact.view())
        .expect("borrow Psi");
    let mut instance = program
        .instantiate(Default::default())
        .expect("instantiate Psi");
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(50_000))
        .expect("run Psi");
    assert_eq!(
        status,
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Scalar(
                terminal_interpreter::TerminalScalarValue::Integer {
                    scalar_type: semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Signed,
                        32,
                    )
                    .unwrap(),
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(expected)),
                }
            )
        ),
        "Psi result mismatch for:\n{text}"
    );
}

fn rejected_source(text: &str, what: &str) {
    let Ok(typed) = try_typed_complete(text) else {
        return;
    };
    let elaborated = crate::tests::boundary_calls::lower_boundary(
        typed,
        terminal_codec::TerminalPublication::Invocation,
    );
    match crate::judge(elaborated) {
        Ok(RouteVerdict::Accepted(_) | RouteVerdict::Laws(_)) => {
            panic!("expected rejection ({what}), got Accepted:\n{text}")
        }
        Ok(
            RouteVerdict::Rejected { .. }
            | RouteVerdict::Incomplete(_)
            | RouteVerdict::UnprovedLaws(_)
            | RouteVerdict::FallBack(_),
        )
        | Err(_) => {}
    }
}

#[test]
fn unbounded_arithmetic_conversions_and_constants_agree_through_checking_and_psi() {
    accepted_and_runs_i32(
        "
        const BIG: i = 340282366920938463463374607431768211456i;
        const BIG_NEXT: i = BIG + 1;
        const BIG_STEP: i = BIG_NEXT - BIG;
        const SMALL: u = 2u;

        data Pair {
            signed: i;
            unsigned: u;
        }

        machine combine(a: i, b: u) -> i
        requires a >= 0i, a <= 10i, b <= 10u
        ensures result >= 0i, result <= 20i
        {
            let widened: i = b as i;
            let pair: Pair = Pair { signed: a, unsigned: b };
            let chosen: i = match pair.unsigned > 1u {
                true -> (pair.signed + widened),
                false -> (pair.signed),
            };
            chosen
        }

        machine build_entry() -> i32 {
            let q: i = (7i32 as i) / 2i;
            let neg_q: i = -7i / 2i;
            let neg_r: i = -7i % 2i;
            let ack: i = ((5 / 2) * 2) as i;
            let trunc: i = (5i / 2i) * 2i;
            let diff: i = (0u as i) - (1u as i);
            let big_ok: i = match BIG_NEXT > BIG {
                true -> BIG_STEP,
                false -> 0i,
            };
            let joined: i = combine(q, SMALL);
            let total: i = q + neg_q + neg_r + ack + trunc + diff + big_ok + joined;
            total as i32
        }
        ",
        // q=3, neg_q=-3, neg_r=-1, ack=5, trunc=4, diff=-1, big_step=1, joined=3+2=5 => sum = 13
        13,
    );
}

#[test]
fn unbounded_cross_width_and_signedness_comparisons_are_exact() {
    accepted_and_runs_i32(
        "
        const HUGE: u = 340282366920938463463374607431768211456u;

        machine build_entry() -> i32 {
            let a: bool = -1i < 0u;
            let b: bool = -1i32 < 0u;
            let c: bool = 7i == 7u;
            let d: bool = 7i == 7u32;
            let e: bool = HUGE > 18446744073709551615u64;
            let f: bool = -5i < 5u8;
            match a && b && c && d && e && f {
                true -> 1i32,
                false -> 0i32,
            }
        }
        ",
        1,
    );
}

#[test]
fn typed_suffixes_are_never_reinterpreted_by_expected_types() {
    for (source, what) in [
        ("machine entry() -> i32 { 7i }", "7i at i32 result"),
        (
            "machine entry() -> i32 { let x: i32 = 7i; x }",
            "7i at i32 local",
        ),
        (
            "machine entry() -> i32 { let x: u = 7i; x as i32 }",
            "7i at u local",
        ),
        (
            "machine entry() -> i32 { let x: i = 7u; x as i32 }",
            "7u at i local",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i32; x as i32 }",
            "7i32 at i local",
        ),
        (
            "const X: i32 = 7i; machine entry() -> i32 { X }",
            "7i at i32 const",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i + 2u; x as i32 }",
            "7i + 2u mixed carriers",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i32 + 2i; x as i32 }",
            "7i32 + 2i mixed carriers",
        ),
    ] {
        rejected_source(source, what);
    }
}

#[test]
fn unsigned_unbounded_subtraction_negation_and_negative_conversions_require_proof() {
    // Positive twins: proved bounds discharge obligations.
    accepted_and_runs_i32(
        "
        machine safe_sub(a: u, b: u) -> u
        requires b <= a
        ensures result <= a
        {
            a - b
        }

        machine safe_neg_zero(x: u) -> u
        requires x == 0u
        ensures result == 0u
        {
            -x
        }

        machine safe_to_u(x: i) -> u
        requires x >= 0i, x <= 10i
        ensures result <= 10u
        {
            x as u
        }

        machine safe_narrow(x: i) -> i32
        requires x >= -10i, x <= 10i
        ensures result >= -10i32, result <= 10i32
        {
            x as i32
        }

        machine build_entry() -> i32 {
            let d: u = safe_sub(9u, 4u);
            let z: u = safe_neg_zero(0u);
            let p: u = safe_to_u(3i);
            let n: i32 = safe_narrow(2i);
            ((d + z + p) as i32) + n
        }
        ",
        10,
    );

    // Negative twins: missing obligations or negative values must reject.
    for (source, what) in [
        (
            "machine entry() -> i32 { let x: u = 0u - 1u; x as i32 }",
            "0u - 1u",
        ),
        (
            "machine entry() -> i32 { let x: u = -1u; x as i32 }",
            "-1u literal",
        ),
        (
            "machine bad_sub(a: u, b: u) -> u { a - b } machine entry() -> i32 { bad_sub(1u, 2u) as i32 }",
            "unguarded u subtraction",
        ),
        (
            "machine bad_neg(x: u) -> u { -x } machine entry() -> i32 { bad_neg(1u) as i32 }",
            "unguarded u negation",
        ),
        (
            "machine entry() -> i32 { let x: u = -1i as u; x as i32 }",
            "negative i cast to u",
        ),
        (
            "machine bad_to_u(x: i) -> u { x as u } machine entry() -> i32 { bad_to_u(-1i) as i32 }",
            "unguarded i as u",
        ),
        (
            "machine bad_narrow(x: i) -> i32 { x as i32 } machine entry() -> i32 { bad_narrow(0i) }",
            "unguarded i as i32",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i / 0i; x as i32 }",
            "division by zero on i",
        ),
        (
            "machine entry() -> i32 { let x: u = 7u % 0u; x as i32 }",
            "remainder by zero on u",
        ),
    ] {
        rejected_source(source, what);
    }
}

#[test]
fn fractional_intermediate_acknowledgment_applies_to_i_and_u() {
    for (source, what) in [
        (
            "machine entry() -> i32 { let x: i = (5 / 2) * 2; x as i32 }",
            "implicit fractional intermediate at i",
        ),
        (
            "machine entry() -> i32 { let x: u = (5 / 2) * 2; x as i32 }",
            "implicit fractional intermediate at u",
        ),
        (
            "machine entry() -> i32 { let x: i = (5 / 2) as i; x as i32 }",
            "nonintegral final value cast to i",
        ),
        (
            "machine entry() -> i32 { let x: u = (5 / 2) as u; x as i32 }",
            "nonintegral final value cast to u",
        ),
        (
            "const X: i = (5 / 2) * 2; machine entry() -> i32 { X as i32 }",
            "implicit fractional intermediate at i const",
        ),
    ] {
        rejected_source(source, what);
    }
}

#[test]
fn word_width_and_policy_operations_reject_on_unbounded_integers() {
    for (source, what) in [
        (
            "machine entry() -> i32 { let x: i = 7i +% 1i; x as i32 }",
            "wrapping add on i",
        ),
        (
            "machine entry() -> i32 { let x: u = 7u +| 1u; x as i32 }",
            "saturating add on u",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i +! 1i; x as i32 }",
            "trapping add on i",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i & 1i; x as i32 }",
            "bitwise and on i",
        ),
        (
            "machine entry() -> i32 { let x: u = 7u | 1u; x as i32 }",
            "bitwise or on u",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i ^ 1i; x as i32 }",
            "bitwise xor on i",
        ),
        (
            "machine entry() -> i32 { let x: i = ~7i; x as i32 }",
            "bitwise not on i",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i << 1u32; x as i32 }",
            "shift left on i",
        ),
        (
            "machine entry() -> i32 { let x: u = 7u >> 1u32; x as i32 }",
            "shift right on u",
        ),
        (
            "machine bad(x: i in Wrapping) -> i32 { x as i32 } machine entry() -> i32 { bad(7i) }",
            "Wrapping policy on i",
        ),
        (
            "machine bad(x: u in Saturating) -> i32 { x as i32 } machine entry() -> i32 { bad(7u) }",
            "Saturating policy on u",
        ),
        (
            "machine bad(x: i in Trapping) -> i32 { x as i32 } machine entry() -> i32 { bad(7i) }",
            "Trapping policy on i",
        ),
        (
            "machine entry() -> i32 { let x: i = 7i as +Wrapping; x as i32 }",
            "policy cast +Wrapping on i",
        ),
        (
            "machine entry() -> i32 { let x: u = 7u as +Saturating; x as i32 }",
            "policy cast +Saturating on u",
        ),
    ] {
        rejected_source(source, what);
    }

    // Closed native/storage realization must refuse unbounded `i` and `u`
    // rather than picking a hidden finite width.
    for sign in [
        semantic_vocabulary::IntegerSign::Signed,
        semantic_vocabulary::IntegerSign::Unsigned,
    ] {
        assert_eq!(
            semantic_vocabulary::ClosedIntegerType::try_from(
                semantic_vocabulary::IntegerType::unbounded(sign)
            ),
            Err(semantic_vocabulary::IntegerWidthClosureError::Unbounded(
                sign
            ))
        );
    }
}

#[test]
fn generic_specialization_preserves_unbounded_carriers() {
    accepted_and_runs_i32(
        "
        machine identity<T>(value: T) -> T { value }

        machine build_entry() -> i32 {
            let a: i = identity::<i>(7i);
            let b: u = identity::<u>(2u);
            match a >= 0i && a <= 100i && b <= 100u {
                true -> (a + (b as i)) as i32,
                false -> 0i32
            }
        }
        ",
        9,
    );
}
