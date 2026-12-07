//! A guarantee written for one result case (`ensures Outcome::Success -> {
//! ... }`) holds only when the machine returns that case
//! (state_contracts.md: "Outcome-specific guarantees follow the matching
//! nominal result case separately from unconditional guarantees"). The
//! callee proves it on each exit that returns the case, and a caller may use
//! it only in the arm that matched the case.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

fn verdict(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Accepted(_)) => "accepted".to_owned(),
        Ok(RouteVerdict::Rejected { unproved, .. }) => match &unproved[..] {
            [first, ..] => format!("rejected: {}", first.statement),
            [] => "rejected".to_owned(),
        },
        other => panic!("{other:?}"),
    }
}

/// `pick` promises `above(promised, threshold)` when it returns `Success`;
/// `failure_arm` is what `probe` calls `accept` from when `pick` returns
/// `Failure`.
fn program(promised: u32, failure_arm: &str) -> String {
    format!(
        r#"
use {{omega}}/language/core/proof/foundation.omg as proof;
data Outcome [copy] {{ case Success; case Failure; }}
data Gate [copy] {{ threshold: u32; }}
let above(limit: u32, value: u32): |proof|::Strict<0> = value >= limit;
machine accept(gate: Gate) -> bool requires above(5, gate.threshold) {{ gate.threshold == 5 }}
machine pick(gate: Gate) -> Outcome
ensures Outcome::Success -> {{ above({promised}, gate.threshold); }}
{{ match gate.threshold >= 5 {{ true -> Outcome::Success, false -> Outcome::Failure }} }}
machine build_entry(gate: Gate) -> bool {{
    transition pick(gate) {{
        Outcome::Success -> accept(gate),
        _ -> {failure_arm}
    }}
}}
"#
    )
}

#[test]
fn the_matching_arm_uses_the_guarantee_of_its_case() {
    assert_eq!(verdict(&program(5, "(false)")), "accepted");
}

#[test]
fn an_exit_that_returns_the_case_must_prove_its_guarantee() {
    let rejected = verdict(&program(6, "(false)"));
    assert!(
        rejected.starts_with("rejected") && rejected.contains("above(6, gate.threshold)"),
        "{rejected}"
    );
}

#[test]
fn another_arm_does_not_receive_the_guarantee() {
    let rejected = verdict(&program(5, "accept(gate)"));
    assert!(
        rejected.starts_with("rejected") && rejected.contains("call accept"),
        "{rejected}"
    );
}
