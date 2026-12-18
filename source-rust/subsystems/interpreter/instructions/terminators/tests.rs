// Unit tests for terminator crash frontier lower-bound validation.

use super::*;
use crate::engine::calls::frames::tests::empty_program;
use crate::engine::execution::LiveClaim;
use terminal_psi::CrashCause;
use terminal_work::WorkMeter;

#[test]
fn crash_reports_the_recorded_lower_bound_of_live_claims() {
    let mut execution =
        TerminalExecution::start_with_program(empty_program(), &[], Default::default(), None, None)
            .unwrap();
    let first = ClaimId::new(1).unwrap();
    let second = ClaimId::new(2).unwrap();
    let absent = ClaimId::new(3).unwrap();
    for (claim, place) in [(first, 1), (second, 2)] {
        execution.live_claims.insert(
            claim,
            LiveClaim::at(
                PlaceId::new(place).unwrap(),
                vec![],
                StructuralMultiplicity::Linear,
            ),
        );
    }
    let crash = |frontier_lower_bound| Terminator::Crash {
        edge: EdgeId::new(1).unwrap(),
        cause: CrashCause::Trap,
        site_guard: vec![],
        frontier_lower_bound,
    };
    let mut meter = WorkMeter::with_budget(100);
    for invalid in [vec![absent], vec![first, first], vec![second, first]] {
        assert!(matches!(
            execution.settle_crash(&crash(invalid), &mut meter),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(execution.crash.is_none());
    }
    let flow = execution
        .settle_crash(&crash(vec![second]), &mut meter)
        .unwrap();
    let TerminatorFlow::Yield(TerminalExecutionStatus::Crashed(report)) = flow else {
        panic!("expected a crash with a live ticket");
    };
    assert_eq!(report.cause, CrashCause::Trap);
    assert_eq!(report.frontier_lower_bound, vec![second]);
    assert_eq!(execution.crash, Some(report));
}
