// We test loop-allocation detection, deduplication, carried arena lifetimes,
// collection growth, and conservative rank/lifetime reporting on decoded Psi artifacts.
use super::analyze;

#[test]
fn cyclic_claims_are_distinct_from_their_bounds_and_callers() {
    let input = "allocation/loop/main.omg";
    let report = analyze(input, &["--allocations", "--details"]);
    assert!(report.contains("2 duplicates removed"), "{report}");
    assert_eq!(report.matches("allocation.in_loop").count(), 2, "{report}");
    assert!(report.contains("Kind  Activation"), "{report}");
    assert!(report.contains("Requested  64 bytes"), "{report}");
    assert!(report.contains("Bound  128 bytes"), "{report}");
    assert!(report.contains("Requested  96 bytes"), "{report}");
    assert!(report.contains("Bound  256 bytes"), "{report}");
    assert!(report.contains("Lifetime  Iteration"), "{report}");
    assert!(report.contains("Lifetime  Call"), "{report}");
    assert!(
        report.contains("Site visits  at most 11 per machine invocation"),
        "{report}"
    );
    let filtered = analyze(
        input,
        &["--allocations", "--details", "--min-allocation", "96"],
    );
    assert_eq!(
        filtered.matches("allocation.in_loop").count(),
        1,
        "{filtered}"
    );
    assert!(filtered.contains("Requested  96 bytes"), "{filtered}");
}

#[test]
fn an_outside_claim_and_a_call_named_allocate_do_not_trigger() {
    let report = analyze("allocation/reuse/main.omg", &["--allocations", "--details"]);
    assert!(!report.contains("allocation.in_loop"), "{report}");
}

#[test]
fn an_arena_request_can_pass_its_result_out_of_the_cycle() {
    let report = analyze("allocation/bump/build.omg", &["--allocations", "--details"]);
    assert_eq!(report.matches("allocation.in_loop").count(), 1, "{report}");
    assert!(report.contains("Observation  Heuristic"), "{report}");
    assert!(
        report.contains("Via  bump/bump.omg::try_allocate"),
        "{report}"
    );
    assert!(report.contains("Requested  64 bytes"), "{report}");
    assert!(report.contains("Lifetime  Carried"), "{report}");
    assert!(report.contains("Site visits  unknown"), "{report}");
}

#[test]
fn container_growth_counts_bytes_instead_of_slots() {
    let report = analyze(
        "allocation/growth/build.omg",
        &["--allocations", "--details"],
    );
    assert_eq!(report.matches("allocation.in_loop").count(), 1, "{report}");
    assert!(report.contains("Kind  CollectionGrowth"), "{report}");
    assert!(report.contains("Requested  64 bytes"), "{report}");
    assert!(report.contains("Lifetime  Unknown"), "{report}");
}

#[test]
fn decoded_claims_do_not_import_unverified_rank_or_lifetime_guarantees() {
    let scratch = super::TemporaryDirectory::create("analysis-claim", false).unwrap();
    let path = scratch.path().join("claim.psi");
    let psi = path.to_str().unwrap();
    super::success(&["--emit-psi", psi, "allocation/loop/main.omg"]);
    let report = super::success(&[
        "source",
        "analyze",
        "--artifact",
        psi,
        "--allocations",
        "--details",
    ]);
    for evidence in [
        "allocation.in_loop",
        "Lifetime  Unknown",
        "Site visits  unknown",
    ] {
        assert_eq!(report.matches(evidence).count(), 2, "{report}");
    }
}

#[test]
fn sharing_a_claim_moves_the_request_outside_the_cycle() {
    let flags = &["--allocations", "--details"];
    let repeated = analyze("allocation/per_request/main.omg", flags);
    assert_eq!(
        repeated.matches("allocation.in_loop").count(),
        1,
        "{repeated}"
    );
    assert!(repeated.contains("Requested  4096 bytes"), "{repeated}");
    let shared = analyze("allocation/shared/main.omg", flags);
    assert!(!shared.contains("allocation.in_loop"), "{shared}");
}
