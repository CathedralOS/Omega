// We verify that audited object publication retains intermediate resolved-layout
// rows between selected x86 branch rewrites and rejects tampered receipts or bytes.
use super::*;
use encoding_admission::layout::relaxation::validate_resolved_layout_optimization;
use machine_code::layout::X86BranchRelaxationRun;
use optimization_core::Optimization::{
    X86ElideFallthroughJumps, X86RelaxConditionalBranchesToRel8, X86ThreadDirectBranches,
};

#[test]
fn layout_replay_checks_the_original_rows_between_selected_rules() {
    let profile = target::TargetProfile::LinuxX64;
    let artifact = constant_artifact(false);
    let (_, _, _, admitted) = admit_fixture(&artifact, false, profile);
    let selections = optimization_core::PostTerminalOptimizationSelections::new(
        optimization_core::OptimizationSelections::new([
            X86ThreadDirectBranches,
            X86RelaxConditionalBranchesToRel8,
            X86ElideFallthroughJumps,
        ])
        .unwrap(),
    )
    .unwrap();
    let (body, _) =
        emit_body_inspecting_physical(admitted, profile, true, &selections, |_| {}, |_| {});
    let layout = body
        .projection
        .object()
        .fragment_replay()
        .unwrap()
        .fragment_source()
        .frame_application_for_audit()
        .relaxed_layout();
    let baseline = &body.originals.as_ref().unwrap().baseline_layout.layout;
    let validate = |candidate| {
        validate_resolved_layout_optimization(
            layout.program.context.physical(),
            baseline,
            &layout.selections,
            candidate,
        )
    };
    validate(layout).unwrap();
    let mut missing = layout.clone();
    missing.threaded_for_replay = None;
    assert!(validate(&missing).is_err());

    let mut missing_relaxation = layout.clone();
    let Some(X86BranchRelaxationRun::Retained(record)) = &layout.relaxation else {
        panic!("audit requested the relaxed rows before fallthrough elision");
    };
    missing_relaxation.relaxation = Some(X86BranchRelaxationRun::ConsumedByElision(record.usage()));
    missing_relaxation.validate_receipts().unwrap();
    assert!(validate(&missing_relaxation).is_err());

    let mut wrong_usage = layout.clone();
    wrong_usage.threading.as_mut().unwrap().commits += 1;
    assert!(validate(&wrong_usage).is_err());

    // Even matching changes to the intermediate and final copies cannot change
    // the constant that the original instruction loads.
    let mut changed = layout.clone();
    let intermediate = changed.threaded_for_replay.as_mut().unwrap();
    let byte = Arc::make_mut(intermediate).functions[0].blocks[0]
        .instructions
        .iter_mut()
        .find_map(|row| row.bytes.first_mut())
        .expect("the first block loads the constant");
    *byte ^= 1;
    changed.program.layout = Arc::clone(intermediate);
    assert!(validate(&changed).is_err());
}
