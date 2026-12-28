// We verify that x86-64 branch-layout passes preserve taken and fallthrough
// destinations after register allocation and frame placement under
// `FixedFrameCorrespondence`.

#[path = "../../support/project.rs"]
mod project;

#[test]
fn conditional_and_unconditional_branches_keep_their_destinations() {
    let source = "machine pick(value: u64) -> u64 {
    transition value == 7u64 { true -> first(), _ -> second(value) }
    machine first() -> u64 { 19u64 }
    machine second(value: u64) -> u64 { value +% 3u64 }
}
public machine main() crashes? Trap {
    let x: u64 = pick(7u64);
    let y: u64 = pick(x);
    transition x == 19u64 && y == 22u64 { true -> done(), _ -> failed() }
    machine done() {}
    machine failed() crashes Trap { crash Trap; }
}
";
    let build = "use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"branch_layout\" };
    Optimizations::enable(@mutable builder.optimizations, Optimization::X86ThreadDirectBranches);
    Optimizations::enable(@mutable builder.optimizations, Optimization::X86RelaxConditionalBranchesToRel8);
    Optimizations::enable(@mutable builder.optimizations, Optimization::X86ElideFallthroughJumps);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
";
    let scratch = project::stage(
        "x86-branch-layout",
        &[("build.omg", build), ("main.omg", source)],
    );
    let output = project::omega(
        scratch.path(),
        &[
            "build",
            "--validator",
            "FixedFrameCorrespondence",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    let (command_succeeded, report) = project::status(&output);
    assert!(command_succeeded, "{report}");
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let run = std::process::Command::new(scratch.path().join("out/branch_layout"))
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(0), "{run:?}");
    }
}
