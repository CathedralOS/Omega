// We verify that selecting `ActiveResidentImmediateU64MultiUseRematerialization`
// still builds and runs when no rewrite candidate exists (`wiki/spec/build/optimizations.md`).

#[path = "../../support/project.rs"]
mod project;

// A call keeps its value in a fixed view outside the rule's victim choice.
const CALL: &str = "machine add(a: u64, b: u64) -> u64 { a +% b }
public machine main() crashes? Trap {
    let x: u64 = add(3u64, 4u64);
    transition x == 7u64 { true -> done(), false -> failed() }
    machine done() {}
    machine failed() crashes? Trap { crash Trap; }
}
";

// The immediate under pressure has only one future use, below the multi-use threshold.
const ONE_FUTURE_USE: &str = "public machine main() crashes? Trap {
    let k: u64 = 81985529216486895u64;
    let a: u64 = k +% 3u64;
    let b: u64 = a *% k;
    let c: u64 = b +% a;
    let d: u64 = c ^ k;
    transition d == (((81985529216486895u64 +% 3u64) *% 81985529216486895u64) +% (81985529216486895u64 +% 3u64)) ^ 81985529216486895u64 { true -> done(), false -> failed() }
    machine done() {}
    machine failed() crashes? Trap { crash Trap; }
}
";

const BUILD: &str = "use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"remat\" };
    Optimizations::enable(@mutable builder.optimizations, Optimization::ActiveResidentImmediateU64MultiUseRematerialization);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
}
";

// Selecting this pass used to fail candidate-less inputs with `NoAction`,
// `NoCommonCandidate`, or `FutureUseMismatch`; per spec it must instead record
// the pass as run with no action.
#[test]
fn rematerialization_with_nothing_to_rewrite_builds_and_runs() {
    for (name, main_source) in [("call", CALL), ("one-future-use", ONE_FUTURE_USE)] {
        for target in ["linux_x86_64", "linux_arm64"] {
            let scratch = project::stage(
                &format!("remat-{name}"),
                &[("build.omg", BUILD), ("main.omg", main_source)],
            );
            let output = project::omega(
                scratch.path(),
                &[
                    "build",
                    "--target",
                    target,
                    "--build-dir",
                    "out",
                    "build.omg",
                ],
            );
            let (command_succeeded, report) = project::status(&output);
            assert!(command_succeeded, "{name} on {target}: {report}");
            if cfg!(all(target_os = "linux", target_arch = "x86_64")) && target == "linux_x86_64" {
                let run = std::process::Command::new(scratch.path().join("out/remat"))
                    .output()
                    .unwrap();
                assert_eq!(run.status.code(), Some(0), "{name}: {run:?}");
            }
        }
    }
}
