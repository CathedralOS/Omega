// We test the core `Allocator` boundary service, split/merge geometry and
// origin compatibility, reach enforcement, and infallible implicit reclamation.
#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

use std::process::{Command, Stdio};

const BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "allocator_contract" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "allocation" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}
"#;

fn command(directory: &std::path::Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .stdin(Stdio::null());
    command
}

fn inspect(name: &str, machine: &str, source: &str) -> (bool, String, String) {
    let directory = project::stage(name, &[("main.omg", source), ("build.omg", BUILD)]);
    let output = command(directory.path())
        .args(["psi", "inspect", "--machine", machine, "build.omg"])
        .output()
        .unwrap();
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn allocator_publishes_qualified_geometry_and_rejects_mismatched_claims() {
    let source = r#"use {allocation}/allocator.omg as alloc;

data RamBacking {}
data DeviceBacking {}

machine roundtrip<'a>(
    claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
) -> |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
requires
    claim.align == 16,
    claim.extent.length == 64
ensures
    result.align == 16,
    result.extent.length == 64
{
    let parts: |alloc|::AllocationParts<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |alloc|::split_allocation::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(claim, 32);
    |alloc|::merge_allocations::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(
        parts.left,
        parts.right
    )
}

machine main() {}
"#;
    let (command_succeeded, stdout, stderr) = inspect("allocator-geometry-ok", "roundtrip", source);
    assert!(command_succeeded, "stderr:\n{stderr}\nstdout:\n{stdout}");

    // Negative: unaligned split offset (10 is not a multiple of align 16).
    let unaligned = source.replace("(claim, 32)", "(claim, 10)");
    let (command_succeeded, _, stderr) =
        inspect("allocator-geometry-unaligned", "roundtrip", &unaligned);
    assert!(!command_succeeded, "unaligned split must be rejected");
    assert!(
        stderr.contains("cannot prove requires contract for call split_allocation"),
        "{stderr}"
    );

    // Negative: incompatible backing cannot be merged.
    let bad_backing = r#"use {allocation}/allocator.omg as alloc;
data RamBacking {}
data DeviceBacking {}
machine bad_merge<'a>(
    left: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>,
    right: |alloc|::Allocation<'a, DeviceBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
) -> |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
{
    |alloc|::merge_allocations::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(left, right)
}
machine main() {}
"#;
    let (command_succeeded, _, stderr) = inspect("allocator-bad-backing", "bad_merge", bad_backing);
    assert!(
        !command_succeeded,
        "incompatible backing must be rejected: {stderr}"
    );

    // Negative: incompatible rights cannot be merged.
    let bad_rights = bad_backing.replace(
        "DeviceBacking, |alloc|::ReadWrite",
        "RamBacking, |alloc|::ReadOnly",
    );
    let (command_succeeded, _, stderr) = inspect("allocator-bad-rights", "bad_merge", &bad_rights);
    assert!(
        !command_succeeded,
        "incompatible rights must be rejected: {stderr}"
    );

    // Negative: incompatible reclamation cannot be merged.
    let bad_reclaim = bad_backing.replace(
        "DeviceBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease",
        "RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim",
    );
    let (command_succeeded, _, stderr) =
        inspect("allocator-bad-reclaim", "bad_merge", &bad_reclaim);
    assert!(
        !command_succeeded,
        "incompatible reclamation must be rejected: {stderr}"
    );
}

#[test]
fn distinct_origins_alone_do_not_invalidate_compatible_claims() {
    let source = r#"use {allocation}/allocator.omg as alloc;

data RamBacking {}

machine combine_distinct<'a>(
    first: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>,
    second: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
) -> |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
requires
    first.align == second.align,
    embed(first.extent.length) + embed(second.extent.length) <= 18446744073709551615,
    first.extent.length == 0 || second.extent.length == 0 ||
        embed(second.extent.base) == embed(first.extent.base) + embed(first.extent.length)
ensures
    result.align == first.align,
    embed(result.extent.length) == embed(first.extent.length) + embed(second.extent.length)
{
    |alloc|::merge_allocations::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(first, second)
}

machine main() {}
"#;
    let (command_succeeded, stdout, stderr) =
        inspect("allocator-distinct-ok", "combine_distinct", source);
    assert!(
        command_succeeded,
        "distinct compatible origins must combine cleanly:\n{stderr}\n{stdout}"
    );

    // Negative: dropping adjacency requirement rejects combining distinct origins.
    let non_adjacent = source.replace(
        "first.extent.length == 0 || second.extent.length == 0 ||\n        embed(second.extent.base) == embed(first.extent.base) + embed(first.extent.length)",
        "true",
    );
    let (command_succeeded, _, stderr) =
        inspect("allocator-distinct-gap", "combine_distinct", &non_adjacent);
    assert!(
        !command_succeeded,
        "non-adjacent distinct origins must be rejected"
    );
    assert!(
        stderr.contains("cannot prove requires contract for call merge_allocations"),
        "{stderr}"
    );
}

#[test]
fn implicit_reclamation_must_finish_infallibly_without_blocking_or_suspending() {
    let base = r#"use {allocation}/allocator.omg as alloc;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data PoolCounter { released: u64; }

data ScopedSlot<'p> [linear] access |layout|::DroppedBy<|reflect|::callable(reclaim_slot)> {
    pool: @'p mutable PoolCounter;
    size: u64;
}

machine reclaim_slot<'p>(slot: ScopedSlot<'p>) EFFECTS {
    let { pool, size } = move slot;
    BODY
}

machine hold_slot<'p>(pool: @'p mutable PoolCounter) {
    let slot: ScopedSlot<'p> = ScopedSlot { pool: pool, size: 64u64 };
}

machine main() crashes? Trap {
    mutable pool: PoolCounter = PoolCounter { released: 0u64 };
    hold_slot(@mutable pool);
    transition pool.released == 64u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;

    // Positive: infallible, terminating, non-blocking, non-suspending implicit reclamation
    // executes and agrees between Psi and native.
    let valid = base
        .replace("EFFECTS", "reaches none")
        .replace("BODY", "pool.released = size;");
    let directory = project::stage(
        "allocator-implicit-ok",
        &[("main.omg", &valid), ("build.omg", BUILD)],
    );
    let interpreted = command(directory.path())
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&interpreted.stderr);
    assert!(interpreted.status.success(), "Psi failed:\n{report}");
    let native =
        project::build_and_run_command(command(directory.path()).args(["build", "build.omg"]));
    assert!(native.compiler.status.success(), "{:?}", native.compiler);
    let guest = native.execution.unwrap();
    assert!(guest.status.success(), "{guest:?}");

    // Negative 1: crashing implicit reclamation is rejected.
    let crashing = base
        .replace("EFFECTS", "reaches none crashes Trap")
        .replace("BODY", "pool.released = size; crash Trap;");
    let (command_succeeded, _, stderr) = inspect("allocator-implicit-crash", "main", &crashing);
    assert!(
        !command_succeeded,
        "crashing implicit reclamation must be rejected: {stderr}"
    );

    // Negative 2: blocking implicit reclamation is rejected.
    let blocking = base
        .replace("EFFECTS", "reaches none blocks")
        .replace("BODY", "pool.released = size;");
    let (command_succeeded, _, stderr) = inspect("allocator-implicit-block", "main", &blocking);
    assert!(
        !command_succeeded,
        "blocking implicit reclamation must be rejected: {stderr}"
    );

    // Negative 3: suspending implicit reclamation is rejected.
    let suspending = base
        .replace("EFFECTS", "reaches none suspends")
        .replace("BODY", "pool.released = size;");
    let (command_succeeded, _, stderr) = inspect("allocator-implicit-suspend", "main", &suspending);
    assert!(
        !command_succeeded,
        "suspending implicit reclamation must be rejected: {stderr}"
    );

    // Negative 4: non-terminating (unranked cycle) implicit reclamation is rejected.
    let non_terminating = base.replace("EFFECTS", "reaches none").replace(
        "BODY",
        "pool.released = size; spin(); machine spin() { transition { _ -> spin() } }",
    );
    let (command_succeeded, _, stderr) =
        inspect("allocator-implicit-diverge", "main", &non_terminating);
    assert!(
        !command_succeeded,
        "non-terminating implicit reclamation must be rejected: {stderr}"
    );
}

#[test]
fn allocator_boundary_service_publishes_reach_size_alignment_and_distinct_origins() {
    let source = r#"use {allocation}/allocator.omg as alloc;

data RamBacking {}

machine acquire_and_release<'a>()
reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
crashes? Trap
{
    let claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::allocate(64, 16);
    check_and_free(claim);

    machine check_and_free(
        claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    requires claim.extent.length == 64, claim.align == 16
    {
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(claim);
    }
}

machine try_acquire_and_release<'a>()
reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
{
    match |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::try_allocate(64, 16) {
        |alloc|::AllocationOutcome::Allocated { claim } -> release_one(claim),
        |alloc|::AllocationOutcome::Rejected { reason } -> done()
    };
    machine release_one(
        claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    {
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(claim);
    }
    machine done() {}
}

machine main() {}
"#;
    let (command_succeeded, stdout, stderr) =
        inspect("allocator-service-ok", "acquire_and_release", source);
    assert!(command_succeeded, "stderr:\n{stderr}\nstdout:\n{stdout}");

    let (command_succeeded, stdout, stderr) = inspect(
        "allocator-try-service-ok",
        "try_acquire_and_release",
        source,
    );
    assert!(
        command_succeeded,
        "try_allocate failed:\nstderr:\n{stderr}\nstdout:\n{stdout}"
    );

    // Negative 1: align == 0 is rejected by Allocator::allocate's requires contract.
    let zero_align = source.replace("allocate(64, 16)", "allocate(64, 0)");
    let (command_succeeded, _, stderr) = inspect(
        "allocator-service-zero-align",
        "acquire_and_release",
        &zero_align,
    );
    assert!(!command_succeeded, "align == 0 must be rejected");
    assert!(
        stderr.contains("cannot prove requires clause 1"),
        "{stderr}"
    );
    // The boundary requirement's clause is stated over the call's actuals
    // and as authored, as an ordinary callee's is.
    assert!(
        stderr.contains(": 0 > 0 (needs fact `align > 0` here"),
        "{stderr}"
    );

    // Negative 2: missing Allocator reach is rejected.
    let missing_reach = source.replace(
        "reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>",
        "reaches none",
    );
    let (command_succeeded, _, stderr) = inspect(
        "allocator-service-no-reach",
        "acquire_and_release",
        &missing_reach,
    );
    assert!(
        !command_succeeded,
        "missing Allocator reach must be rejected: {stderr}"
    );

    // Negative 3: forgetting to deallocate an ExplicitRelease claim is rejected as a held linear value.
    let leaked = source.replace(
        "|alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(claim);",
        "",
    );
    let (command_succeeded, _, stderr) =
        inspect("allocator-service-leak", "acquire_and_release", &leaked);
    assert!(
        !command_succeeded,
        "leaking ExplicitRelease claim must be rejected"
    );
    assert!(stderr.contains("a linear value is still held"), "{stderr}");

    // Negative 4: holding reach only for DeviceBacking does not authorize RamBacking allocation.
    let wrong_backing_reach = source.replace(
        "reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>",
        "reaches |alloc|::Allocator<DeviceBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>",
    ).replace(
        "data RamBacking {}",
        "data RamBacking {}\ndata DeviceBacking {}",
    );
    let (command_succeeded, _, stderr) = inspect(
        "allocator-service-wrong-reach",
        "acquire_and_release",
        &wrong_backing_reach,
    );
    assert!(
        !command_succeeded,
        "wrong backing reach must be rejected: {stderr}"
    );
}
