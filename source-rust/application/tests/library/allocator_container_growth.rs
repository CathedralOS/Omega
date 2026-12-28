// We verify allocated and bump-backed container growth, allocator authority and
// reclamation matching, and linear accounting for retired or rejected storage.
#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

use std::process::{Command, Stdio};

const BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "allocator_container_growth" };
    let allocation: DependencyRegistration = Build::dependency(builder,
        |dependency|::from_source(Source::Bundled { name: "allocation" }));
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
fn within_capacity_uses_held_backing_and_growth_requires_matching_allocator_authority() {
    let source = r#"use {allocation}/container.omg as container;
use {allocation}/allocator.omg as alloc;

data RamBacking {}
data DeviceBacking {}

machine within_capacity_no_reach<'a>(
    claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
) -> |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
reaches none
requires
    claim.extent.length == 8,
    claim.align == 4
ensures
    result.extent.length == 8,
    result.align == 4
{
    let opened: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |container|::open_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(claim, 2);
    let one: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |container|::push_slot_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(opened);
    let two: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |container|::push_slot_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(one);
    let back_to_one: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |container|::pop_slot_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(two);
    |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(back_to_one)
}

machine grow_and_release<'a>()
reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
crashes? Trap
{
    let initial: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::allocate(8, 4);
    let opened: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |container|::open_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(initial, 2);
    let one: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |container|::push_slot_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(opened);
    let full: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |container|::push_slot_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(one);
    let attempt: |alloc|::AllocationOutcome<|alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>> =
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::try_allocate(16, full.storage.align);
    match |container|::apply_growth_outcome::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(full, attempt, 4) {
        |container|::AllocatedReplacement::Grown { container as grown, replaced } ->
            finish_grown(grown, replaced),
        |container|::AllocatedReplacement::RejectedClaim { container as kept, rejected_claim, reason } ->
            finish_rejected_claim(kept, rejected_claim),
        |container|::AllocatedReplacement::Unchanged { container as kept, reason } ->
            finish_unchanged(kept)
    };

    machine finish_grown(
        grown: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>,
        replaced: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    {
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(replaced);
        let final_claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
            |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(grown);
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(final_claim);
    }

    machine finish_rejected_claim(
        kept: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>,
        rejected_claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    {
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(rejected_claim);
        let final_claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
            |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(kept);
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(final_claim);
    }

    machine finish_unchanged(
        kept: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    {
        let final_claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
            |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(kept);
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(final_claim);
    }
}

machine main() {}
"#;

    // Positives: within-capacity under `reaches none`, growth + failure accounting under matching reach.
    for machine in ["within_capacity_no_reach", "grow_and_release"] {
        let (command_succeeded, stdout, stderr) = inspect("alloc-container-ok", machine, source);
        assert!(
            command_succeeded,
            "{machine} failed:\nstderr:\n{stderr}\nstdout:\n{stdout}"
        );
    }

    // Negative 1: lost allocator authority (`reaches none` cannot acquire replacement backing).
    let lost_authority = r#"use {allocation}/container.omg as container;
use {allocation}/allocator.omg as alloc;
data RamBacking {}
machine grow_without_authority<'a>(
    c: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
) -> |container|::AllocatedReplacement<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
reaches none
requires c.length <= 4
{
    let attempt: |alloc|::AllocationOutcome<|alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>> =
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::try_allocate(16, c.storage.align);
    |container|::apply_growth_outcome::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(c, attempt, 4)
}
machine main() {}
"#;
    let (command_succeeded, _, stderr) = inspect(
        "alloc-container-no-reach",
        "grow_without_authority",
        lost_authority,
    );
    assert!(
        !command_succeeded,
        "growth without allocator reach must be rejected: {stderr}"
    );

    // Negative 2: wrong backing authority (`DeviceBacking` reach cannot grow a `RamBacking` container).
    let wrong_backing = lost_authority
        .replace(
            "data RamBacking {}",
            "data RamBacking {}\ndata DeviceBacking {}",
        )
        .replace(
            "reaches none",
            "reaches |alloc|::Allocator<DeviceBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>",
        );
    let (command_succeeded, _, stderr) = inspect(
        "alloc-container-wrong-backing",
        "grow_without_authority",
        &wrong_backing,
    );
    assert!(
        !command_succeeded,
        "wrong backing authority must be rejected: {stderr}"
    );

    // Negative 3: wrong rights authority (`ReadOnly` reach cannot grow a `ReadWrite` container).
    let wrong_rights = lost_authority.replace(
        "reaches none",
        "reaches |alloc|::Allocator<RamBacking, |alloc|::ReadOnly, |alloc|::ExplicitRelease>",
    );
    let (command_succeeded, _, stderr) = inspect(
        "alloc-container-wrong-rights",
        "grow_without_authority",
        &wrong_rights,
    );
    assert!(
        !command_succeeded,
        "wrong rights authority must be rejected: {stderr}"
    );

    // Negative 4: pushing past held capacity without growing is rejected.
    let overflow_push = source.replace(
        "    let back_to_one: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =\n        |container|::pop_slot_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(two);",
        "    let three: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =\n        |container|::push_slot_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(two);\n    let back_to_one: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =\n        |container|::pop_slot_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(three);",
    );
    let (command_succeeded, _, stderr) = inspect(
        "alloc-container-overflow-push",
        "within_capacity_no_reach",
        &overflow_push,
    );
    assert!(
        !command_succeeded,
        "pushing beyond held capacity must be rejected"
    );
    assert!(
        stderr.contains("cannot prove requires contract for call push_slot_allocated"),
        "{stderr}"
    );

    // Negative 5: leaking replaced backing after growth is rejected.
    let leaked_replaced = source.replace(
        "|alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(replaced);",
        "",
    );
    let (command_succeeded, _, stderr) = inspect(
        "alloc-container-leak-replaced",
        "grow_and_release",
        &leaked_replaced,
    );
    assert!(
        !command_succeeded,
        "leaking replaced backing must be rejected"
    );
    assert!(stderr.contains("a linear value is still held"), "{stderr}");

    // Negative 6: leaking rejected claim after incompatible-size growth is rejected.
    let leaked_rejected = source.replace(
        "|alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(rejected_claim);",
        "",
    );
    let (command_succeeded, _, stderr) = inspect(
        "alloc-container-leak-rejected",
        "grow_and_release",
        &leaked_rejected,
    );
    assert!(
        !command_succeeded,
        "leaking rejected claim must be rejected"
    );
    assert!(stderr.contains("a linear value is still held"), "{stderr}");
}

#[test]
fn explicit_instance_bump_growth_accounts_for_cursor_exhaustion_and_retired_backing() {
    let source = r#"use {allocation}/bump/bump.omg as bump;
use {allocation}/container.omg as container;
use {allocation}/extent.omg as range;
use {allocation}/main.omg as backing;

machine grow_and_reset_bump(whole: |backing|::VacantStorage) -> |bump|::Bump
reaches none
requires whole.length == 24
ensures
    result.base == whole.base,
    result.capacity == 24,
    result.remaining == 24
{
    mutable strategy: |bump|::Bump = |bump|::open(move whole);
    let initial: |backing|::VacantStorage = |bump|::allocate(@mutable strategy, 8, 24);
    let opened: |container|::BumpContainer = |container|::open_bump(move initial, 2);
    // Within-capacity pushes use held backing without changing the bump cursor (remaining stays 16).
    let one: |container|::BumpContainer = |container|::push_slot_bump(move opened);
    let full: |container|::BumpContainer = |container|::push_slot_bump(move one);
    |bump|::check_remaining(strategy.remaining, 24, 8);
    // Grow from the explicit-instance bump allocator (16 bytes -> remaining 0),
    // returning the replaced 8-byte backing so both halves recombine for reset.
    let grown: |container|::BumpGrown = |container|::grow_with_bump(move full, @mutable strategy, 4, 16);
    |bump|::check_remaining(strategy.remaining, 16, 16);
    let { container as grown_container, retired_storage } = move grown;
    let pushed: |container|::BumpContainer = |container|::push_slot_bump(move grown_container);
    let final_storage: |backing|::VacantStorage = |container|::close_bump(move pushed);
    recombine_and_reset(move strategy, move retired_storage, move final_storage)

    machine recombine_and_reset(
        strategy: |bump|::Bump,
        retired: |backing|::VacantStorage,
        final_storage: |backing|::VacantStorage
    ) -> |bump|::Bump
    requires
        strategy.capacity == 24,
        strategy.remaining == 0,
        retired.base == strategy.base,
        retired.length == 8,
        final_storage.length == 16,
        embed(final_storage.base) == embed(retired.base) + 8
    ensures
        result.base == strategy.base,
        result.capacity == 24,
        result.remaining == 24
    {
        let combined: |backing|::VacantStorage = |range|::merge_extents(move retired, move final_storage);
        |bump|::reset(move strategy, move combined)
    }
}

data TryBumpResult {
    case Grew(strategy: |bump|::Bump, retired: |backing|::VacantStorage, final_storage: |backing|::VacantStorage);
    case Exhausted(strategy: |bump|::Bump, final_storage: |backing|::VacantStorage);
}

machine try_grow_bump_accounts_for_both_outcomes(
    whole: |backing|::VacantStorage,
    requested_capacity: u64
) -> TryBumpResult
reaches none
requires
    whole.length == 24,
    requested_capacity <= 10,
    requested_capacity >= 2
{
    mutable strategy: |bump|::Bump = |bump|::open(move whole);
    let initial: |backing|::VacantStorage = |bump|::allocate(@mutable strategy, 8, 24);
    let opened: |container|::BumpContainer = |container|::open_bump(move initial, 2);
    let full: |container|::BumpContainer = |container|::push_slot_bump(|container|::push_slot_bump(move opened));
    let outcome: TryBumpResult = match |container|::try_grow_with_bump(move full, @mutable strategy, requested_capacity) {
        |container|::BumpGrowOutcome::Grown { container as grown, retired_storage } ->
            finish_grown(move grown, move retired_storage, move strategy),
        |container|::BumpGrowOutcome::Exhausted { container as kept } ->
            finish_exhausted(move kept, move strategy)
    };
    outcome

    machine finish_grown(
        grown: |container|::BumpContainer,
        retired: |backing|::VacantStorage,
        strategy: |bump|::Bump
    ) -> TryBumpResult
    {
        let released: |bump|::Released = |bump|::release(move strategy, move retired);
        let { strategy as s1, retired_storage as r1 } = move released;
        let final_storage: |backing|::VacantStorage = |container|::close_bump(move grown);
        let released2: |bump|::Released = |bump|::release(move s1, move final_storage);
        let { strategy as s2, retired_storage as r2 } = move released2;
        TryBumpResult::Grew {
            strategy: move s2,
            retired: move r1,
            final_storage: move r2
        }
    }

    machine finish_exhausted(kept: |container|::BumpContainer, strategy: |bump|::Bump) -> TryBumpResult
    {
        let final_storage: |backing|::VacantStorage = |container|::close_bump(move kept);
        let released: |bump|::Released = |bump|::release(move strategy, move final_storage);
        let { strategy as s1, retired_storage as r1 } = move released;
        TryBumpResult::Exhausted {
            strategy: move s1,
            final_storage: move r1
        }
    }
}

machine main() {}
"#;

    for machine in [
        "grow_and_reset_bump",
        "try_grow_bump_accounts_for_both_outcomes",
    ] {
        let (command_succeeded, stdout, stderr) = inspect("bump-growth-ok", machine, source);
        assert!(
            command_succeeded,
            "{machine} failed:\nstderr:\n{stderr}\nstdout:\n{stdout}"
        );
    }

    // Negative 1: resetting bump allocator without merging `retired` is rejected.
    let omit_retired = source.replace(
        "let combined: |backing|::VacantStorage = |range|::merge_extents(move retired, move final_storage);\n        |bump|::reset(move strategy, move combined)",
        "|bump|::reset(move strategy, move final_storage)",
    );
    let (command_succeeded, _, stderr) = inspect(
        "bump-growth-omit-retired",
        "grow_and_reset_bump",
        &omit_retired,
    );
    assert!(
        !command_succeeded,
        "resetting bump allocator without retired growth backing must be rejected: {stderr}"
    );

    // Negative 2: requesting growth beyond `strategy.remaining` on `grow_with_bump` is rejected.
    let over_remaining = source.replace(
        "grow_with_bump(move full, @mutable strategy, 4, 16)",
        "grow_with_bump(move full, @mutable strategy, 5, 16)",
    );
    assert_ne!(over_remaining, source);
    let (command_succeeded, _, stderr) = inspect(
        "bump-growth-over-remaining",
        "grow_and_reset_bump",
        &over_remaining,
    );
    assert!(
        !command_succeeded,
        "growing past remaining bump capacity must be rejected"
    );
    assert!(
        stderr.contains("cannot prove requires contract for call grow_with_bump"),
        "{stderr}"
    );

    // Negative 3: pushing into `full` without growing is rejected.
    let push_full = source.replace(
        "let grown: |container|::BumpGrown = |container|::grow_with_bump(move full, @mutable strategy, 4, 16);",
        "let overflow: |container|::BumpContainer = |container|::push_slot_bump(move full);\n    let grown: |container|::BumpGrown = |container|::grow_with_bump(move overflow, @mutable strategy, 4, 16);",
    );
    assert_ne!(push_full, source);
    let (command_succeeded, _, stderr) =
        inspect("bump-growth-push-full", "grow_and_reset_bump", &push_full);
    assert!(
        !command_succeeded,
        "pushing past bump container capacity must be rejected"
    );
    assert!(
        stderr.contains("cannot prove requires contract for call push_slot_bump"),
        "{stderr}"
    );
}

#[test]
fn reset_requires_the_entire_issued_prefix_even_when_the_other_extent_is_returned() {
    // Keep both linear extents accounted for. Only the premature reset is invalid.
    let source = r#"use {allocation}/bump/bump.omg as bump;
use {allocation}/main.omg as backing;

machine incomplete_reset(whole: |backing|::VacantStorage) -> |bump|::Released
requires whole.length == 24
{
    mutable state: |bump|::Bump = |bump|::open(whole);
    let first: |backing|::VacantStorage = |bump|::allocate(@mutable state, 8, 24);
    let second: |backing|::VacantStorage = |bump|::allocate(@mutable state, 8, 16);
    |bump|::release(|bump|::reset(state, first), second)
}

machine main() {}"#;
    let suffix_only = source.replace("state, first), second", "state, second), first");
    for program in [source, suffix_only.as_str()] {
        let (command_succeeded, _, diagnostic) =
            inspect("bump-partial-reset", "incomplete_reset", program);
        assert!(!command_succeeded);
        assert!(
            diagnostic
                .contains("cannot prove requires contract for call reset from incomplete_reset"),
            "{diagnostic}"
        );
    }
}

#[test]
fn incompatible_reclamation_is_rejected_on_growth_and_release() {
    let source = r#"use {allocation}/container.omg as container;
use {allocation}/allocator.omg as alloc;

data RamBacking {}

machine grow_explicit<'a>(
    c: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
)
reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
requires c.length <= 4
{
    let attempt: |alloc|::AllocationOutcome<|alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>> =
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::try_allocate(16, c.storage.align);
    match |container|::apply_growth_outcome::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(c, attempt, 4) {
        |container|::AllocatedReplacement::Grown { container as grown, replaced } ->
            release_pair_explicit(grown, replaced),
        |container|::AllocatedReplacement::RejectedClaim { container as kept, rejected_claim, reason } ->
            release_pair_explicit(kept, rejected_claim),
        |container|::AllocatedReplacement::Unchanged { container as kept, reason } ->
            release_one_explicit(kept)
    };

    machine release_pair_explicit(
        v: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>,
        extra: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    {
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(extra);
        let claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
            |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(v);
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(claim);
    }

    machine release_one_explicit(
        v: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    {
        let claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
            |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(v);
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>::deallocate(claim);
    }
}

machine grow_implicit<'a>(
    c: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>
)
reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>
requires c.length <= 4
{
    let attempt: |alloc|::AllocationOutcome<|alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>> =
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>::try_allocate(16, c.storage.align);
    match |container|::apply_growth_outcome::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>(c, attempt, 4) {
        |container|::AllocatedReplacement::Grown { container as grown, replaced } ->
            release_pair_implicit(grown, replaced),
        |container|::AllocatedReplacement::RejectedClaim { container as kept, rejected_claim, reason } ->
            release_pair_implicit(kept, rejected_claim),
        |container|::AllocatedReplacement::Unchanged { container as kept, reason } ->
            release_one_implicit(kept)
    };

    machine release_pair_implicit(
        v: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>,
        extra: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>
    {
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>::deallocate(extra);
        let claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim> =
            |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>(v);
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>::deallocate(claim);
    }

    machine release_one_implicit(
        v: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>
    )
    reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>
    {
        let claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim> =
            |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>(v);
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>::deallocate(claim);
    }
}

machine main() {}
"#;

    for machine in ["grow_explicit", "grow_implicit"] {
        let (command_succeeded, stdout, stderr) = inspect("reclaim-ok", machine, source);
        assert!(
            command_succeeded,
            "{machine} failed:\nstderr:\n{stderr}\nstdout:\n{stdout}"
        );
    }

    // Negative 1: growing an `ExplicitRelease` container using only `ImplicitReclaim` allocator authority.
    let mismatched_reach = source.replace(
        "reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>",
        "reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>",
    );
    let (command_succeeded, _, stderr) =
        inspect("reclaim-bad-reach", "grow_explicit", &mismatched_reach);
    assert!(
        !command_succeeded,
        "growing ExplicitRelease container with ImplicitReclaim reach must be rejected: {stderr}"
    );

    // Negative 2: applying an `ImplicitReclaim` allocation outcome to an `ExplicitRelease` container.
    let mismatched_outcome = r#"use {allocation}/container.omg as container;
use {allocation}/allocator.omg as alloc;
data RamBacking {}
machine bad_growth_outcome<'a>(
    c: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
) -> |container|::AllocatedReplacement<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>
requires c.length <= 4
{
    let attempt: |alloc|::AllocationOutcome<|alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>> =
        |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>::try_allocate(16, c.storage.align);
    |container|::apply_growth_outcome::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(c, attempt, 4)
}
machine main() {}
"#;
    let (command_succeeded, _, stderr) = inspect(
        "reclaim-bad-outcome",
        "bad_growth_outcome",
        mismatched_outcome,
    );
    assert!(
        !command_succeeded,
        "applying ImplicitReclaim backing to ExplicitRelease container must be rejected: {stderr}"
    );

    // Negative 3: closing an `ExplicitRelease` container and deallocating through `ImplicitReclaim`.
    let mismatched_deallocate = r#"use {allocation}/container.omg as container;
use {allocation}/allocator.omg as alloc;
data RamBacking {}
machine bad_dealloc<'a>(
    c: |container|::AllocatedContainer<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
)
reaches |alloc|::Allocator<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>
{
    let claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |container|::close_allocated::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(c);
    |alloc|::Allocator::<RamBacking, |alloc|::ReadWrite, |alloc|::ImplicitReclaim>::deallocate(claim);
}
machine main() {}
"#;
    let (command_succeeded, _, stderr) =
        inspect("reclaim-bad-dealloc", "bad_dealloc", mismatched_deallocate);
    assert!(
        !command_succeeded,
        "deallocating ExplicitRelease claim through ImplicitReclaim allocator must be rejected: {stderr}"
    );
}
