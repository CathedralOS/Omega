// End-to-end verification (native + Psi execution, runtime layout erasure,
// and fail-closed negative twins) for the untrusted `omega::allocation`
// modules (`extent.omg`, `run.omg`, `vec.omg`, `allocator.omg`) built purely
// over canonical `omega::core::memory::{Region, Resident, EachAt}`.
#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

use std::process::{Command, Stdio};

const BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "allocation_core_memory" };
    let _allocation: DependencyRegistration = Build::dependency(
        builder,
        |dependency|::from_source(Source::Bundled { name: "allocation" })
    );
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

fn assert_rejected(name: &str, machine: &str, source: &str) {
    let (command_succeeded, stdout, stderr) = inspect(name, machine, source);
    let combined = format!("stdout:\n{stdout}\nstderr:\n{stderr}");
    assert!(
        !command_succeeded,
        "expected `{name}` to be rejected, got:\n{combined}"
    );
    assert!(
        !combined.contains("entry specialization was not lowered")
            && !combined.contains("UndeclaredIdentifier")
            && !combined.contains("expected identifier")
            && !combined.contains("expected `:` after data field"),
        "negative twin `{name}` failed for setup/syntax error instead of semantic rejection:\n{combined}"
    );
}

#[test]
fn untrusted_extent_run_vec_and_allocator_run_natively_and_in_psi() {
    let source = r#"use {allocation}/allocator.omg as alloc;
use {allocation}/extent.omg as ext;
use {allocation}/run.omg as run_mod;
use {allocation}/vec.omg as vec;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data Entry24 {
    first: u64;
    second: u64;
    third: u64;
}

data LinearToken [linear] {
    tag: u64;
}

data RamBacking {}

machine discharge_token(token: LinearToken) -> u64
    reaches none {
    let { tag } = move token;
    tag
}

data Empty {}

// Exercises `Vec<Entry24>` across push_within_capacity, slice reads/writes,
// pop_last, grow_into across page-rounded 4096-byte backing with 24-byte
// elements (`2896 = 120 * 24 + 16` tail slack), capacity, and exact
// full-4096-byte reclamation via `retire_plain`.
public data VecPlainScope {}
VecPlainScope satisfies |resident|::StackRegionScope<4096u64, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        backing: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 4096u64> in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 4096u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let whole: |ext|::Extent = |ext|::from_region::<base, 4096u64>(runtime_base, 4096u64, move backing);
        let parts: |ext|::VacantExtentParts = |ext|::split_extent(move whole, 1200u64);
        let { taken as small_ext, rest as big_ext } = move parts;
        // `small_ext` is 1200 bytes (50 * 24); `big_ext` is 2896 bytes (120 * 24 + 16 tail slack).
        let v0: |vec|::Vec<Entry24> = |vec|::with_extent::<Entry24>(move small_ext);
        let v1: |vec|::Vec<Entry24> = |vec|::push_within_capacity::<Entry24>(move v0, Entry24 { first: 10u64, second: 20u64, third: 30u64 });
        mutable v2: |vec|::Vec<Entry24> = |vec|::push_within_capacity::<Entry24>(move v1, Entry24 { first: 40u64, second: 50u64, third: 60u64 });
        let ro: @[Entry24] = |vec|::as_slice::<Entry24>(@v2);
        let first_val: u64 = ro[0u64].first;
        let rw: @mutable [Entry24] = |vec|::as_mut_slice::<Entry24>(@mutable v2);
        rw[1u64].third = 99u64;
        let popped: |vec|::PoppedElement<Entry24> = |vec|::pop_last::<Entry24>(move v2);
        let { vec as v3, value } = move popped;
        let popped_third: u64 = value.third;
        let grown: |vec|::GrownVec<Entry24> = |vec|::grow_into::<Entry24>(move v3, move big_ext);
        let { vec as v4, old_backing as old_ext } = move grown;
        let cap_big: u64 = |vec|::capacity::<Entry24>(@v4);
        let new_ext: |ext|::Extent = |vec|::retire_plain::<Entry24>(move v4);
        let retired: |ext|::Extent = |ext|::merge_extents(move old_ext, move new_ext);
        let { base as _, length as _, region as returned_region } = move retired;
        |resident|::StackRegionReturn { region: move returned_region, output: first_val +% popped_third +% cap_big }
    }
}

machine merge_48_24(
    left: |ext|::Extent,
    right: |ext|::Extent,
    left_base: address,
    right_base: address
) -> |ext|::Extent
    requires left.base == left_base, left.length == 48u64, right.base == right_base, right.length == 24u64, embed(right_base) == embed(left_base) + 48
    ensures result.base == left_base, result.length == 72u64
    reaches none {
    |ext|::merge_extents(move left, move right)
}

// Exercises fallible `Vec<Entry24>` boundaries (`pop` returning `Empty`,
// `push` returning `Pushed` then `Full`, and `try_grow_into` returning
// `TooSmall` while conserving both the vector and the rejected extent).
public data VecFallibleScope {}
VecFallibleScope satisfies |resident|::StackRegionScope<72u64, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        backing: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 72u64> in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 72u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let whole: |ext|::Extent = |ext|::from_region::<base, 72u64>(runtime_base, 72u64, move backing);
        let parts: |ext|::VacantExtentParts = |ext|::split_extent(move whole, 48u64);
        let { taken as cap48, rest as cap24 } = move parts;
        let cap24_base: address = cap24.base;
        let v_empty: |vec|::Vec<Entry24> = |vec|::with_extent::<Entry24>(move cap48);
        let outcome: |resident|::StackRegionReturn<base, 72u64, u64> = match |vec|::pop::<Entry24>(move v_empty) {
            |vec|::VecPopOutcome::Empty { vec as v0 } -> {
                let v1: |vec|::Vec<Entry24> = |vec|::push_within_capacity::<Entry24>(move v0, Entry24 { first: 1u64, second: 2u64, third: 3u64 });
                let v2: |vec|::Vec<Entry24> = |vec|::push_within_capacity::<Entry24>(move v1, Entry24 { first: 4u64, second: 5u64, third: 6u64 });
                match |vec|::push::<Entry24>(move v2, Entry24 { first: 7u64, second: 8u64, third: 9u64 }) {
                    |vec|::VecPushOutcome::Full { vec as full_v, value as rejected_val } -> {
                        match |vec|::try_grow_into::<Entry24>(move full_v, move cap24) {
                            |vec|::VecGrowOutcome::TooSmall { vec as kept, rejected_backing } -> {
                                let ext48: |ext|::Extent = |vec|::retire_plain::<Entry24>(move kept);
                                let merged: |ext|::Extent = merge_48_24(move ext48, move rejected_backing, runtime_base, cap24_base);
                                let { base as _, length as _, region as returned_region } = move merged;
                                |resident|::StackRegionReturn { region: move returned_region, output: rejected_val.third }
                            },
                            |vec|::VecGrowOutcome::Grown { vec as kept, old_backing } -> {
                                let ext24: |ext|::Extent = |vec|::retire_plain::<Entry24>(move kept);
                                let merged: |ext|::Extent = merge_48_24(move old_backing, move ext24, runtime_base, cap24_base);
                                let { base as _, length as _, region as returned_region } = move merged;
                                |resident|::StackRegionReturn { region: move returned_region, output: 0u64 }
                            }
                        }
                    },
                    |vec|::VecPushOutcome::Pushed { vec as kept } -> {
                        let ext48: |ext|::Extent = |vec|::retire_plain::<Entry24>(move kept);
                        let merged: |ext|::Extent = merge_48_24(move ext48, move cap24, runtime_base, cap24_base);
                        let { base as _, length as _, region as returned_region } = move merged;
                        |resident|::StackRegionReturn { region: move returned_region, output: 0u64 }
                    }
                }
            },
            |vec|::VecPopOutcome::Popped { vec as kept, value as _ } -> {
                let ext48: |ext|::Extent = |vec|::retire_plain::<Entry24>(move kept);
                let merged: |ext|::Extent = merge_48_24(move ext48, move cap24, runtime_base, cap24_base);
                let { base as _, length as _, region as returned_region } = move merged;
                |resident|::StackRegionReturn { region: move returned_region, output: 0u64 }
            }
        };
        outcome
    }
}

// Exercises `Vec<LinearToken>`: push, grow, pop, discharge, `into_extent_empty`.
public data VecLinearScope {}
VecLinearScope satisfies |resident|::StackRegionScope<1024u64, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        backing: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 1024u64> in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 1024u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let whole: |ext|::Extent = |ext|::from_region::<base, 1024u64>(runtime_base, 1024u64, move backing);
        let parts: |ext|::VacantExtentParts = |ext|::split_extent(move whole, 256u64);
        let { taken as small_ext, rest as big_ext } = move parts;
        let v0: |vec|::Vec<LinearToken> = |vec|::with_extent::<LinearToken>(move small_ext);
        let v1: |vec|::Vec<LinearToken> = |vec|::push_within_capacity::<LinearToken>(move v0, LinearToken { tag: 77u64 });
        let grown: |vec|::GrownVec<LinearToken> = |vec|::grow_into::<LinearToken>(move v1, move big_ext);
        let { vec as v2, old_backing as old_ext } = move grown;
        let popped: |vec|::PoppedElement<LinearToken> = |vec|::pop_last::<LinearToken>(move v2);
        let { vec as v3, value } = move popped;
        let popped_tag: u64 = discharge_token(move value);
        let new_ext: |ext|::Extent = |vec|::into_extent_empty::<LinearToken>(move v3);
        let rejoined: |ext|::Extent = |ext|::merge_extents(move old_ext, move new_ext);
        let { base as _, length as _, region as returned_region } = move rejoined;
        |resident|::StackRegionReturn { region: move returned_region, output: popped_tag }
    }
}

machine roundtrip_alloc<'a>(
    alloc_ext: |ext|::Extent
) -> |ext|::Extent
    requires alloc_ext.length >= 64u64
    ensures result.base == alloc_ext.base, result.length == alloc_ext.length
    reaches none {
    let claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |alloc|::Allocation { extent: move alloc_ext, align: 16u64 };
    let aparts: |alloc|::AllocationParts<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |alloc|::split_allocation::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(move claim, 64u64);
    let { left as al, right as ar } = move aparts;
    let amerged: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease> =
        |alloc|::merge_allocations::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(move al, move ar);
    let { extent, align as _ } = move amerged;
    move extent
}

machine alloc_size<'a>() -> u64
    reaches none {
    size_of::<|alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>>()
}

// Exercises `Run<Entry24>` (`zero_initialize`, `as_mut_slice`, `split`, `merge`,
// `relocate`, `as_slice`, `retire_plain`, `empty_at_address`, `retire_empty`).
public data RunScope {}
RunScope satisfies |resident|::StackRegionScope<4096u64, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        backing: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 4096u64> in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 4096u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let whole: |ext|::Extent = |ext|::from_region::<base, 4096u64>(runtime_base, 4096u64, move backing);
        let empty_run: |run_mod|::Run<Entry24> = |run_mod|::empty_at_address::<Entry24>(runtime_base);
        |run_mod|::retire_empty::<Entry24>(move empty_run);
        let parts: |ext|::VacantExtentParts = |ext|::split_extent(move whole, 192u64);
        let { taken as run_ext, rest as rest1 } = move parts;
        let parts2: |ext|::VacantExtentParts = |ext|::split_extent(move rest1, 192u64);
        let { taken as dst_ext, rest as tail_ext } = move parts2;

        mutable r0: |run_mod|::Run<Entry24> = |run_mod|::zero_initialize::<Entry24>(move run_ext, 8u64);
        let rw: @mutable [Entry24] = |run_mod|::as_mut_slice::<Entry24>(@mutable r0);
        rw[2u64].first = 123u64;
        let rparts: |run_mod|::RunParts<Entry24> = |run_mod|::split::<Entry24>(move r0, 3u64);
        let { left, right } = move rparts;
        let rejoined_run: |run_mod|::Run<Entry24> = |run_mod|::merge::<Entry24>(move left, move right);
        let reloc: |run_mod|::RelocatedRun<Entry24> = |run_mod|::relocate::<Entry24>(move rejoined_run, move dst_ext);
        let { run as moved_run, vacated as old_run_ext } = move reloc;
        let ro: @[Entry24] = |run_mod|::as_slice::<Entry24>(@moved_run);
        let read_back: u64 = ro[2u64].first;
        let new_run_ext: |ext|::Extent = |run_mod|::retire_plain::<Entry24>(move moved_run);

        let right_merged: |ext|::Extent = |ext|::merge_extents(move new_run_ext, move tail_ext);
        let full_merged: |ext|::Extent = |ext|::merge_extents(move old_run_ext, move right_merged);
        let { base as _, length as _, region as returned_region } = move full_merged;
        |resident|::StackRegionReturn { region: move returned_region, output: read_back }
    }
}

// Exercises `Run::{initialize_one, extract_one}` and untrusted
// `allocator::{split_allocation, merge_allocations}` (`reaches none`).
public data OneRunAndAllocScope {}
OneRunAndAllocScope satisfies |resident|::StackRegionScope<1024u64, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        backing: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 1024u64> in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 1024u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let whole: |ext|::Extent = |ext|::from_region::<base, 1024u64>(runtime_base, 1024u64, move backing);
        let parts: |ext|::VacantExtentParts = |ext|::split_extent(move whole, 24u64);
        let { taken as one_ext, rest as alloc_ext } = move parts;
        let one_run: |run_mod|::Run<Entry24> = |run_mod|::initialize_one::<Entry24>(move one_ext, Entry24 { first: 5u64, second: 6u64, third: 7u64 });
        let extracted: |run_mod|::ExtractedElement<Entry24> = |run_mod|::extract_one::<Entry24>(move one_run);
        let { vacated as one_vac, value as one_val } = move extracted;
        let tail_ext: |ext|::Extent = roundtrip_alloc(move alloc_ext);
        let merged: |ext|::Extent = |ext|::merge_extents(move one_vac, move tail_ext);
        let { base as _, length as _, region as returned_region } = move merged;
        |resident|::StackRegionReturn { region: move returned_region, output: one_val.third }
    }
}

public machine main()
    crashes? Trap {
    // Verify erased core memory fields occupy zero runtime bytes.
    let ext_sz: u64 = size_of::<|ext|::Extent>();
    let zext_sz: u64 = size_of::<|ext|::ZeroedExtent>();
    let run_sz: u64 = size_of::<|run_mod|::Run<Entry24>>();
    let vec_sz: u64 = size_of::<|vec|::Vec<Entry24>>();
    let alloc_sz: u64 = alloc_size();
    match ext_sz == 16u64 && zext_sz == 16u64 && run_sz == 16u64 && vec_sz == 40u64 && alloc_sz == 24u64 {
        true -> {},
        false -> { crash Trap; }
    };

    mutable buf1: [u64; 512];
    let s1: u64 = |resident|::with_stack_region::<512u64, 4096u64, Empty, u64, VecPlainScope>(@mutable buf1, Empty {});
    mutable buf_fallible: [u64; 9];
    let s_fallible: u64 = |resident|::with_stack_region::<9u64, 72u64, Empty, u64, VecFallibleScope>(@mutable buf_fallible, Empty {});
    mutable buf2: [u64; 128];
    let s2: u64 = |resident|::with_stack_region::<128u64, 1024u64, Empty, u64, VecLinearScope>(@mutable buf2, Empty {});
    mutable buf3: [u64; 512];
    let s3: u64 = |resident|::with_stack_region::<512u64, 4096u64, Empty, u64, RunScope>(@mutable buf3, Empty {});
    mutable buf4: [u64; 128];
    let s4: u64 = |resident|::with_stack_region::<128u64, 1024u64, Empty, u64, OneRunAndAllocScope>(@mutable buf4, Empty {});
    // Expected: s1 = 10 + 99 + 120 = 229, s_fallible = 9, s2 = 77, s3 = 123, s4 = 7.
    transition s1 == 229u64 && s_fallible == 9u64 && s2 == 77u64 && s3 == 123u64 && s4 == 7u64 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;

    let directory = project::stage(
        "allocation-core-memory-native-psi",
        &[("main.omg", source), ("build.omg", BUILD)],
    );

    let psi = command(directory.path())
        .args(["run", "build.omg"])
        .output()
        .expect("omega run executes");
    assert!(
        psi.status.success(),
        "Psi run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );

    let mut native_command = command(directory.path());
    native_command.args(["build", "build.omg"]);
    let built = project::build_and_run_command(&mut native_command);
    assert!(
        built.compiler.status.success(),
        "native build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    let execution = built.execution.expect("native binary executed");
    assert!(
        execution.status.success(),
        "native execution failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&execution.stdout),
        String::from_utf8_lossy(&execution.stderr)
    );
    assert_eq!(psi.status.code(), execution.status.code());
    assert_eq!(psi.stdout, execution.stdout);
    assert_eq!(psi.stderr, execution.stderr);
}

#[test]
fn zeroed_page_run_conserves_4096_mod_24_tail_slack() {
    let source = r#"use {allocation}/extent.omg as ext;
use {allocation}/run.omg as run_mod;

data Entry24 {
    first: u64;
    second: u64;
    third: u64;
}

// A 4096-byte zeroed OS page holds 170 24-byte entries (4080 bytes) with 16
// trailing bytes conserved in `PageRun::tail_slack`; `retire_plain_page`
// recomposes the exact original 4096-byte `Extent` in zero runtime work.
machine page_roundtrip(
    page: |ext|::ZeroedExtent
) -> |ext|::Extent
    requires page.length == 4096u64, embed(page.base) % 8 == 0
    ensures result.base == page.base, result.length == 4096u64
    reaches none {
    mutable pr: |run_mod|::PageRun<Entry24> = |run_mod|::adopt_zeroed_page::<Entry24>(move page, 170u64);
    let rw: @mutable [Entry24] = |run_mod|::as_page_mut_slice::<Entry24>(@mutable pr);
    rw[0u64].first = 42u64;
    let ro: @[Entry24] = |run_mod|::as_page_slice::<Entry24>(@pr);
    let _v: u64 = ro[0u64].first;
    |run_mod|::retire_plain_page::<Entry24>(move pr)
}

public machine main() {}
"#;
    let (command_succeeded, stdout, stderr) =
        inspect("zeroed-page-run-4096-mod-24", "page_roundtrip", source);
    assert!(command_succeeded, "stdout:\n{stdout}\nstderr:\n{stderr}");
}

#[test]
fn untrusted_allocation_negative_twins_fail_closed() {
    // 1. Dropping `Extent` without discharging it must be rejected.
    assert_rejected(
        "neg-drop-extent",
        "bad",
        r#"use {allocation}/extent.omg as ext;
machine bad(storage: |ext|::Extent) reaches none {}
public machine main() {}
"#,
    );

    // 2. Dropping `Run<Entry24>` without retiring it must be rejected.
    assert_rejected(
        "neg-drop-run",
        "bad",
        r#"use {allocation}/run.omg as run_mod;
data Entry24 { first: u64; second: u64; third: u64; }
machine bad(run: |run_mod|::Run<Entry24>) reaches none {}
public machine main() {}
"#,
    );

    // 3. Dropping `Vec<Entry24>` without retiring it must be rejected.
    assert_rejected(
        "neg-drop-vec",
        "bad",
        r#"use {allocation}/vec.omg as vec;
data Entry24 { first: u64; second: u64; third: u64; }
machine bad(v: |vec|::Vec<Entry24>) reaches none {}
public machine main() {}
"#,
    );

    // 4. `vec::retire_plain` on `Vec<LinearToken>` must be rejected.
    assert_rejected(
        "neg-vec-retire-plain-linear",
        "bad",
        r#"use {allocation}/extent.omg as ext;
use {allocation}/vec.omg as vec;
data LinearToken [linear] { tag: u64; }
machine bad(v: |vec|::Vec<LinearToken>) -> |ext|::Extent reaches none {
    |vec|::retire_plain::<LinearToken>(move v)
}
public machine main() {}
"#,
    );

    // 5. `run::retire_plain` on `Run<LinearToken>` must be rejected.
    assert_rejected(
        "neg-run-retire-plain-linear",
        "bad",
        r#"use {allocation}/extent.omg as ext;
use {allocation}/run.omg as run_mod;
data LinearToken [linear] { tag: u64; }
machine bad(r: |run_mod|::Run<LinearToken>) -> |ext|::Extent reaches none {
    |run_mod|::retire_plain::<LinearToken>(move r)
}
public machine main() {}
"#,
    );

    // 6. `vec::into_extent_empty` on a non-empty `Vec` must be rejected.
    assert_rejected(
        "neg-vec-into-extent-nonempty",
        "bad",
        r#"use {allocation}/extent.omg as ext;
use {allocation}/vec.omg as vec;
data Entry24 { first: u64; second: u64; third: u64; }
machine bad(v: |vec|::Vec<Entry24>) -> |ext|::Extent
    requires v.count == 1u64
    reaches none {
    |vec|::into_extent_empty::<Entry24>(move v)
}
public machine main() {}
"#,
    );

    // 7. Passing `UnknownFill` `Extent` to `run::adopt_zeroed` must be rejected.
    assert_rejected(
        "neg-adopt-zeroed-unknown-fill",
        "bad",
        r#"use {allocation}/extent.omg as ext;
use {allocation}/run.omg as run_mod;
data Entry24 { first: u64; second: u64; third: u64; }
machine bad(storage: |ext|::Extent) -> |run_mod|::Run<Entry24>
    requires storage.length == 24u64, embed(storage.base) % 8 == 0
    reaches none {
    |run_mod|::adopt_zeroed::<Entry24>(move storage, 1u64)
}
public machine main() {}
"#,
    );

    // 8. Merging non-adjacent extents must be rejected.
    assert_rejected(
        "neg-merge-nonadjacent-extents",
        "bad",
        r#"use {allocation}/extent.omg as ext;
machine bad(left: |ext|::Extent, right: |ext|::Extent) -> |ext|::Extent
    requires left.length == 64u64, right.length == 64u64
    reaches none {
    |ext|::merge_extents(move left, move right)
}
public machine main() {}
"#,
    );

    // 9. Unaligned `split_allocation` must be rejected.
    assert_rejected(
        "neg-unaligned-split-allocation",
        "bad",
        r#"use {allocation}/allocator.omg as alloc;
data RamBacking {}
machine bad<'a>(
    claim: |alloc|::Allocation<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
) -> |alloc|::AllocationParts<'a, RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>
    requires claim.align == 16u64, claim.extent.length == 64u64
    reaches none {
    |alloc|::split_allocation::<RamBacking, |alloc|::ReadWrite, |alloc|::ExplicitRelease>(move claim, 10u64)
}
public machine main() {}
"#,
    );
}

#[test]
fn allocation_core_memory_modules_carry_zero_compiler_privileges() {
    let root = support::repository_root().join("source/library/allocation");
    for file in ["extent.omg", "run.omg", "vec.omg"] {
        let content = std::fs::read_to_string(root.join(file)).unwrap();
        assert!(
            !content.contains("boundary ") && !content.contains("Unsafe"),
            "{file} must remain completely untrusted (no `boundary` or `Unsafe`)"
        );
    }
    let allocator = std::fs::read_to_string(root.join("allocator.omg")).unwrap();
    assert!(
        !allocator.contains("boundary machine") && !allocator.contains("Unsafe"),
        "allocator.omg must not declare boundary machines or use Unsafe"
    );
}
