// We verify zero-sentinel home-layout compaction (geometry, zero-init, repairs,
// owned cleanup, and jointly recasted aliases) agrees between Psi and native
// while refusing unsafe equal-size recasts.

#[path = "../../support/project.rs"]
mod project;

use std::path::Path;
use target::TargetProfile;

fn run_psi(project: &Path, library: &Path) -> std::process::Output {
    project::observe_command(
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["run", "build.omg"])
            .current_dir(project)
            .env("OMEGA_LIBRARY_ROOT", library),
    )
}

fn build_and_run_native(project: &Path, library: &Path) -> project::BuiltProgram {
    project::build_and_run_command(
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["build", "build.omg"])
            .current_dir(project)
            .env("OMEGA_LIBRARY_ROOT", library),
    )
}

#[test]
fn home_layout_zero_sentinel_agrees_on_psi_and_native() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let target = TargetProfile::host().target_name();

    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "home_layout_e2e" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
    );

    let positive = r#"use {omega}/language/core/memory/c_layout.omg;
use {omega}/language/core/memory/layout.omg;

data NonZeroU8 [copy] requires value >= 1u8 {
    value: u8;
}

data NonZeroU32 [copy] requires value != 0u32 {
    value: u32;
}

data NonZeroU64 [copy] requires value > 0u64 {
    value: u64;
}

data AtLeastFive [copy] requires value >= 5u32 {
    value: u32;
}

data NonNegI32 [copy] requires value >= 0i32 {
    value: i32;
}

data OptNonZeroU8 [copy] {
    case None;
    case Some(item: NonZeroU8);
}

data OptNonZeroU32 [copy] {
    case None;
    case Some(item: NonZeroU32);
}

data OptNonZeroU64 [copy] {
    case None;
    case Some(item: NonZeroU64);
}

data OptAtLeastFive [copy] {
    case None;
    case Some(item: AtLeastFive);
}

data OptPlainU32 [copy] {
    case None;
    case Some(value: u32);
}

data OptNonNegI32 [copy] {
    case None;
    case Some(item: NonNegI32);
}

// Explicit ABI layout wrapper preserves its own layout contract.
NonZeroCAbiPolicy satisfies |layout|::Layout<NonZeroU32> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        |c_layout|::CAbiPolicy::<NonZeroU32>::plan(schema, target)
    }
}

data CNonZeroU32 = |layout|::LayoutStorage<NonZeroU32, NonZeroCAbiPolicy>;

data OptCAbiNonZero [copy] {
    case None;
    case Some(item: CNonZeroU32);
}

// Non-copyable owned payload inside a compact optional.
data OwnedNonZero requires value != 0u32 {
    value: u32;
}

data OptOwnedNonZero {
    case None;
    case Some(item: OwnedNonZero);
}

data Carrier [copy] {
    first: OptNonZeroU32;
    second: OptNonZeroU8;
}

machine unwrap_or(value: OptNonZeroU32, fallback: u32) -> u32 reaches none {
    transition value {
        OptNonZeroU32::None -> fallback,
        OptNonZeroU32::Some { item } -> item.value,
    }
}

machine unwrap_u8(value: @OptNonZeroU8) -> u8 reaches none {
    transition value {
        OptNonZeroU8::None -> 0u8,
        OptNonZeroU8::Some { item } -> item.value,
    }
}

machine unwrap_u64(value: OptNonZeroU64) -> u64 reaches none {
    transition value {
        OptNonZeroU64::None -> 0u64,
        OptNonZeroU64::Some { item } -> item.value,
    }
}

machine unwrap_plain(opt: OptPlainU32) -> u32 reaches none {
    transition opt {
        OptPlainU32::None -> 99u32,
        OptPlainU32::Some { value } -> value,
    }
}

machine unwrap_non_neg(value: OptNonNegI32) -> i32 reaches none {
    transition value {
        OptNonNegI32::None -> -1i32,
        OptNonNegI32::Some { item } -> item.value,
    }
}

machine unwrap_owned(value: OptOwnedNonZero) -> u32 reaches none {
    transition value {
        OptOwnedNonZero::None -> 0u32,
        OptOwnedNonZero::Some { item } -> item.value,
    }
}

// Legal temporary predicate violation followed by restoration in an invariant window.
machine repair_nonzero(target: @mutable NonZeroU32, replacement: u32)
requires replacement != 0u32
reaches none
{
    target.value = 0u32;
    target.value = replacement;
}

machine repair_opt(target: @mutable OptNonZeroU32, replacement: u32) -> bool8
requires replacement != 0u32
reaches none
{
    let outcome: bool8 = match target {
        OptNonZeroU32::None -> false,
        OptNonZeroU32::Some { item } -> {
            repair_nonzero(@mutable item, replacement);
            true
        },
    };
    outcome
}

data BoxA [copy] {
    opt: OptNonZeroU32;
    tag: u32;
}

data BoxB [copy] {
    opt: OptNonZeroU32;
    tag: u32;
}

machine write_box_b_tag(target: @mutable BoxB, next_tag: u32) reaches none {
    target.tag = next_tag;
}

machine update_box_tag_via_alias(storage: @mutable BoxA, next_tag: u32) reaches none {
    let view: @mutable BoxB = storage as @mutable BoxB;
    write_box_b_tag(view, next_tag);
}

machine read_box_tag_via_alias(storage: @BoxA) -> u32 reaches none {
    let view: @BoxB = storage as @BoxB;
    view.tag
}

machine check_recast_alias() -> bool8 reaches none {
    // Jointly transformed record recast: both BoxA and BoxB compact from 12 bytes
    // (8-byte tagged sum + 4-byte u32) to 8 bytes (4-byte zero-sentinel sum + 4-byte u32),
    // placing `tag` at byte offset 4 in both representations.
    mutable boxed: BoxA = BoxA {
        opt: OptNonZeroU32::Some { item: NonZeroU32 { value: 21u32 } },
        tag: 55u32,
    };
    let saw_55: bool8 = read_box_tag_via_alias(@boxed) == 55u32;
    update_box_tag_via_alias(@mutable boxed, 99u32);
    let saw_99: bool8 = boxed.tag == 99u32;
    let opt_intact: bool8 = unwrap_or(boxed.opt, 0u32) == 21u32;
    let box_sizes_ok: bool8 = size_of::<BoxA>() == 8u64 && size_of::<BoxB>() == 8u64;

    saw_55 && saw_99 && opt_intact && box_sizes_ok
}

public machine main() crashes? Trap {
    // 1. Measured compact geometry vs tagged controls.
    let sizes_ok: bool8 =
        size_of::<OptNonZeroU8>() == 1u64
        && align_of::<OptNonZeroU8>() == 1u64
        && size_of::<OptNonZeroU32>() == 4u64
        && align_of::<OptNonZeroU32>() == 4u64
        && size_of::<OptNonZeroU64>() == 8u64
        && align_of::<OptNonZeroU64>() == 8u64
        && size_of::<OptAtLeastFive>() == 4u64
        && size_of::<OptOwnedNonZero>() == 4u64
        && size_of::<OptPlainU32>() == 8u64
        && align_of::<OptPlainU32>() == 4u64
        && size_of::<OptNonNegI32>() == 8u64
        && size_of::<OptCAbiNonZero>() == 8u64;

    // 2. Zero construction produces case 0 (None).
    let zero_u8: OptNonZeroU8;
    let zero_u32: OptNonZeroU32;
    let zero_u64: OptNonZeroU64;
    let zero_ok: bool8 =
        (zero_u8 in OptNonZeroU8::None)
        && !(zero_u8 in OptNonZeroU8::Some)
        && (zero_u32 in OptNonZeroU32::None)
        && !(zero_u32 in OptNonZeroU32::Some)
        && (zero_u64 in OptNonZeroU64::None)
        && unwrap_or(zero_u32, 42u32) == 42u32
        && unwrap_u8(@zero_u8) == 0u8
        && unwrap_u64(zero_u64) == 0u64;

    // 3. Construction, transport (record fields, calls, returns), projection & membership.
    let carrier: Carrier = Carrier {
        first: OptNonZeroU32::Some { item: NonZeroU32 { value: 123u32 } },
        second: OptNonZeroU8::Some { item: NonZeroU8 { value: 9u8 } },
    };
    let some_u64: OptNonZeroU64 = OptNonZeroU64::Some { item: NonZeroU64 { value: 999u64 } };
    let transport_ok: bool8 =
        (carrier.first in OptNonZeroU32::Some)
        && !(carrier.first in OptNonZeroU32::None)
        && unwrap_or(carrier.first, 0u32) == 123u32
        && unwrap_u8(@carrier.second) == 9u8
        && unwrap_u64(some_u64) == 999u64;

    // 4. Controls: zero-valid payloads distinguish Some(0) from None.
    let plain_none: OptPlainU32 = OptPlainU32::None;
    let plain_zero: OptPlainU32 = OptPlainU32::Some { value: 0u32 };
    let non_neg_none: OptNonNegI32 = OptNonNegI32::None;
    let non_neg_zero: OptNonNegI32 = OptNonNegI32::Some { item: NonNegI32 { value: 0i32 } };
    let controls_ok: bool8 =
        (plain_none in OptPlainU32::None)
        && (plain_zero in OptPlainU32::Some)
        && unwrap_plain(plain_none) == 99u32
        && unwrap_plain(plain_zero) == 0u32
        && (non_neg_none in OptNonNegI32::None)
        && (non_neg_zero in OptNonNegI32::Some)
        && unwrap_non_neg(non_neg_none) == -1i32
        && unwrap_non_neg(non_neg_zero) == 0i32;

    // 5. Legal temporary predicate violation followed by restoration.
    mutable repaired: OptNonZeroU32 = OptNonZeroU32::Some {
        item: NonZeroU32 { value: 5u32 },
    };
    let mut_ok: bool8 = repair_opt(@mutable repaired, 77u32);
    let repair_ok: bool8 = mut_ok && unwrap_or(repaired, 0u32) == 77u32;

    // 6. Owned cleanup / disposal of non-copyable compact sum.
    let owned_none: OptOwnedNonZero = OptOwnedNonZero::None;
    let owned_some: OptOwnedNonZero = OptOwnedNonZero::Some {
        item: OwnedNonZero { value: 33u32 },
    };
    let owned_ok: bool8 =
        unwrap_owned(owned_none) == 0u32 && unwrap_owned(owned_some) == 33u32;

    // 7. Jointly transformed recasts and mutable aliases.
    let recast_ok: bool8 = check_recast_alias();

    transition sizes_ok && zero_ok && transport_ok && controls_ok && repair_ok && owned_ok && recast_ok {
        true -> done(),
        false -> bad(),
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;

    let scratch = project::stage(
        "home-layout-e2e-positive",
        &[("build.omg", &build), ("main.omg", positive)],
    );

    let psi = run_psi(scratch.path(), &library);
    assert!(
        psi.status.success(),
        "Psi run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );

    let built = build_and_run_native(scratch.path(), &library);
    assert!(
        built.compiler.status.success(),
        "Native build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    let native_run = built.execution.expect("native executable must run");
    assert!(
        native_run.status.success(),
        "Native run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&native_run.stdout),
        String::from_utf8_lossy(&native_run.stderr)
    );
    assert_eq!(psi.status.code(), native_run.status.code());
    assert_eq!(psi.stdout, native_run.stdout);
    drop(scratch);

    // Negative twin 1: incompatible encodings with equal sizes (total OptNonZeroU32 -> restricted OptAtLeastFive).
    let negative_restricted = r#"data NonZeroU32 [copy] requires value != 0u32 { value: u32; }
data AtLeastFive [copy] requires value >= 5u32 { value: u32; }
data OptNonZeroU32 [copy] { case None; case Some(item: NonZeroU32); }
data OptAtLeastFive [copy] { case None; case Some(item: AtLeastFive); }
public machine main() {
    let a: OptNonZeroU32 = OptNonZeroU32::Some { item: NonZeroU32 { value: 2u32 } };
    let bad: @OptAtLeastFive = @a as @OptAtLeastFive;
    let _k: bool8 = bad in OptAtLeastFive::Some;
}
"#;
    let scratch_neg1 = project::stage(
        "home-layout-e2e-neg-restricted",
        &[("build.omg", &build), ("main.omg", negative_restricted)],
    );
    let neg1 = run_psi(scratch_neg1.path(), &library);
    assert!(
        !neg1.status.success(),
        "recasting total zero-sentinel sum to restricted zero-sentinel sum of equal size must be refused"
    );
    drop(scratch_neg1);

    // Negative twin 2: incompatible encodings with equal sizes (4-byte tagged TagOnly -> 4-byte zero-sentinel OptNonZeroU32).
    let negative_tagged = r#"data NonZeroU32 [copy] requires value != 0u32 { value: u32; }
data OptNonZeroU32 [copy] { case None; case Some(item: NonZeroU32); }
data TagOnly [copy] { case A; case B; }
public machine main() {
    let tag: TagOnly = TagOnly::B;
    let bad: @OptNonZeroU32 = @tag as @OptNonZeroU32;
    let _k: bool8 = bad in OptNonZeroU32::Some;
}
"#;
    let scratch_neg2 = project::stage(
        "home-layout-e2e-neg-tagged",
        &[("build.omg", &build), ("main.omg", negative_tagged)],
    );
    let neg2 = run_psi(scratch_neg2.path(), &library);
    assert!(
        !neg2.status.success(),
        "recasting tagged sum to zero-sentinel sum of equal size must be refused"
    );
    drop(scratch_neg2);

    // Negative twin 3: mutable raw-word alias of non-total zero-sentinel sum must be refused.
    let negative_mut_word = r#"data AtLeastFive [copy] requires value >= 5u32 { value: u32; }
data OptAtLeastFive [copy] { case None; case Some(item: AtLeastFive); }
data RawWord [copy] { bits: u32; }
machine corrupt(storage: @mutable OptAtLeastFive) {
    let view: @mutable RawWord = storage as @mutable RawWord;
    view.bits = 2u32;
}
public machine main() {
    mutable x: OptAtLeastFive = OptAtLeastFive::Some { item: AtLeastFive { value: 5u32 } };
    corrupt(@mutable x);
}
"#;
    let scratch_neg3 = project::stage(
        "home-layout-e2e-neg-mut-word",
        &[("build.omg", &build), ("main.omg", negative_mut_word)],
    );
    let neg3 = run_psi(scratch_neg3.path(), &library);
    assert!(
        !neg3.status.success(),
        "mutable raw-byte recast of non-total zero-sentinel sum must be refused"
    );
    drop(scratch_neg3);
}
