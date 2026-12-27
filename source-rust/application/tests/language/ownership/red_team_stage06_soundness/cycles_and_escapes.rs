// Category 6: Unranked mutual recursion cycles and unauthorized service /
// `Unsafe` / `NativeBorrow` escapes.

use super::{assert_evil_project_rejected, assert_evil_rejected, assert_legal_twin, host_profile};

const UNSAFE_IMPORT: &str = "use {omega}/language/core/memory/unsafe.omg as native;";

#[test]
fn evil_unranked_and_non_decreasing_recursion_cycles() {
    // 79. Direct unranked self-recursion
    assert_evil_rejected(
        "unranked_direct_self_recursion",
        r"machine spin(n: u64) -> u64 {
    transition n == 0u64 {
        true -> 0u64,
        false -> spin(n - 1u64),
    }
}
machine main() { let _: u64 = spin(5u64); }",
    );

    // 80. Unranked 2-cycle mutual recursion
    assert_evil_rejected(
        "unranked_two_cycle_mutual_recursion",
        r"machine ping(n: u64) -> u64 {
    transition n == 0u64 {
        true -> 0u64,
        false -> pong(n - 1u64),
    }
}
machine pong(n: u64) -> u64 {
    transition n == 0u64 {
        true -> 1u64,
        false -> ping(n - 1u64),
    }
}
machine main() { let _: u64 = ping(4u64); }",
    );

    // 81. Unranked 3-cycle mutual recursion
    assert_evil_rejected(
        "unranked_three_cycle_mutual_recursion",
        r"machine step_a(n: u64) -> u64 {
    transition n == 0u64 { true -> 0u64, false -> step_b(n - 1u64), }
}
machine step_b(n: u64) -> u64 {
    transition n == 0u64 { true -> 1u64, false -> step_c(n - 1u64), }
}
machine step_c(n: u64) -> u64 {
    transition n == 0u64 { true -> 2u64, false -> step_a(n - 1u64), }
}
machine main() { let _: u64 = step_a(3u64); }",
    );

    // 82. Mutual recursion with non-decreasing rank (`ping(n) -> pong(n) -> ping(n)`)
    assert_evil_rejected(
        "mutual_recursion_non_decreasing_rank",
        r"use {omega}/language/core/math/nat.omg;
machine ping(n: u64) -> u64
terminates by n -> |nat|::Nat::Descending
{
    transition n == 0u64 {
        true -> 0u64,
        false -> pong(n),
    }
}
machine pong(n: u64) -> u64
terminates by n -> |nat|::Nat::Descending
{
    transition n == 0u64 {
        true -> 1u64,
        false -> ping(n),
    }
}
machine main() { let _: u64 = ping(4u64); }",
    );

    // 83. Direct recursion with constant rank (`spin(n)` calls `spin(n)`)
    assert_evil_rejected(
        "direct_recursion_constant_rank",
        r"use {omega}/language/core/math/nat.omg;
machine spin(n: u64) -> u64
terminates by n -> |nat|::Nat::Descending
{
    transition n == 0u64 {
        true -> 0u64,
        false -> spin(n),
    }
}
machine main() { let _: u64 = spin(4u64); }",
    );

    // 84. Nested helper recursion with non-decreasing rank
    assert_evil_rejected(
        "nested_helper_recursion_non_decreasing_rank",
        r"use {omega}/language/core/math/nat.omg;
machine outer(n: u64) -> u64
terminates by n -> |nat|::Nat::Descending
{
    transition n > 0u64 {
        true -> inner(n),
        false -> 0u64
    }
    machine inner(k: u64) -> u64
    requires k > 0u64
    {
        outer(k)
    }
}
machine main() { let _: u64 = outer(2u64); }",
    );
}

#[test]
fn evil_unauthorized_service_and_unsafe_native_borrow_escapes() {
    let target = host_profile();

    // 85. Direct unauthorized service reach (caller omits `reaches RawHost`)
    let service_build = format!(
        r#"use main.omg as app;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "unauth_service_direct" }};
    Build::select_provider::<|app|::RawHost, |app|::LocalRawHost>(plan, {target});
    Build::bind(plan, {target}::ProgramEntry, |app|::main);
}}"#
    );
    let direct_service_main = r"public boundary trait RawHost {
    machine read(seed: u64) -> u64 reaches RawHost;
}
public LocalRawHost satisfies RawHost {
    machine read(seed: u64) -> u64 reaches RawHost { seed }
}
machine sneaky(seed: u64) -> u64 reaches none {
    RawHost::read(seed)
}
public machine main() {
    let _: u64 = sneaky(7u64);
}";
    assert_evil_project_rejected(
        "unauthorized_service_reach_direct",
        &[
            ("build.omg", &service_build),
            ("main.omg", direct_service_main),
        ],
        &["--check", "--target", target],
        &["build.omg"],
    );

    // 86. Transitive unauthorized service reach hidden through helper
    let transitive_service_main = r"public boundary trait RawHost {
    machine read(seed: u64) -> u64 reaches RawHost;
}
public LocalRawHost satisfies RawHost {
    machine read(seed: u64) -> u64 reaches RawHost { seed }
}
machine middle(seed: u64) -> u64 reaches RawHost {
    RawHost::read(seed)
}
machine sneaky(seed: u64) -> u64 reaches none {
    middle(seed)
}
public machine main() {
    let _: u64 = sneaky(7u64);
}";
    assert_evil_project_rejected(
        "unauthorized_service_reach_transitive",
        &[
            ("build.omg", &service_build),
            ("main.omg", transitive_service_main),
        ],
        &["--check", "--target", target],
        &["build.omg"],
    );

    // 87. `NativeBorrow::borrow_at` without any `Build::enable_unsafe` grant
    let no_grant_build = format!(
        r#"{UNSAFE_IMPORT}
use main.omg as app;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "unauth_borrow_at" }};
    Build::bind(plan, {target}::ProgramEntry, |app|::main);
}}"#
    );
    let borrow_at_main = format!(
        r#"{UNSAFE_IMPORT}
machine probe(addr: address) -> u8 {{
    let view: @u8 = |native|::borrow_at::<u8>(addr);
    $view
}}
public machine main() {{
    let cell: u8 = 7u8;
    let _: u8 = probe((@cell) as address);
}}"#
    );
    assert_evil_project_rejected(
        "native_borrow_at_without_unsafe_grant",
        &[
            ("build.omg", &no_grant_build),
            ("main.omg", &borrow_at_main),
        ],
        &["--check", "--target", target],
        &["build.omg"],
    );

    // 88. `NativeBorrow::borrow_mutable_at` with only `RawMemoryRead` (missing `RawMemoryWrite`)
    let read_only_build = format!(
        r#"{UNSAFE_IMPORT}
use main.omg as app;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "unauth_borrow_mut_at" }};
    Build::enable_unsafe::<|native|::RawMemoryRead>(plan);
    Build::bind(plan, {target}::ProgramEntry, |app|::main);
}}"#
    );
    let borrow_mut_at_main = format!(
        r#"{UNSAFE_IMPORT}
machine probe(addr: address) {{
    let view: @mutable u8 = |native|::borrow_mutable_at::<u8>(addr);
    $view = 7u8;
}}
public machine main() {{
    mutable cell: u8 = 1u8;
    probe((@mutable cell) as address);
}}"#
    );
    assert_evil_project_rejected(
        "native_borrow_mutable_at_with_only_read_grant",
        &[
            ("build.omg", &read_only_build),
            ("main.omg", &borrow_mut_at_main),
        ],
        &["--check", "--target", target],
        &["build.omg"],
    );

    // 89. `NativeBorrow::upgrade_mutability` with only `RawMemoryRead` (missing `BorrowMutabilityUpgrade`)
    let upgrade_main = format!(
        r#"{UNSAFE_IMPORT}
public machine main() {{
    mutable cell: u64 = 1u64;
    let shared: @u64 = @cell;
    let upgraded: @mutable u64 = |native|::upgrade_mutability::<u64>(shared);
    $upgraded = 2u64;
}}"#
    );
    assert_evil_project_rejected(
        "native_upgrade_mutability_with_only_read_grant",
        &[("build.omg", &read_only_build), ("main.omg", &upgrade_main)],
        &["--check", "--target", target],
        &["build.omg"],
    );

    // 90. Standalone `upgrade_mutability` without any `BuildPlan` opt-in
    assert_evil_rejected(
        "native_borrow_standalone_without_build_plan",
        &format!(
            r#"{UNSAFE_IMPORT}
machine main() {{
    mutable cell: u64 = 1u64;
    let shared: @u64 = @cell;
    let upgraded: @mutable u64 = |native|::upgrade_mutability::<u64>(shared);
    $upgraded = 2u64;
}}"#
        ),
    );
}

#[test]
fn legal_ranked_mutual_recursion_twin_matches_psi_and_native() {
    assert_legal_twin(
        "legal_ranked_mutual_recursion",
        r"use {omega}/language/core/math/nat.omg;
machine is_even(n: u64) -> bool8
terminates by n -> |nat|::Nat::Descending
{
    transition n == 0u64 {
        true -> true,
        false -> is_odd(n - 1u64),
    }
}
machine is_odd(n: u64) -> bool8
terminates by n -> |nat|::Nat::Descending
{
    transition n == 0u64 {
        true -> false,
        false -> is_even(n - 1u64),
    }
}
machine main() crashes? Trap {
    match is_even(6u64) && !is_even(5u64) && is_odd(5u64) {
        true -> {},
        false -> { crash Trap; },
    };
}",
    );
}
