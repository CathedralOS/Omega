// Category 6: Unranked mutual recursion cycles and unauthorized service /
// `Unsafe` / `NativeBorrow` escapes.

use super::{
    assert_all_evil_rejected, assert_all_evil_with_prelude, assert_all_legal_twins,
    assert_evil_project_rejected, assert_evil_rejected, build_manifest, host_profile,
};

const NAT_IMPORT: &str = "use {omega}/language/core/math/nat.omg;";
const UNSAFE_IMPORT: &str = "use {omega}/language/core/memory/unsafe.omg as native;";
const RAW_HOST_PRELUDE: &str = "public boundary trait RawHost { machine read(seed: u64) -> u64 reaches RawHost; }\n\
public LocalRawHost satisfies RawHost { machine read(seed: u64) -> u64 reaches RawHost { seed } }";

#[test]
fn evil_unranked_and_non_decreasing_recursion_cycles() {
    assert_all_evil_rejected(&[
        (
            "unranked_direct_self_recursion",
            "machine spin(n: u64) -> u64 { transition n == 0u64 { true -> 0u64, false -> spin(n - 1u64), } }\nmachine main() { let _: u64 = spin(5u64); }",
        ),
        (
            "unranked_two_cycle_mutual_recursion",
            "machine ping(n: u64) -> u64 { transition n == 0u64 { true -> 0u64, false -> pong(n - 1u64), } }\nmachine pong(n: u64) -> u64 { transition n == 0u64 { true -> 1u64, false -> ping(n - 1u64), } }\nmachine main() { let _: u64 = ping(4u64); }",
        ),
        (
            "unranked_three_cycle_mutual_recursion",
            "machine step_a(n: u64) -> u64 { transition n == 0u64 { true -> 0u64, false -> step_b(n - 1u64), } }\nmachine step_b(n: u64) -> u64 { transition n == 0u64 { true -> 1u64, false -> step_c(n - 1u64), } }\nmachine step_c(n: u64) -> u64 { transition n == 0u64 { true -> 2u64, false -> step_a(n - 1u64), } }\nmachine main() { let _: u64 = step_a(3u64); }",
        ),
    ]);
    assert_all_evil_with_prelude(
        NAT_IMPORT,
        &[
            (
                "mutual_recursion_non_decreasing_rank",
                "machine ping(n: u64) -> u64 terminates by n -> |nat|::Nat::Descending { transition n == 0u64 { true -> 0u64, false -> pong(n), } }\nmachine pong(n: u64) -> u64 terminates by n -> |nat|::Nat::Descending { transition n == 0u64 { true -> 1u64, false -> ping(n), } }\nmachine main() { let _: u64 = ping(4u64); }",
            ),
            (
                "direct_recursion_constant_rank",
                "machine spin(n: u64) -> u64 terminates by n -> |nat|::Nat::Descending { transition n == 0u64 { true -> 0u64, false -> spin(n), } }\nmachine main() { let _: u64 = spin(4u64); }",
            ),
            (
                "nested_helper_recursion_non_decreasing_rank",
                "machine outer(n: u64) -> u64 terminates by n -> |nat|::Nat::Descending {\n    transition n > 0u64 { true -> inner(n), false -> 0u64 }\n    machine inner(k: u64) -> u64 requires k > 0u64 { outer(k) }\n}\nmachine main() { let _: u64 = outer(2u64); }",
            ),
        ],
    );
}

#[test]
fn evil_unauthorized_service_and_unsafe_native_borrow_escapes() {
    let target_name = host_profile();
    let check_arguments = ["--check", "--target", target_name];

    let service_build = build_manifest::hosted_application_manifest(
        "unauth_service_direct",
        "|app|::main",
        &[target_name],
        &[],
        &[],
        &[],
        &format!(
            "    Build::select_provider::<|app|::RawHost, |app|::LocalRawHost>(builder, {target_name});"
        ),
    );
    for (case_name, body) in [
        (
            "unauthorized_service_reach_direct",
            "machine sneaky(seed: u64) -> u64 reaches none { RawHost::read(seed) }\npublic machine main() { let _: u64 = sneaky(7u64); }",
        ),
        (
            "unauthorized_service_reach_transitive",
            "machine middle(seed: u64) -> u64 reaches RawHost { RawHost::read(seed) }\nmachine sneaky(seed: u64) -> u64 reaches none { middle(seed) }\npublic machine main() { let _: u64 = sneaky(7u64); }",
        ),
    ] {
        let main_source = format!("{RAW_HOST_PRELUDE}\n{body}");
        assert_evil_project_rejected(
            case_name,
            &[("build.omg", &service_build), ("main.omg", &main_source)],
            &check_arguments,
            &["build.omg"],
        );
    }

    let unsafe_manifest = |product_name: &str, extra_statement: &str| {
        format!(
            "{UNSAFE_IMPORT}\n{}",
            build_manifest::hosted_application_manifest(
                product_name,
                "|app|::main",
                &[target_name],
                &[],
                &[],
                &[],
                extra_statement,
            )
        )
    };
    let no_grant_build = unsafe_manifest("unauth_borrow_at", "");
    let read_only_build = unsafe_manifest(
        "unauth_borrow_mut_at",
        "    Build::enable_unsafe::<|native|::RawMemoryRead>(builder);",
    );

    let upgrade_body = "public machine main() {\n    mutable cell: u64 = 1u64;\n    let shared: @u64 = @cell;\n    let upgraded: @mutable u64 = |native|::upgrade_mutability::<u64>(shared);\n    $upgraded = 2u64;\n}";
    for (case_name, build_source, main_body) in [
        (
            "native_borrow_at_without_unsafe_grant",
            &no_grant_build,
            "machine probe(addr: address) -> u8 { let view: @u8 = |native|::borrow_at::<u8>(addr); $view }\npublic machine main() { let cell: u8 = 7u8; let _: u8 = probe((@cell) as address); }",
        ),
        (
            "native_borrow_mutable_at_with_only_read_grant",
            &read_only_build,
            "machine probe(addr: address) { let view: @mutable u8 = |native|::borrow_mutable_at::<u8>(addr); $view = 7u8; }\npublic machine main() { mutable cell: u8 = 1u8; probe((@mutable cell) as address); }",
        ),
        (
            "native_upgrade_mutability_with_only_read_grant",
            &read_only_build,
            upgrade_body,
        ),
    ] {
        let main_source = format!("{UNSAFE_IMPORT}\n{main_body}");
        assert_evil_project_rejected(
            case_name,
            &[("build.omg", build_source), ("main.omg", &main_source)],
            &check_arguments,
            &["build.omg"],
        );
    }

    assert_evil_rejected(
        "native_borrow_standalone_without_build_plan",
        &format!("{UNSAFE_IMPORT}\n{upgrade_body}"),
    );
}

#[test]
fn legal_ranked_mutual_recursion_twin_matches_psi_and_native() {
    assert_all_legal_twins(&[(
        "legal_ranked_mutual_recursion",
        "use {omega}/language/core/math/nat.omg;\n\
         machine is_even(n: u64) -> bool8 terminates by n -> |nat|::Nat::Descending { transition n == 0u64 { true -> true, false -> is_odd(n - 1u64), } }\n\
         machine is_odd(n: u64) -> bool8 terminates by n -> |nat|::Nat::Descending { transition n == 0u64 { true -> false, false -> is_even(n - 1u64), } }\n\
         machine main() crashes? Trap { match is_even(6u64) && !is_even(5u64) && is_odd(5u64) { true -> {}, false -> { crash Trap; }, }; }",
    )]);
}
