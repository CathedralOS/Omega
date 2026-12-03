//! A record declared `dropped by finish` can still be taken apart by any
//! other machine of its own package with a complete consuming pattern.
//! Here `release` takes one `Lease` apart and returns its mark, and the
//! other `Lease` dies at the end of `main`, where `finish` disposes of it.
//!
//! The checker used to refuse every such program with "selected declaration
//! lost its exact canonical package owner": it read the decomposing
//! machine's package from its hermetic semantic identity, which is not in
//! the type identity grammar. It now reads the machine's nominal identity.
//! The refusal of a machine from another package is tested beside that
//! check, in `terminal-semantics`'s `structural/nominal_cleanup_tests.rs`.
//!
//! `wiki/spec/language/ownership.md`, "Paths and control flow": a record
//! with a selected cleanup "cannot be partially moved, and only an
//! authorized complete consuming pattern takes it apart".

use super::{program, support};

#[test]
fn a_machine_of_the_records_package_takes_it_apart_in_native_code_and_psi() {
    let source = std::fs::read_to_string(support::repository_root().join(
        "source-rust/application/tests/fixtures/ownership/run/\
             package_decomposes_selected_cleanup_record/main.omg",
    ))
    .unwrap();
    program::assert_silent_return(&source);
}

#[test]
fn unmatched_owned_sum_disposes_only_active_case_in_native_code_and_psi() {
    let source = r#"
data Counter { value: u64; }
data Token { id: u64; }
data Lease<'view> dropped by release { counter: @'view mutable Counter; value: u64; }
data Choice<'view> {
    case A(left: Token, right: Lease<'view>);
    case B(left: Token, right: Token);
}
machine release(lease: Lease) {
    let { counter, value } = move lease;
    counter.value = value;
}
machine discard(x: Choice) {}
machine main() crashes? Trap {
    let mutable counter_a: Counter = Counter { value: 10u64 };
    let choice_a: Choice = Choice::A {
        left: Token { id: 1u64 },
        right: Lease { counter: @mutable counter_a, value: 7u64 },
    };
    discard(choice_a);

    let mutable counter_b: Counter = Counter { value: 10u64 };
    let choice_b: Choice = Choice::B {
        left: Token { id: 1u64 },
        right: Token { id: 2u64 },
    };
    discard(choice_b);

    transition counter_a.value == 7u64 && counter_b.value == 10u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

/// Acceptance:
/// - Automatic cleanup and a direct source call to the same machine dispose of
///   each component exactly once.
/// - An owner-package `into_parts` returns the components without cleanup running.
/// - A value constructed inside a cleanup machine keeps its normal cleanup.
/// - An ignored component (`_` and `..`) is disposed of by its own cleanup.
#[test]
fn owned_cleanup_lifecycle_direct_calls_into_parts_nested_construction_and_ignored_components() {
    let source = r#"
use {omega}/language/core/numeric_policy/numeric_policy.omg;
data Counter { value: u64 in |numeric_policy|::Wrapping; }

data Inner<'v> dropped by drop_inner {
    counter: @'v mutable Counter;
}
machine drop_inner<'v>(inner: Inner<'v>) {
    let Inner { counter } = move inner;
    counter.value = counter.value + 1u64;
}

data Helper<'v> dropped by drop_helper {
    counter: @'v mutable Counter;
}
machine drop_helper<'v>(helper: Helper<'v>) {
    let Helper { counter } = move helper;
    counter.value = counter.value + 1u64;
}

data Outer<'o, 'i, 'h> dropped by drop_outer {
    outer_counter: @'o mutable Counter;
    child: Inner<'i>;
    helper_counter: @'h mutable Counter;
    kept: u64;
}
machine drop_outer<'o, 'i, 'h>(outer: Outer<'o, 'i, 'h>) {
    let Outer { outer_counter, child, helper_counter, kept as _ } = move outer;
    outer_counter.value = outer_counter.value + 1u64;
    let helper: Helper<'h> = Helper { counter: helper_counter };
}

data OuterParts<'i> {
    child: Inner<'i>;
    kept: u64;
}
machine into_parts<'o, 'i, 'h>(outer: Outer<'o, 'i, 'h>) -> OuterParts<'i> {
    let Outer { outer_counter as _, child, helper_counter as _, kept } = move outer;
    OuterParts { child: move child, kept: kept }
}

machine take_kept_rest<'o, 'i, 'h>(outer: Outer<'o, 'i, 'h>) -> u64 {
    let Outer { kept, .. } = move outer;
    kept
}

machine run_auto(oc: @mutable Counter, ic: @mutable Counter, hc: @mutable Counter) {
    let auto_val: Outer = Outer {
        outer_counter: oc,
        child: Inner { counter: ic },
        helper_counter: hc,
        kept: 10u64,
    };
}

machine run_direct(oc: @mutable Counter, ic: @mutable Counter, hc: @mutable Counter) {
    let direct_val: Outer = Outer {
        outer_counter: oc,
        child: Inner { counter: ic },
        helper_counter: hc,
        kept: 20u64,
    };
    drop_outer(move direct_val);
}

machine run_into_parts(oc: @mutable Counter, ic: @mutable Counter, hc: @mutable Counter) -> u64 {
    let parted: Outer = Outer {
        outer_counter: oc,
        child: Inner { counter: ic },
        helper_counter: hc,
        kept: 30u64,
    };
    let parts: OuterParts = into_parts(move parted);
    parts.kept
}

machine run_ignored_rest(oc: @mutable Counter, ic: @mutable Counter, hc: @mutable Counter) -> u64 {
    let ignored: Outer = Outer {
        outer_counter: oc,
        child: Inner { counter: ic },
        helper_counter: hc,
        kept: 42u64,
    };
    take_kept_rest(move ignored)
}

machine main() crashes? Trap {
    let mutable oc: Counter = Counter { value: 0u64 as + |numeric_policy|::Wrapping };
    let mutable ic: Counter = Counter { value: 0u64 as + |numeric_policy|::Wrapping };
    let mutable hc: Counter = Counter { value: 0u64 as + |numeric_policy|::Wrapping };

    run_auto(@mutable oc, @mutable ic, @mutable hc);
    run_direct(@mutable oc, @mutable ic, @mutable hc);
    let p: u64 = run_into_parts(@mutable oc, @mutable ic, @mutable hc);
    let k: u64 = run_ignored_rest(@mutable oc, @mutable ic, @mutable hc);

    // drop_outer ran twice (auto + direct), NOT for into_parts or take_kept_rest.
    // drop_helper ran twice (constructed inside drop_outer on auto + direct).
    // drop_inner ran four times (once per Outer's Inner component).
    transition oc.value == 2u64 && hc.value == 2u64 && ic.value == 4u64 && p == 30u64 && k == 42u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

/// Acceptance:
/// - An address-stable subject is consumed without relocation.
#[test]
fn address_stable_subject_and_backing_stay_in_place_through_cleanup_in_native_and_psi() {
    let source = r#"
use {omega}/language/core/numeric_policy/numeric_policy.omg;
data Flag dropped by clear_flag {
    held: AtomicU32;
}
machine clear_flag(flag: Flag) {
    flag.held.store(0u32, Publish);
    let Flag { held as _ } = move flag;
}

data Observe { in_cleanup: address; }
data Backing { value: u64 in |numeric_policy|::Wrapping; }
data Guard<'b, 'o> dropped by release_guard {
    backing: @'b mutable Backing;
    obs: @'o mutable Observe;
}
machine release_guard<'b, 'o>(guard: Guard<'b, 'o>) {
    let Guard { backing, obs } = move guard;
    obs.in_cleanup = address_of(backing);
    backing.value = backing.value + 1u64;
}

machine use_flag() {
    let mutable flag: Flag;
    flag.held.store(1u32, Publish);
}

machine use_guard(backing: @mutable Backing, obs: @mutable Observe) {
    let guard: Guard = Guard { backing: backing, obs: obs };
}

machine main() crashes? Trap {
    use_flag();
    let mutable backing: Backing = Backing { value: 5u64 as + |numeric_policy|::Wrapping };
    let mutable obs: Observe = Observe { in_cleanup: 0 };
    let before: address = address_of(@backing);
    use_guard(@mutable backing, @mutable obs);
    transition before != 0 && before == obs.in_cleanup && backing.value == 6u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

/// Acceptance:
/// - An owning `some` package with an owner-selected cleanup machine is disposed
///   of automatically; one with only a stored operation stays linear.
#[test]
fn owning_some_package_cleanup_runs_in_native_and_psi_and_rejects_without_selection() {
    let source = r#"
data Owner<T> [linear] {
    storage: u64;
    provider: u64;
}
data Finish<T> = machine(owner: Owner<T>) reaches none;
data Job<some S> [linear] dropped by close_job {
    owner: Owner<S>;
    finish: Finish<S>;
}
machine finish_byte(owner: Owner<u8>) reaches none {
    let { storage as _, provider as _ } = move owner;
}
machine close_job(job: Job) {
    let { owner, finish } = move job;
    (finish)(move owner);
}
machine run_job() {
    let owner: Owner<u8> = Owner { storage: 17u64, provider: 173u64 };
    let job: Job = Job { owner: move owner, finish: finish_byte };
}
machine main() {
    run_job();
}
"#;
    program::assert_silent_return(source);

    // Negative twin 1: without `dropped by`, the owning package stays linear.
    let without_cleanup = source.replace(" dropped by close_job", "");
    let (output, report) = program::invoke(&without_cleanup, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("a linear value is still held"),
        "expected unconsumed linear refusal, got:\n{report}"
    );

    // Negative twin 2: stored callable opts out with `terminates?`, so automatic cleanup rejects.
    let non_terminating = source.replace(
        "data Finish<T> = machine(owner: Owner<T>) reaches none;",
        "data Finish<T> = machine(owner: Owner<T>) reaches none terminates?;",
    );
    let (output, report) = program::invoke(&non_terminating, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("termination"),
        "expected termination refusal, got:\n{report}"
    );
}

/// Acceptance:
/// - A cleanup machine that lets its subject die whole rejects.
/// - A selected cleanup machine taking its subject by reference rejects.
/// - A projected move on a value with selected cleanup rejects everywhere.
/// - A capacity claim on the whole occurrence cannot vanish through an empty
///   or ignoring pattern.
#[test]
fn invalid_owned_cleanup_patterns_and_signatures_reject() {
    let self_die_whole = r#"
data Token dropped by drop_token { value: u64; }
machine drop_token(token: Token) {}
machine main() {
    let token: Token = Token { value: 1u64 };
}
"#;
    let (output, report) = program::invoke(self_die_whole, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("recursive generated cleanup"),
        "expected recursive cleanup refusal, got:\n{report}"
    );

    let by_reference_cleanup = r#"
data Token dropped by drop_token { value: u64; }
machine drop_token(token: @mutable Token) {}
machine main() {
    let token: Token = Token { value: 1u64 };
}
"#;
    let (output, report) = program::invoke(by_reference_cleanup, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("incompatible value parameter"),
        "expected by-value signature refusal, got:\n{report}"
    );

    let projected_move = r#"
data Inner { value: u64; }
data Outer dropped by drop_outer { inner: Inner; }
machine drop_outer(outer: Outer) {
    let Outer { inner as _ } = move outer;
}
machine steal(outer: Outer) -> Inner {
    move outer.inner
}
machine main() {
    let inner: Inner = steal(Outer { inner: Inner { value: 1u64 } });
}
"#;
    let (output, report) = program::invoke(projected_move, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("intact nominal wrapper"),
        "expected projected move refusal, got:\n{report}"
    );

    let vanishing_capacity_claim = r#"
use {omega}/language/core/content.omg;
use {omega}/language/core/foundation.omg as proof;
use {omega}/language/core/nat.omg;
data Region [linear] dropped by drop_region { base: address; length: u64; }
machine drop_region(region: Region) {
    let Region { base as _, length as _ } = move region;
}
domain Region::Owned;
machine Owned::content(region: @Region) -> |content|::IntervalSet<|nat|::Nat>
satisfies |content|::Content<Region, |content|::IntervalSet<|nat|::Nat>>::project {
    |content|::IntervalSet {
        start: embed(region.base) as |nat|::Nat,
        end: (embed(region.base) + embed(region.length)) as |nat|::Nat
    }
}
machine lose_claim(whole: Region in Owned) {
    let Region { .. } = move whole;
}
machine main() {
    let whole: Region in Owned = (Region { base: 10, length: 80 }) as +Owned;
    lose_claim(move whole);
}
"#;
    let (output, report) = program::invoke(vanishing_capacity_claim, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("qualified decomposition"),
        "expected capacity claim refusal, got:\n{report}"
    );
}

/// Acceptance:
/// - The consuming pattern in another package rejects, with the fields visible.
/// - A foreign generic helper instantiated with the type cannot write the pattern.
#[test]
fn foreign_package_and_foreign_generic_helper_cannot_decompose_selected_cleanup_record() {
    let owner_build = r#"
machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Package { name: "owner" };
}
"#;
    let owner_main = r#"
public data Lease dropped by finish { mark: u8; }
machine finish(lease: Lease) {
    let Lease { mark as _ } = move lease;
}
public machine make_lease(mark: u8) -> Lease {
    Lease { mark: mark }
}
"#;
    let foreign_app_build = r#"
use {omega}/build/dependency.omg;
use main.omg as app;
machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Application { name: "app" };
    let dep: DependencyDescription = |dependency|::from_source(Source::Path { location: "../owner" });
    _ = |dependency|::add(build, dep);
    Build::bind(build, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(build, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(build, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(build, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(build, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(build, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let foreign_app_main = r#"
use {owner}/main.omg as owner;
machine steal(lease: |owner|::Lease) -> u8 {
    let |owner|::Lease { mark } = move lease;
    mark
}
machine main() {
    let lease: |owner|::Lease = |owner|::make_lease(7u8);
    let mark: u8 = steal(move lease);
}
"#;
    let scratch = program::project::stage(
        "foreign-package-decompose",
        &[
            ("owner/build.omg", owner_build),
            ("owner/main.omg", owner_main),
            ("app/build.omg", foreign_app_build),
            ("app/main.omg", foreign_app_main),
        ],
    );
    let (ok, report) = program::project::status(&program::project::omega(
        &scratch.path().join("app"),
        &["--check", "build.omg"],
    ));
    assert!(!ok, "foreign package decomposition must reject");
    assert!(
        report
            .contains("only the carrier's declaring package or selected cleanup may decompose it"),
        "expected package authority refusal, got:\n{report}"
    );

    let helper_build = r#"
use {omega}/build/dependency.omg;
machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Package { name: "helper" };
    let dep: DependencyDescription = |dependency|::from_source(Source::Path { location: "../owner" });
    _ = |dependency|::add(build, dep);
}
"#;
    let helper_main = r#"
use {owner}/main.omg as owner;
public machine steal<T>(lease: |owner|::Lease, extra: T) -> u8 {
    let |owner|::Lease { mark } = move lease;
    mark
}
"#;
    let generic_app_build = r#"
use {omega}/build/dependency.omg;
use main.omg as app;
machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Application { name: "app" };
    let d1: DependencyDescription = |dependency|::from_source(Source::Path { location: "../owner" });
    _ = |dependency|::add(build, d1);
    let d2: DependencyDescription = |dependency|::from_source(Source::Path { location: "../helper" });
    _ = |dependency|::add(build, d2);
    Build::bind(build, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(build, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(build, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(build, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(build, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(build, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let generic_app_main = r#"
use {owner}/main.omg as owner;
use {helper}/main.omg as helper;
machine main() {
    let lease: |owner|::Lease = |owner|::make_lease(7u8);
    let mark: u8 = |helper|::steal::<u64>(move lease, 0u64);
}
"#;
    let scratch = program::project::stage(
        "foreign-generic-helper-decompose",
        &[
            ("owner/build.omg", owner_build),
            ("owner/main.omg", owner_main),
            ("helper/build.omg", helper_build),
            ("helper/main.omg", helper_main),
            ("app/build.omg", generic_app_build),
            ("app/main.omg", generic_app_main),
        ],
    );
    let (ok, report) = program::project::status(&program::project::omega(
        &scratch.path().join("app"),
        &["--check", "build.omg"],
    ));
    assert!(!ok, "foreign generic helper decomposition must reject");
    assert!(
        report
            .contains("only the carrier's declaring package or selected cleanup may decompose it"),
        "expected package authority refusal, got:\n{report}"
    );
}
