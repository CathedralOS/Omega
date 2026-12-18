//! Positive and negative twins for package review retention across trait requirement
//! signatures, generic type aliases, and richer member type applications.
use super::project;

const PACKAGE_BUILD: &str = r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "retention_pkg" };
}"#;

#[test]
fn retains_generic_trait_requirements_and_rejects_private_service_reach_leak() {
    let positive = project::stage(
        "pkgrev-trait-req-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"public data Cell { value: u64; }
public boundary trait Console {
    machine write() reaches Console;
}
public boundary trait Logger {
    machine log() reaches <= Console;
}
public boundary trait Memory {
    machine fill<'source>(value: @'source mutable Cell, count: u64) -> @'source mutable Cell
        reaches none
        requires count == 8;
}
public const Bias: u64 = 1u64;
public data Padded<const Count: u64> = [u8; Count + Bias];
public trait Forward<Value> {
    machine forward<const Count: u64>(value: Value) -> Value { value }
}
public Selected<const Count: u64> satisfies Forward<Padded<Count>> {}"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: a public requirement cannot name a private service in its installation-bound reach.
    let negative = project::stage(
        "pkgrev-trait-req-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"boundary trait PrivateConsole {
    machine write() reaches PrivateConsole;
}
public boundary trait Logger {
    machine log() reaches <= PrivateConsole;
}"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "private service reach in public trait must fail closed"
    );
    assert!(
        diagnostic.contains("private service") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_generic_type_parameter_aliases_and_rejects_private_alias_target_leak() {
    let positive = project::stage(
        "pkgrev-alias-type-param-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"public data Choice<T [copy]> [copy] {
    case Some(value: T);
    case Empty;
}
public data Chosen<T [copy]> = Choice<T>;"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: a public generic type alias cannot leak a private generic data type.
    let negative = project::stage(
        "pkgrev-alias-type-param-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"data HiddenChoice<T [copy]> [copy] {
    case Some(value: T);
    case Empty;
}
public data Leaked<T [copy]> = HiddenChoice<T>;"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public alias leaking private generic target must fail closed"
    );
    assert!(
        diagnostic.contains("private declaration") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_richer_member_types_and_rejects_invalid_contract_twin() {
    let positive = project::stage(
        "pkgrev-member-types-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"data Callback<Value> = machine(argument: @Value, count: u64) -> bool reaches none requires count <= 64;
data Holder<'view> { value: @'view u64; }
boundary trait Bytes {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T reaches none requires Count > 0;
}
SelectedBytes satisfies Bytes {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T requires Count > 0 { bytes[Count - 1] }
}
machine check<'view>(holder: Holder<'view>, slice: @[u8], count: u64) -> u64
    requires count <= 64
{
    let observed: u64 = $holder.value;
    let len: u64 = slice.length;
    let _: bool = observed == len;
    count
}"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: calling a retained requirement without proving its const bound is rejected.
    let negative = project::stage(
        "pkgrev-member-types-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"boundary trait Bytes {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T reaches none requires Count > 0;
}
SelectedBytes satisfies Bytes {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T requires Count > 0 { bytes[Count - 1] }
}
machine bad(bytes: @[u8; 0]) -> u8 reaches Bytes {
    Bytes::last::<0u64>(bytes)
}"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(!accepted, "violating retained const bound must fail");
    assert!(
        diagnostic.contains("requires") || diagnostic.contains("failed"),
        "{diagnostic}"
    );
}

#[test]
fn retains_public_generic_machines_and_rejects_private_service_reach_in_generic_machine() {
    let positive = project::stage(
        "pkgrev-public-generic-machine-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"public boundary trait Console {
    machine write() reaches Console;
}
public machine shift_right<const Count: u64>(value: u64) -> u64
    requires Count < 64u64
{
    value
}
public machine identity<Value>(value: Value) -> Value {
    value
}
public machine log_generic<Value>(value: Value) -> Value
    reaches Console
{
    value
}
public trait Guarded<const Limit: i32> {
    machine check(value: i32) -> i32 crashes? Trap value < Limit;
}"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: a public generic machine cannot leak a private service in its reaches clause.
    let negative = project::stage(
        "pkgrev-public-generic-machine-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"boundary trait PrivateConsole {
    machine write() reaches PrivateConsole;
}
public machine leak<Value>(value: Value) -> Value
    reaches PrivateConsole
{
    value
}"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public generic machine reaching private service must fail closed"
    );
    assert!(
        diagnostic.contains("private service") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_byte_sequence_domain_predicates_lifetime_data_and_const_traits() {
    let positive = project::stage(
        "pkgrev-domain-bytes-lifetime-data-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"use {omega}/language/core/collections/byte_observation.omg as bytes;
public domain [u8]::Path
    requires |bytes|::no_nul(@self[..]);
public data BorrowedSlice<'reason> {
    text: @'reason [u8] in Path;
}
public trait Policy {
    machine allow() -> bool;
}
public trait Tagged<const Selected: Policy> {}"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: lifetime-generic public data cannot expose a private field type.
    let negative = project::stage(
        "pkgrev-domain-bytes-lifetime-data-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"data Secret {
    value: u64;
}
public data Leaked<'reason> {
    hidden: @'reason Secret;
}"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "lifetime-generic public data exposing private type must fail closed"
    );
    assert!(
        diagnostic.contains("private declaration") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}
