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
                r#"data Callback<Value> = machine(argument: @Value, count: u64) -> bool8 reaches none requires count <= 64;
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
    let _: bool8 = observed == len;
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
fn retains_generic_provider_arguments_and_domain_membership_on_const_parameters() {
    let source = r#"public trait Read<Board> {
    machine size(board: @Board) -> u32 reaches none;
}

public machine count<Board, const Device: Read<Board>>(board: @Board) -> u32 {
    Device::size(board)
}

public domain u64::NonZero requires self > 0u64;

public data Table<Element, const Capacity: u64>
    requires Capacity in NonZero
{
    values: [Element; Capacity];
}

public machine capacity<const Size: u64>() -> u64
    requires Size in NonZero
{
    Size
}"#;
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
    ];
    let positive = project::stage(
        "pkgrev-open-provider",
        &[("build.omg", PACKAGE_BUILD), ("main.omg", source)],
    );
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    for (declaration, private) in [
        ("public trait Read", "trait Read"),
        ("public domain", "domain"),
    ] {
        let hidden = source.replace(declaration, private);
        let negative = project::stage(
            "pkgrev-private-binder",
            &[("build.omg", PACKAGE_BUILD), ("main.omg", &hidden)],
        );
        let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
        assert!(!accepted, "leaked {private}: {diagnostic}");
    }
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

    // Negative twin: a public generic machine cannot expose a private declaration in its signature.
    let negative = project::stage(
        "pkgrev-public-generic-machine-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"data PrivateToken {
    value: u64;
}
public machine leak<Value>(value: Value) -> PrivateToken {
    PrivateToken { value: 1u64 }
}"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public generic machine exposing private type must fail closed"
    );
    assert!(
        diagnostic.contains("private declaration") || diagnostic.contains("package review"),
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
    machine allow() -> bool8;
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

#[test]
fn retains_builtin_atomic_constructor_with_const_domain_and_refuses_private_leakage() {
    let positive = project::stage(
        "pkgrev-builtin-atomic-const-domain-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"public domain u32::Small requires self <= 100;
domain<const Bound: u32> u32::AtMost<Bound> requires self <= Bound;
public machine swap_small(level: @Atomic<u32 in Small>, next: u32 in Small) -> u32 {
    let previous: u32 in Small = level.swap(next, NoOrdering);
    previous as -Small
}
machine swap_level(level: @Atomic<u32 in AtMost<100>>, next: u32 in AtMost<100>) -> u32 {
    let previous: u32 in AtMost<100> = level.swap(next, NoOrdering);
    previous as -AtMost<100>
}"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: a public signature cannot expose a private domain inside Atomic<...>.
    let negative = project::stage(
        "pkgrev-builtin-atomic-const-domain-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"domain u32::SecretSmall requires self <= 100;
public machine leak_level(level: @Atomic<u32 in SecretSmall>) -> u32 {
    level.load(NoOrdering) as -SecretSmall
}"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public signature exposing private domain inside Atomic must fail closed"
    );
    assert!(
        diagnostic.contains("private declaration") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_named_mathematical_predicate_calls_and_refuses_private_callee_in_public_contract() {
    let positive = project::stage(
        "pkgrev-math-predicate-call-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"use {omega}/language/core/proof/foundation.omg as proof;
let terminal_relation<T, const Limit: u32>(value: T): |proof|::Strict<0> =
    Limit == 7;
let terminal_relation_alias<T, const Limit: u32>(value: T): |proof|::Strict<0> =
    terminal_relation::<T, Limit>(value);

machine forwarded() -> i32
requires terminal_relation_alias::<i32, 7>(7i32)
ensures terminal_relation_alias::<i32, 7>(7i32)
{
    7i32
}"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: a public machine contract cannot reference a private mathematical predicate.
    let negative = project::stage(
        "pkgrev-math-predicate-call-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"use {omega}/language/core/proof/foundation.omg as proof;
let secret_relation<T, const Limit: u32>(value: T): |proof|::Strict<0> =
    Limit == 7;

public machine leaked() -> i32
requires secret_relation::<i32, 7>(7i32)
{
    7i32
}"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public contract referencing private mathematical predicate must fail closed"
    );
    assert!(
        diagnostic.contains("the checked named target of a contract call")
            || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_match_contracts_struct_consts_and_overloaded_domains_and_refuses_private_match_variant()
{
    let positive = project::stage(
        "pkgrev-match-const-overloaded-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"use {omega}/language/core/collections/byte_observation.omg as bytes;

public data Pair {
    first: u64;
    second: u64;
}

public const MAX_PAIR: Pair = Pair {
    first: 1u64,
    second: 2u64,
};

public data Counter {
    value: AtomicU64;
}

public data Outcome {
    case Ready(value: u64);
    case Empty(code: u64);
}

public machine wrap<T>(input: u64) -> Outcome
ensures match result {
    Outcome::Ready { value as v } -> v == input,
    Outcome::Empty { code as c } -> c == 0u64
}
{
    Outcome::Ready { value: input }
}

domain [u8; 4]::Ascii requires |bytes|::ascii_only(@self[..]);
domain [u8]::Ascii requires |bytes|::ascii_only(@self[..]);

machine check_ascii(buffer: @mutable [u8; 4] in Ascii, input: @[u8] in Ascii) -> u64
requires input.length <= 4
ensures buffer in Ascii
{
    input.length
}
"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: a public machine's match contract cannot name a private variant owner.
    let negative = project::stage(
        "pkgrev-match-const-overloaded-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"data SecretOutcome {
    case Hidden(value: u64);
}

public machine leaked<T>(input: u64) -> SecretOutcome
ensures match result {
    SecretOutcome::Hidden { value as v } -> v == input
}
{
    SecretOutcome::Hidden { value: input }
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public match contract naming a private data declaration must fail closed"
    );
    assert!(
        diagnostic.contains("private declaration `SecretOutcome`")
            || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_native_calling_plan_with_requirement_lifetime_parameters() {
    let build = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "lifetime_native_plan" };
    Build::bind_native::<|app|::Memory::fill>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "libc.so.6",
                symbol: "memset",
                version: "GLIBC_2.2.5",
            },
        },
    );
}
"#;
    let positive = project::stage(
        "pkgrev-native-lifetime-plan-pos",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"public data Cell {
    value: u64;
}

public boundary trait Memory {
    machine fill<'source>(value: @'source mutable Cell, byte: i32, count: u64) -> @'source mutable Cell
    reaches none
    requires count == 8;
}

public machine touch(cell: @mutable Cell) -> u64 reaches Memory {
    let updated: @mutable Cell = Memory::fill(cell, 0, 8);
    updated.value
}
"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
        "--dangerously-accept-all",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");
    let lock = std::fs::read_to_string(positive.path().join("omega.lock")).unwrap();
    assert!(
        lock.contains("field requirement_lifetime_parameter_count {\n          u32 1")
            || lock.contains("field requirement_lifetime_parameter_count {\n            u32 1"),
        "expected retained requirement_lifetime_parameter_count in lock:\n{lock}"
    );
}

#[test]
fn retains_nested_invariants_memberships_erased_and_contract_calls() {
    let positive = project::stage(
        "pkgrev-contracts-45-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Cell [copy] { value: i32; }
public data Counter [copy] requires self.cell.value <= 60 && peer <= 60 {
    cell: Cell;
    peer: i32;
}

public data Player [copy] { health: i32; }
public domain Player::Alive requires self.health > 0;
public domain Player::Alive::Ready;

data Holder { player: Player; }
machine observe_holder(holder: @Holder) -> i32
requires holder.player in Player::Alive
{
    holder.player.health
}

public data Slot [copy] { case Absent; case Present(value: u64); }
public machine read_present(slot: Slot) -> u64
requires slot in Slot::Present
{
    slot.value
}

data Payload [copy] { value: u64; }
data Word {}
domain<T> Payload::Tagged<T>;
machine keep_tagged(payload: Payload in Tagged<Word>) -> Payload in Tagged<Word>
requires payload in Tagged<Word>
ensures result in Tagged<Word>
{
    payload
}

machine keep_erased(witness [erased]: @i32)
requires $witness == 7
{}

data ResultByte [copy] { case Ok(value: u8); case Err; }
machine encode_byte(source: u8) -> ResultByte {
    ResultByte::Ok { value: source ^ 1u8 }
}

public data Reader = machine(value: @u64) -> u64 reaches none;
public machine forward<const Read: Reader>(first: @u64) -> u64
ensures Read::ensures(first, result)
reaches none
{
    Read(first)
}

public data Rep [copy] { value: i32; }
public machine id_reflexive(value: Rep)
ensures |proof|::Identity::<Rep>(value, value)
{}
"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
    ];
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: a public contract naming a private type in `|proof|::Identity` must fail closed.
    let negative = project::stage(
        "pkgrev-contracts-45-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"use {omega}/language/core/proof/foundation.omg as proof;

data SecretRep [copy] { value: i32; }
public machine leak_identity(value: SecretRep)
ensures |proof|::Identity::<SecretRep>(value, value)
{}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public contract naming a private declaration in proof::Identity must fail closed"
    );
    assert!(
        diagnostic.contains("private") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_trait_const_params_closed_indirect_calls_evaluated_consts_and_qualified_native_results_while_refusing_unbound_public_callables()
 {
    let positive = project::stage(
        "pkgrev-prov-traits-indirect-consts-pos",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "pkgrev_prov_pos" };
    Build::select_provider::<|app|::Runner, |app|::CallingRunner>(builder, linux_x86_64);
    Build::bind_native::<|app|::TaggedFactory::make>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::ElfVersioned {
                object: "libc.so.6",
                symbol: "inet_makeaddr",
                version: "GLIBC_2.2.5",
            },
        },
    );
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public const BASE_WIDTH: u16 = 16;
public const SCALED_WIDTH: i32 = (BASE_WIDTH as i32) * 4;
public const MIN_OFFSET: i32 = - SCALED_WIDTH;

public const ZERO: i32 = 0;
public trait Reader<const Limit: i32> {
    machine read(value: i32) -> i32 crashes? Trap value < Limit;
}
Provider<const Bound: i32> satisfies Reader<Bound> {
    machine read(value: i32) -> i32 { value }
}
public machine safe_read<const Implementation: Reader<ZERO>>(value: i32) -> i32
requires value >= 0
{
    Implementation::read(value)
}

data Handler = machine(x: u32) -> u32 requires x < 100 reaches none;
boundary trait Runner {
    machine run(f: Handler, x: u32) -> u32 requires x < 100 reaches none invokes f;
}
CallingRunner satisfies Runner {
    machine run(f: Handler, x: u32) -> u32 requires x < 100 invokes f { invoke f(x) }
}
machine bump(x: u32) -> u32 requires x < 100 { x + 1 }
machine invoke_local(step: Handler, x: u32) -> u32 requires x < 100 { invoke step(x) }
machine driver() -> u32 reaches Runner invokes Runner {
    let first: u32 = Runner::run(bump, 41);
    let _second: u32 = invoke_local(bump, 10);
    first
}

public data TagWord [copy] { raw: u32; }
public domain TagWord::Tagged access |layout|::IssuedBy<|reflect|::callable(tag_word)>;
public machine tag_word(word: TagWord) -> TagWord in Tagged { word as +TagWord::Tagged }
public boundary trait TaggedFactory {
    machine make(network: u32, host: u32) -> TagWord in Tagged reaches none;
}
"#,
            ),
        ],
    );
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
    ];
    let output = project::omega(positive.path(), &update);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stdout.contains("checked 1 source packages"),
        "expected package review to succeed\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    // Negative twin: a public machine invoking an unbound runtime callable parameter must fail closed.
    let negative = project::stage(
        "pkgrev-prov-unbound-public-callable-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"data OpenStep = machine(x: u32) -> u32 reaches none;
public machine open_invoke(step: OpenStep, x: u32) -> u32 {
    invoke step(x)
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public machine invoking an unbound callable parameter must fail closed"
    );
    assert!(
        diagnostic.contains("boundary and indirect calls") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_unused_generic_native_binding_on_mixed_private_boundary_trait() {
    let build = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "mixed_generic_native" };
    Build::bind_native::<|app|::MixedNativeIo::get_id>(
        builder,
        macos_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::MachODylibSymbol {
                install_name: "/usr/lib/libSystem.B.dylib",
                symbol: "_getpid",
            },
        },
    );
    Build::bind_native::<|app|::MixedNativeIo::send_bytes>(
        builder,
        macos_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::MachODylibSymbol {
                install_name: "/usr/lib/libobjc.A.dylib",
                symbol: "_objc_msgSend",
            },
        },
    );
}
"#;
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "macos_x86_64",
        "--dangerously-accept-all",
    ];
    let positive = project::stage(
        "pkgrev-mixed-generic-native-pos",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"boundary trait MixedNativeIo {
    machine get_id() -> i32
    reaches none;
    machine send_bytes<const Count: u64>(text: @[u8; Count]) -> u64
    requires Count > 0
    reaches none;
}

public machine answer() -> u64 reaches none {
    42
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");
    let lock = std::fs::read_to_string(positive.path().join("omega.lock")).unwrap();
    assert!(
        lock.contains("MixedNativeIo::send_bytes") && lock.contains("Count"),
        "expected retained unused generic native binding in lock:\n{lock}"
    );
    assert!(
        lock.contains("MixedNativeIo::get_id"),
        "expected retained concrete native binding in lock:\n{lock}"
    );

    let negative = project::stage(
        "pkgrev-mixed-generic-native-neg",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"boundary trait MixedNativeIo {
    machine get_id() -> i32
    reaches none;
    machine send_bytes<const Count: u64>(text: @[u8; Count]) -> u64
    requires Count > 0;
}

public machine answer() -> u64 reaches none {
    42
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "unused generic native binding without a closed reach limit must fail closed"
    );
    assert!(
        diagnostic.contains("reach") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_multiple_specializations_of_generic_native_binding() {
    let build = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "multi_spec_generic_native" };
    Build::bind_native::<|app|::MultiSpecNativeIo::utf8>(
        builder,
        windows_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::PeByName {
                library: "kernel32.dll",
                export: "WideCharToMultiByte",
            },
        },
    );
}
"#;
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
        "--dangerously-accept-all",
    ];
    let positive = project::stage(
        "pkgrev-multi-spec-generic-native-pos",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"boundary trait MultiSpecNativeIo {
    machine utf8<const Units: u64, const Bytes: u64>(
        source: @[u16; Units],
        output: @mutable [u8; Bytes],
    ) -> i32
    requires Units > 0 && Bytes > 0
    reaches none;
}

public machine encode_pair() -> i32 reaches none {
    mutable small_in: [u16; 16];
    mutable small_out: [u8; 48];
    let first: i32 = MultiSpecNativeIo::utf8::<16, 48>(@small_in, @mutable small_out);
    mutable large_in: [u16; 64];
    mutable large_out: [u8; 192];
    let second: i32 = MultiSpecNativeIo::utf8::<64, 192>(@large_in, @mutable large_out);
    transition first == 0 {
        true -> (second),
        false -> (first),
    }
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");
    let lock = std::fs::read_to_string(positive.path().join("omega.lock")).unwrap();
    assert!(
        lock.contains("MultiSpecNativeIo::utf8")
            && lock.contains("16")
            && lock.contains("48")
            && lock.contains("64")
            && lock.contains("192"),
        "expected both concrete specializations in lock:\n{lock}"
    );

    let negative = project::stage(
        "pkgrev-multi-spec-generic-native-neg",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"boundary trait MultiSpecNativeIo {
    machine utf8<const Units: u64, const Bytes: u64>(
        source: @[u16; Units],
        output: @mutable [u8; Bytes],
    ) -> i32
    requires Units > 0 && Bytes > 0;
}

public machine encode_pair() -> i32 reaches none {
    mutable small_in: [u16; 16];
    mutable small_out: [u8; 48];
    let first: i32 = MultiSpecNativeIo::utf8::<16, 48>(@small_in, @mutable small_out);
    mutable large_in: [u16; 64];
    mutable large_out: [u8; 192];
    let second: i32 = MultiSpecNativeIo::utf8::<64, 192>(@large_in, @mutable large_out);
    transition first == 0 {
        true -> (second),
        false -> (first),
    }
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "specialized generic native binding without a closed reach limit must fail closed"
    );
    assert!(
        diagnostic.contains("reach") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_data_invariants_zero_input_borrows_and_integer_extent_expressions() {
    let build = r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "pkgrev_invariants_borrows_extents" };
}
"#;
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
        "--dangerously-accept-all",
    ];
    let positive = project::stage(
        "pkgrev-top24-core-pos",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"public const COLS: u16 = 4;
public const TILE: i32 = 8;
public const WIDTH: i32 = (COLS as i32) * TILE;

public data Bounded [copy]
requires value >= 0 && value < WIDTH {
    value: i32;
}

public data Matrix<const Rows: u64, const Columns: u64> [copy]
requires Rows >= 1 && Rows <= 4 && Columns >= 1 && Columns <= 4 {
    values: [f64; Rows * Columns];
}

public data Padded<const Count: u64> = [u8; Count + 1u64];

public machine static_label() -> @[u8] {
    "ok"
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");
    let lock = std::fs::read_to_string(positive.path().join("omega.lock")).unwrap();
    assert!(
        lock.contains("acceptance_schema"),
        "expected retained acceptance baseline in lock:\n{lock}"
    );

    // Negative twin 1: ambiguous returned borrow with two elided input lifetimes must fail closed.
    let negative_borrow = project::stage(
        "pkgrev-top24-ambiguous-borrow-neg",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"public machine pick(first: @u64, second: @u64) -> @u64 {
    first
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative_borrow.path(), &update));
    assert!(
        !accepted,
        "ambiguous returned borrow with multiple input lifetimes must fail closed"
    );
    assert!(
        diagnostic.contains("lifetime") || diagnostic.contains("package review"),
        "{diagnostic}"
    );

    // Negative twin 2: boolean comparison in fixed-array extent must fail closed.
    let negative_extent = project::stage(
        "pkgrev-top24-bool-extent-neg",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"public data BadExtent<const Count: u64> = [u8; Count == 1u64];
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative_extent.path(), &update));
    assert!(!accepted, "boolean array extent must fail closed");
    assert!(
        diagnostic.contains("extent")
            || diagnostic.contains("bool")
            || diagnostic.contains("integer"),
        "{diagnostic}"
    );
}

#[test]
fn retains_public_erased_content_projection_and_overloaded_domains() {
    let build = r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "pkgrev_erased_and_domains" };
}
"#;
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "linux_x86_64",
        "--dangerously-accept-all",
    ];
    let positive = project::stage(
        "pkgrev-top24-erased-domains-pos",
        &[
            ("build.omg", build),
            (
                "main.omg",
                r#"use {omega}/language/core/memory/measure.omg;
use {omega}/language/core/math/nat.omg;
use {omega}/language/core/collections/byte_observation.omg;

public data ByteUnit {}
public data Region [copy] { length: u64; }
public domain Region::Owned;

public machine Owned::content(region: @Region) -> |measure|::Quantity<ByteUnit>
satisfies |measure|::Measure<Region, |measure|::Quantity<ByteUnit>>::project {
    |measure|::Quantity { magnitude: embed(region.length) as |nat|::Nat }
}

public domain [u8; 8]::Ascii requires |byte_observation|::ascii_only(@self[..]);
public domain [u8; 16]::Ascii requires |byte_observation|::ascii_only(@self[..]);
public domain [u8]::Ascii requires |byte_observation|::ascii_only(@self[..]);

machine keep_ascii(buffer: @mutable [u8; 8] in Ascii)
ensures buffer in Ascii {
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    // Negative twin: private generic conformance in a public trait parent must fail closed.
    let negative_private_policy = project::stage(
        "pkgrev-top24-private-generic-policy-neg",
        &[
            (
                "build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "pkgrev_private_policy_neg" };
    let _sys: DependencyRegistration = Build::dependency(plan, |dependency|::from_source(Source::Bundled { name: "system" }));
}
"#,
            ),
            (
                "main.omg",
                r#"use {system}/calling/calling.omg;
public data Box<Element> { value: Element; }
PrivatePolicy<Element, const Width: u64> satisfies |calling|::CallingPolicy {
    machine plan(signature: |calling|::BoundarySignature) -> |calling|::BoundaryPlanResult {
        |calling|::BoundaryPlanResult::Rejected {
            reason: |calling|::CallingPolicyRejection { reason: "private" as + |calling|::Utf8 },
        }
    }
}
public boundary trait PublicEntry: |calling|::Calling<PrivatePolicy<Box<u64>, 8>> {
    machine value() -> u64 reaches none;
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) =
        project::status(&project::omega(negative_private_policy.path(), &update));
    assert!(
        !accepted,
        "private generic conformance in a public trait parent must fail closed"
    );
    assert!(
        diagnostic.contains("private") || diagnostic.contains("package review"),
        "{diagnostic}"
    );
}

#[test]
fn retains_outcome_contracts_cross_width_comparisons_and_domain_aliases() {
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "macos_x86_64",
        "--dangerously-accept-all",
    ];
    let positive = project::stage(
        "pkgrev-tail-contracts-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"public data Outcome [copy] { case Ok; case Err; }
public data Item [copy] { code: u64; }
public data Pair [copy] { items: [Item; 2]; }
data Counter [copy] { value: u32; }
data StepFn<S> = machine(state: @mutable S) -> u32 reaches none;
data Stepper<'a, some S> {
    state: @'a mutable S;
    step: StepFn<S>;
}
machine read_counter(c: @mutable Counter) -> u32 { c.value }
machine invoke_stepper(stepper: @mutable Stepper) -> u32 { invoke stepper.step(stepper.state) }


public machine pick(value: u32) -> Outcome
ensures Outcome::Ok -> { value >= 5 }
{
    transition value >= 5 {
        true -> Outcome::Ok,
        false -> Outcome::Err,
    }
}

public machine read_slice(values: @[u64], position: i32) -> u64
requires 0 <= position && position < values.length
{
    values[position]
}

public machine make_pair(code: u64) -> Pair
ensures result.items[0].code == 7 && result.items[1].code == code
{
    Pair { items: [Item { code: 7 }, Item { code: code }] }
}

public domain f64::TravelTime;
machine overloaded(value: f64) -> f64 { value }
machine overloaded(value: f64) -> f64 in TravelTime { value as +TravelTime }

public machine observe(value: f64) -> f64 in TravelTime {
    mutable c: Counter = Counter { value: 42 };
    mutable s: Stepper = Stepper { state: @mutable c, step: read_counter };
    let _step: u32 = invoke_stepper(@mutable s);
    let first: f64 = overloaded(value);
    overloaded(first)
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");
    let lock = std::fs::read_to_string(positive.path().join("omega.lock")).unwrap();
    assert!(
        lock.contains("omega-policy-decisions") && lock.contains("decisions 0"),
        "expected clean accepted package review lock:\n{lock}"
    );

    let negative = project::stage(
        "pkgrev-tail-contracts-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"public data Outcome [copy] { case Ok; case Err; }
public machine bad_pick(value: u32) -> Outcome
ensures Outcome::Ok -> { value >= 5 }
{
    Outcome::Ok
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "unproved outcome-specific contract must fail closed"
    );
    assert!(!diagnostic.is_empty(), "expected refusal diagnostic");
}

#[test]
fn retains_public_math_defs_erased_proofs_and_inherited_trait_requires() {
    let update = [
        "packages",
        "update",
        "--target",
        "macos_x86_64",
        "--dangerously-accept-all",
    ];
    let positive = project::stage(
        "pkgrev-final5-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "math_defs.omg",
                r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;

public let SameNat(left: |nat|::Nat, right: |nat|::Nat): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(left, right);

public machine imported_proof(value: |nat|::Nat)
ensures SameNat(value, value)
{
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/math/nat.omg;
use math_defs.omg as defs;

public trait CheckedSink {
    machine write_tag(tag: [u8; 4]) -> u8
    requires tag[3] == 0;
}

public LocalSink satisfies CheckedSink {
    machine write_tag(tag: [u8; 4]) -> u8 {
        tag[0]
    }
}

public machine reflect_u32(value: u32) -> u32
ensures |defs|::SameNat(embed(value) as |nat|::Nat, embed(result) as |nat|::Nat)
{
    value
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");
    let lock = std::fs::read_to_string(positive.path().join("omega.lock")).unwrap();
    assert!(
        lock.contains("omega-policy-decisions") && lock.contains("decisions 0"),
        "expected clean accepted package review lock:\n{lock}"
    );

    let negative = project::stage(
        "pkgrev-final5-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"use {omega}/language/core/proof/foundation.omg as proof;

data PrivateCarrier { value: u64; }

public let LeaksPrivate(item: PrivateCarrier): |proof|::Type<0> =
    |proof|::Identity::<PrivateCarrier>(item, item);

public machine entry(value: u64) -> u64 { value }
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public mathematical definition referencing private type must fail closed"
    );
    assert!(
        diagnostic.contains("private declaration"),
        "expected private declaration refusal, got:\n{diagnostic}"
    );
}

#[test]
fn retains_boolean_predicate_equality_and_rejects_private_nested_predicates() {
    let update = [
        "packages",
        "update",
        "--offline",
        "--target",
        "windows_x86_64",
    ];
    let positive = project::stage(
        "pkgrev-bool-eq-pos",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"machine private_address_fits_u32(raw_address: u64) -> bool8
    ensures result == (raw_address != 0u64 && raw_address <= 4294967295u64)
{
    raw_address != 0u64 && raw_address <= 4294967295u64
}

public machine address_fits_u32(raw_address: u64) -> bool8
    ensures result == (raw_address != 0u64 && raw_address <= 4294967295u64)
{
    private_address_fits_u32(raw_address)
}

public machine is_nonzero(raw_address: u64) -> bool8
    ensures result == !(raw_address == 0u64)
{
    let outcome: bool8 = match raw_address == 0u64 {
        true -> false,
        false -> true,
    };
    outcome
}

public machine differs_from_zero(raw_address: u64) -> bool8
    ensures result != (raw_address == 0u64)
{
    let outcome: bool8 = match raw_address == 0u64 {
        true -> false,
        false -> true,
    };
    outcome
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(positive.path(), &update));
    assert!(accepted, "{diagnostic}");

    let negative = project::stage(
        "pkgrev-bool-eq-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"machine private_in_range(raw_address: u64) -> bool8 {
    raw_address <= 4294967295u64
}

public machine leaks_private_predicate(raw_address: u64, flag: bool8) -> bool8
    requires flag == (raw_address != 0u64 && private_in_range(raw_address))
{
    flag
}
"#,
            ),
        ],
    );
    let (accepted, diagnostic) = project::status(&project::omega(negative.path(), &update));
    assert!(
        !accepted,
        "public boolean equality contract referencing private machine must fail closed"
    );
    assert!(
        diagnostic.contains("package review cannot retain"),
        "expected package review refusal, got:\n{diagnostic}"
    );
}
