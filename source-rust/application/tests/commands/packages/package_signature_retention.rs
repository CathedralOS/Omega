//! Positive and negative twins for package review retention across trait requirement
//! signatures, generic type aliases, and richer member type applications.
use super::{assert_staged_update_refused, assert_staged_update_succeeds, project};

const PACKAGE_BUILD: &str = r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "retention_pkg" };
}"#;

const UPDATE_WINDOWS: &[&str] = &[
    "packages",
    "update",
    "--offline",
    "--target",
    "windows_x86_64",
];
const UPDATE_WINDOWS_ACCEPT_ALL: &[&str] = &[
    "packages",
    "update",
    "--offline",
    "--target",
    "windows_x86_64",
    "--dangerously-accept-all",
];
const UPDATE_LINUX: &[&str] = &[
    "packages",
    "update",
    "--offline",
    "--target",
    "linux_x86_64",
];
const UPDATE_LINUX_ACCEPT_ALL: &[&str] = &[
    "packages",
    "update",
    "--offline",
    "--target",
    "linux_x86_64",
    "--dangerously-accept-all",
];
const UPDATE_MACOS_ACCEPT_ALL: &[&str] = &[
    "packages",
    "update",
    "--offline",
    "--target",
    "macos_x86_64",
    "--dangerously-accept-all",
];

fn assert_retention_twin(
    prefix_stem: &str,
    update_arguments: &[&str],
    positive_main: &str,
    negative_main: &str,
    refusal_context: &str,
    expected_any_fragments: &[&str],
) {
    let _positive = assert_staged_update_succeeds(
        &format!("{prefix_stem}-pos"),
        &[("build.omg", PACKAGE_BUILD), ("main.omg", positive_main)],
        update_arguments,
    );
    assert_staged_update_refused(
        &format!("{prefix_stem}-neg"),
        &[("build.omg", PACKAGE_BUILD), ("main.omg", negative_main)],
        update_arguments,
        refusal_context,
        expected_any_fragments,
    );
}

#[test]
fn retains_generic_trait_requirements_and_rejects_private_service_reach_leak() {
    assert_retention_twin(
        "pkgrev-trait-req",
        UPDATE_WINDOWS,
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
        r#"boundary trait PrivateConsole {
    machine write() reaches PrivateConsole;
}
public boundary trait Logger {
    machine log() reaches <= PrivateConsole;
}"#,
        "private service reach in public trait must fail closed",
        &["private service", "package review"],
    );
}

#[test]
fn retains_generic_type_parameter_aliases_and_rejects_private_alias_target_leak() {
    assert_retention_twin(
        "pkgrev-alias-type-param",
        UPDATE_WINDOWS,
        r#"public data Choice<T [copy]> [copy] {
    case Some(value: T);
    case Empty;
}
public data Chosen<T [copy]> = Choice<T>;"#,
        r#"data HiddenChoice<T [copy]> [copy] {
    case Some(value: T);
    case Empty;
}
public data Leaked<T [copy]> = HiddenChoice<T>;"#,
        "public alias leaking private generic target must fail closed",
        &["private declaration", "package review"],
    );
}

#[test]
fn retains_richer_member_types_and_rejects_invalid_contract_twin() {
    assert_retention_twin(
        "pkgrev-member-types",
        UPDATE_WINDOWS,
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
        r#"boundary trait Bytes {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T reaches none requires Count > 0;
}
SelectedBytes satisfies Bytes {
    machine last<const Count: u64, T [copy]>(bytes: @[T; Count]) -> T requires Count > 0 { bytes[Count - 1] }
}
machine bad(bytes: @[u8; 0]) -> u8 reaches Bytes {
    Bytes::last::<0u64>(bytes)
}"#,
        "violating retained const bound must fail",
        &["requires", "failed"],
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
    assert_retention_twin(
        "pkgrev-public-generic-machine",
        UPDATE_WINDOWS,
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
        r#"data PrivateToken {
    value: u64;
}
public machine leak<Value>(value: Value) -> PrivateToken {
    PrivateToken { value: 1u64 }
}"#,
        "public generic machine exposing private type must fail closed",
        &["private declaration", "package review"],
    );
}

#[test]
fn retains_byte_sequence_domain_predicates_lifetime_data_and_const_traits() {
    assert_retention_twin(
        "pkgrev-domain-bytes-lifetime-data",
        UPDATE_WINDOWS,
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
        r#"data Secret {
    value: u64;
}
public data Leaked<'reason> {
    hidden: @'reason Secret;
}"#,
        "lifetime-generic public data exposing private type must fail closed",
        &["private declaration", "package review"],
    );
}

#[test]
fn retains_builtin_atomic_constructor_with_const_domain_and_refuses_private_leakage() {
    assert_retention_twin(
        "pkgrev-builtin-atomic-const-domain",
        UPDATE_LINUX,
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
        r#"domain u32::SecretSmall requires self <= 100;
public machine leak_level(level: @Atomic<u32 in SecretSmall>) -> u32 {
    level.load(NoOrdering) as -SecretSmall
}"#,
        "public signature exposing private domain inside Atomic must fail closed",
        &["private declaration", "package review"],
    );
}

#[test]
fn retains_named_mathematical_predicate_calls_and_refuses_private_callee_in_public_contract() {
    assert_retention_twin(
        "pkgrev-math-predicate-call",
        UPDATE_LINUX,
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
        r#"use {omega}/language/core/proof/foundation.omg as proof;
let secret_relation<T, const Limit: u32>(value: T): |proof|::Strict<0> =
    Limit == 7;

public machine leaked() -> i32
requires secret_relation::<i32, 7>(7i32)
{
    7i32
}"#,
        "public contract referencing private mathematical predicate must fail closed",
        &[
            "the checked named target of a contract call",
            "package review",
        ],
    );
}

#[test]
fn retains_match_contracts_struct_consts_and_overloaded_domains_and_refuses_private_match_variant()
{
    assert_retention_twin(
        "pkgrev-match-const-overloaded",
        UPDATE_LINUX,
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
        "public match contract naming a private data declaration must fail closed",
        &["private declaration `SecretOutcome`", "package review"],
    );
}

#[test]
fn retains_native_calling_plan_with_requirement_lifetime_parameters() {
    let build_manifest = r#"use main.omg as app;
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
    let positive_directory = assert_staged_update_succeeds(
        "pkgrev-native-lifetime-plan-pos",
        &[
            ("build.omg", build_manifest),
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
        UPDATE_LINUX_ACCEPT_ALL,
    );
    let lock_text = std::fs::read_to_string(positive_directory.path().join("omega.lock")).unwrap();
    assert!(
        lock_text.contains("field requirement_lifetime_parameter_count {\n          u32 1")
            || lock_text
                .contains("field requirement_lifetime_parameter_count {\n            u32 1"),
        "expected retained requirement_lifetime_parameter_count in lock:\n{lock_text}"
    );
}

#[test]
fn retains_nested_invariants_memberships_erased_and_contract_calls() {
    assert_retention_twin(
        "pkgrev-contracts-45",
        UPDATE_LINUX,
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
requires payload in Tagged::<Word>
ensures result in Tagged::<Word>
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
        r#"use {omega}/language/core/proof/foundation.omg as proof;

data SecretRep [copy] { value: i32; }
public machine leak_identity(value: SecretRep)
ensures |proof|::Identity::<SecretRep>(value, value)
{}
"#,
        "public contract naming a private declaration in proof::Identity must fail closed",
        &["private", "package review"],
    );
}

#[test]
fn retains_trait_const_params_closed_indirect_calls_evaluated_consts_and_qualified_native_results_while_refusing_unbound_public_callables()
 {
    let positive_directory = project::stage(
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
    let output = project::omega(positive_directory.path(), UPDATE_LINUX);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stdout.contains("checked 1 source packages"),
        "expected package review to succeed\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    // Negative twin: a public machine invoking an unbound runtime callable parameter must fail closed.
    assert_staged_update_refused(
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
        UPDATE_LINUX,
        "public machine invoking an unbound callable parameter must fail closed",
        &["boundary and indirect calls", "package review"],
    );
}

#[test]
fn retains_unused_generic_native_binding_on_mixed_private_boundary_trait() {
    let build_manifest = r#"use main.omg as app;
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
    let positive_main = r#"boundary trait MixedNativeIo {
    machine get_id() -> i32
    reaches none;
    machine send_bytes<const Count: u64>(text: @[u8; Count]) -> u64
    requires Count > 0
    reaches none;
}

public machine answer() -> u64 reaches none {
    42
}
"#;
    let positive_directory = assert_staged_update_succeeds(
        "pkgrev-mixed-generic-native-pos",
        &[("build.omg", build_manifest), ("main.omg", positive_main)],
        UPDATE_MACOS_ACCEPT_ALL,
    );
    let lock_text = std::fs::read_to_string(positive_directory.path().join("omega.lock")).unwrap();
    assert!(
        lock_text.contains("MixedNativeIo::send_bytes") && lock_text.contains("Count"),
        "expected retained unused generic native binding in lock:\n{lock_text}"
    );
    assert!(
        lock_text.contains("MixedNativeIo::get_id"),
        "expected retained concrete native binding in lock:\n{lock_text}"
    );

    let negative_main = positive_main.replace(
        "requires Count > 0\n    reaches none;",
        "requires Count > 0;",
    );
    assert_staged_update_refused(
        "pkgrev-mixed-generic-native-neg",
        &[("build.omg", build_manifest), ("main.omg", &negative_main)],
        UPDATE_MACOS_ACCEPT_ALL,
        "unused generic native binding without a closed reach limit must fail closed",
        &["reach", "package review"],
    );
}

#[test]
fn retains_multiple_specializations_of_generic_native_binding() {
    let build_manifest = r#"use main.omg as app;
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
    let positive_main = r#"boundary trait MultiSpecNativeIo {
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
"#;
    let positive_directory = assert_staged_update_succeeds(
        "pkgrev-multi-spec-generic-native-pos",
        &[("build.omg", build_manifest), ("main.omg", positive_main)],
        UPDATE_WINDOWS_ACCEPT_ALL,
    );
    let lock_text = std::fs::read_to_string(positive_directory.path().join("omega.lock")).unwrap();
    assert!(
        lock_text.contains("MultiSpecNativeIo::utf8")
            && lock_text.contains("16")
            && lock_text.contains("48")
            && lock_text.contains("64")
            && lock_text.contains("192"),
        "expected both concrete specializations in lock:\n{lock_text}"
    );

    let negative_main = positive_main.replace(
        "requires Units > 0 && Bytes > 0\n    reaches none;",
        "requires Units > 0 && Bytes > 0;",
    );
    assert_staged_update_refused(
        "pkgrev-multi-spec-generic-native-neg",
        &[("build.omg", build_manifest), ("main.omg", &negative_main)],
        UPDATE_WINDOWS_ACCEPT_ALL,
        "specialized generic native binding without a closed reach limit must fail closed",
        &["reach", "package review"],
    );
}

#[test]
fn retains_data_invariants_zero_input_borrows_and_integer_extent_expressions() {
    let build_manifest = super::package_manifest("pkgrev_invariants_borrows_extents");
    let positive_directory = assert_staged_update_succeeds(
        "pkgrev-top24-core-pos",
        &[
            ("build.omg", &build_manifest),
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
        UPDATE_LINUX_ACCEPT_ALL,
    );
    let lock_text = std::fs::read_to_string(positive_directory.path().join("omega.lock")).unwrap();
    assert!(
        lock_text.contains("acceptance_schema"),
        "expected retained acceptance baseline in lock:\n{lock_text}"
    );

    // Negative twin 1: ambiguous returned borrow with two elided input lifetimes must fail closed.
    assert_staged_update_refused(
        "pkgrev-top24-ambiguous-borrow-neg",
        &[
            ("build.omg", &build_manifest),
            (
                "main.omg",
                "public machine pick(first: @u64, second: @u64) -> @u64 {\n    first\n}\n",
            ),
        ],
        UPDATE_LINUX_ACCEPT_ALL,
        "ambiguous returned borrow with multiple input lifetimes must fail closed",
        &["lifetime", "package review"],
    );

    // Negative twin 2: boolean comparison in fixed-array extent must fail closed.
    assert_staged_update_refused(
        "pkgrev-top24-bool-extent-neg",
        &[
            ("build.omg", &build_manifest),
            (
                "main.omg",
                "public data BadExtent<const Count: u64> = [u8; Count == 1u64];\n",
            ),
        ],
        UPDATE_LINUX_ACCEPT_ALL,
        "boolean array extent must fail closed",
        &["extent", "bool", "integer"],
    );
}

#[test]
fn retains_public_erased_content_projection_and_overloaded_domains() {
    let build_manifest = super::package_manifest("pkgrev_erased_and_domains");
    let _positive_directory = assert_staged_update_succeeds(
        "pkgrev-top24-erased-domains-pos",
        &[
            ("build.omg", &build_manifest),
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
        UPDATE_LINUX_ACCEPT_ALL,
    );

    // Negative twin: private generic conformance in a public trait parent must fail closed.
    assert_staged_update_refused(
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
        UPDATE_LINUX_ACCEPT_ALL,
        "private generic conformance in a public trait parent must fail closed",
        &["private", "package review"],
    );
}

#[test]
fn retains_outcome_contracts_cross_width_comparisons_and_domain_aliases() {
    let positive_directory = assert_staged_update_succeeds(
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
        UPDATE_MACOS_ACCEPT_ALL,
    );
    let lock_text = std::fs::read_to_string(positive_directory.path().join("omega.lock")).unwrap();
    assert!(
        lock_text.contains("omega-policy-decisions") && lock_text.contains("decisions 0"),
        "expected clean accepted package review lock:\n{lock_text}"
    );

    let diagnostic = assert_staged_update_refused(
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
        UPDATE_MACOS_ACCEPT_ALL,
        "unproved outcome-specific contract must fail closed",
        &[],
    );
    assert!(!diagnostic.is_empty(), "expected refusal diagnostic");
}

#[test]
fn retains_public_math_defs_erased_proofs_and_inherited_trait_requires() {
    let update_arguments = [
        "packages",
        "update",
        "--target",
        "macos_x86_64",
        "--dangerously-accept-all",
    ];
    let positive_directory = assert_staged_update_succeeds(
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
        &update_arguments,
    );
    let lock_text = std::fs::read_to_string(positive_directory.path().join("omega.lock")).unwrap();
    assert!(
        lock_text.contains("omega-policy-decisions") && lock_text.contains("decisions 0"),
        "expected clean accepted package review lock:\n{lock_text}"
    );

    assert_staged_update_refused(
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
        &update_arguments,
        "public mathematical definition referencing private type must fail closed",
        &["private declaration"],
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

#[test]
fn retains_unit_enum_case_const_generic_arguments_and_refuses_private_or_payload_cases() {
    assert_retention_twin(
        "pkgrev-unit-enum-const-arg",
        UPDATE_LINUX,
        r#"use {omega}/language/core/memory/region.omg;

public data Mode [copy] {
    case ReadOnly;
    case ReadWrite;
}

public data Tagged<Value, const AccessMode: Mode> {
    value: Value;
}

public data ClosedTagged = Tagged<u64, Mode::ReadWrite>;
public data OpenTagged<Value> = Tagged<Value, Mode::ReadOnly>;

public data Holder {
    read_only: Tagged<u64, Mode::ReadOnly>;
    read_write: ClosedTagged;
}

public data CoreModeCarrier<const AccessMode: |region|::Access> {
    tag: u64;
}

public data ReadWriteCoreCarrier = CoreModeCarrier<|region|::Access::ReadWrite>;

public machine combine(
    holder: Holder,
    open_value: OpenTagged<u64>,
    core_carrier: ReadWriteCoreCarrier
) -> u64 {
    holder.read_only.value ^ holder.read_write.value ^ open_value.value ^ core_carrier.tag
}
"#,
        r#"data HiddenMode [copy] {
    case Secret;
}

data PrivateCarrier<const AccessMode: HiddenMode> {
    value: u64;
}

public data LeakedCarrier = PrivateCarrier<HiddenMode::Secret>;
"#,
        "public type alias leaking private enum-case const generic argument must fail closed",
        &["private declaration", "package review", "exposes private"],
    );

    assert_staged_update_refused(
        "pkgrev-payload-enum-const-arg-neg",
        &[
            ("build.omg", PACKAGE_BUILD),
            (
                "main.omg",
                r#"public data PayloadMode [copy] {
    case WithTag(tag: u64);
}

public data Carrier<const AccessMode: PayloadMode> {
    value: u64;
}

public data BadCarrier = Carrier<PayloadMode::WithTag>;
"#,
            ),
        ],
        UPDATE_LINUX,
        "payload-carrying enum variant used as const generic argument must fail closed",
        &["package review", "const", "variant", "type", "error"],
    );
}
