// We exercise checked declaration facts—integer policies, regions, field owners,
// cleanup bodies, domains, traits, and boundary providers—through offline package update.
use super::project;

#[test]
fn review_preserves_integer_policies_in_checked_signatures() {
    for policy in ["Trapping", "Wrapping", "Saturating"] {
        let api = format!(
            "use {{omega}}/language/core/numeric/numeric_policy.omg;
             public machine digit(value: u64 in |numeric_policy|::{policy})
             requires 48 <= value && value <= 57
             {{ }}"
        );
        review_signature(&api, true);
    }
    review_signature(
        "use {omega}/language/core/numeric/numeric_policy.omg;
         public machine digit(value: u8 in |numeric_policy|::Wrapping)
         requires value <= 256
         { }",
        false,
    );
}

#[test]
fn review_binds_regions_inside_nested_applications() {
    for (region, accepted) in [("input", true), ("missing", false)] {
        let api = format!(
            "use {{omega}}/language/core/types/option.omg;
             data Found<'input> {{ bytes: @'input [u8]; }}
             machine inspect<'input>(value: |option|::Optional<Found<'{region}>>) {{ }}"
        );
        review_signature(&api, accepted);
    }
}

#[test]
fn review_keeps_nested_field_owners_and_float_widths() {
    review_signature(
        "data Reading [copy] { value: f64; }
         data Packet [copy] { reading: Reading; }
         machine check(packet: Packet) requires packet.reading.value >= 1.5 { }",
        true,
    );
    review_signature(
        "data Reading [copy] { value: f64; }
         data Packet [copy] { reading: Reading; }
         machine check(packet: Packet) requires packet.value >= 1.5 { }",
        false,
    );
}

#[test]
fn review_keeps_domain_removal_in_a_comparison() {
    review_signature(
        "use {omega}/language/core/numeric/numeric_policy.omg;
         public machine check(value: u8 in |numeric_policy|::Wrapping)
         requires (value as - |numeric_policy|::Wrapping) >= 10 { }",
        true,
    );
}

#[test]
fn review_requires_the_cleanup_body_for_the_exact_record() {
    for (owner, accepted) in [("Token", true), ("Other", false)] {
        let api = format!(
            "use {{omega}}/language/core/memory/layout.omg;
             use {{omega}}/language/core/types/reflect.omg;
             data Other {{ ready: bool8; }}
             data Token access |layout|::DroppedBy<|reflect|::callable(dispose)> {{ ready: bool8; }}
             machine dispose(token: {owner}) requires token.ready {{
                 let {owner} {{ ready as _ }} = move token;
             }}"
        );
        review_signature(&api, accepted);
    }
}

#[test]
fn review_keeps_mathematical_and_runtime_arithmetic_distinct() {
    review_signature(
        "public machine pair(left: i64, right: i64)
         requires embed(left) * embed(left) + embed(right) * embed(right) >= 2 * embed(left) * embed(right)
         { }",
        true,
    );
    review_signature(
        "public machine weighted(left: u64, right: u64)
         requires left * 2 == right * (right + 1)
         { }",
        false,
    );
    review_signature(
        "public machine weighted(left: u64, right: u64)
         requires left <= 100 && right <= 100
         requires left * 2 == right * (right + 1)
         { }",
        true,
    );
    review_signature(
        "public machine invalid(left: bool8, right: i64)
         requires embed(left) + 1 == embed(right)
         { }",
        false,
    );
}

fn review_signature(api: &str, accepted: bool) {
    let build = r#"machine build(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "signatures" };
    }"#;
    let root = project::stage(
        "review-signature",
        &[("build.omg", build), ("api.omg", api)],
    );
    let output = project::omega(
        root.path(),
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.success(), accepted, "{api}: {diagnostic}");
    assert_eq!(root.path().join("omega.lock").is_file(), accepted);
}

#[test]
fn review_checks_both_comparisons_and_the_crash_ceiling() {
    let build = r#"machine build(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "ranges" };
    }"#;
    for (upper, accepted) in [("45", true), ("false", false), ("128", false)] {
        let api = format!(
            "public machine bounded(value: i8) -> i8
             requires value >= 20 && value <= {upper}
             crashes? Trap
             {{ value }}"
        );
        let root = project::stage(
            "review-checked-range",
            &[("build.omg", build), ("api.omg", &api)],
        );
        let output = project::omega(
            root.path(),
            &[
                "packages",
                "update",
                "--offline",
                "--target",
                "linux_x86_64",
                "--project",
                ".",
            ],
        );
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), accepted, "{upper}: {diagnostic}");
        assert_eq!(root.path().join("omega.lock").is_file(), accepted);
    }
}

#[test]
fn review_keeps_the_result_and_borrowed_length_in_compound_contracts() {
    let build = r#"machine build(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "lengths" };
    }"#;
    let api = "public machine select(bytes: @[u8], index: u64) -> u64
        requires index < bytes.length && (index == 1 || index == 2)
        ensures result == index
        { index }";
    let (accepted, diagnostic) = project::check(
        "review-selected-index",
        &[("build.omg", build), ("api.omg", api)],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    assert!(accepted, "{diagnostic}");
}

#[test]
fn review_keeps_case_membership_and_rejects_a_payload_outside_its_invariant() {
    let build = include_str!(
        "../../../../../samples/spec/language/unsigned_byte_to_signed_case_domain/local/build.omg"
    );
    let source = include_str!(
        "../../../../../samples/spec/language/unsigned_byte_to_signed_case_domain/local/main.omg"
    );
    let invalid = source.replace("self.value <= 255", "self.value <= 254");
    for (program, expected) in [(source, true), (invalid.as_str(), false)] {
        let (accepted, diagnostic) = project::check(
            "review-case-payload",
            &[("build.omg", build), ("main.omg", program)],
            &[
                "packages",
                "update",
                "--offline",
                "--target",
                "windows_x86_64",
                "--project",
                ".",
            ],
        );
        assert_eq!(accepted, expected, "{diagnostic}");
    }
}

#[test]
fn review_checks_the_effects_of_private_indexed_instances() {
    let build =
        include_str!("../../../../../samples/spec/language/source_indexed_family/build.omg");
    let source =
        include_str!("../../../../../samples/spec/language/source_indexed_family/main.omg");
    // A reachable crashing private indexed helper is now soundly retained because
    // its retained caller (`main`) carries the transitive `crashes? Trap` ceiling.
    let crashing = source
        .replace("requires Length <= 8", "requires Length <= 8 crashes? Trap")
        .replace("    80u64 - Total", "    crash Trap;");
    // Negative twin: if the caller omits `crashes? Trap`, checking still refuses.
    let unguarded = crashing
        .replace("machine main() crashes? Trap", "machine main()")
        .replace("machine main()\n    crashes? Trap", "machine main()");
    assert_ne!(unguarded, crashing);
    for (program, expected) in [
        (source, true),
        (crashing.as_str(), true),
        (unguarded.as_str(), false),
    ] {
        let (accepted, diagnostic) = project::check(
            "review-indexed-effects",
            &[("build.omg", build), ("main.omg", program)],
            &[
                "packages",
                "update",
                "--offline",
                "--target",
                "windows_x86_64",
                "--project",
                ".",
            ],
        );
        assert_eq!(accepted, expected, "{diagnostic}");
    }
}

#[test]
fn review_retains_bitwise_predicates_and_rejects_private_domain_in_public_signature() {
    review_signature(
        "public machine masked(value: u64)
         requires (value & 255u64) == 85u64
         { }",
        true,
    );
    review_signature(
        "domain u64::Secret requires self <= 10;
         public machine leak(value: u64 in Secret) { }",
        false,
    );
}

#[test]
fn review_retains_private_domain_membership_and_private_conformance() {
    review_signature(
        "data Cell { value: u32; }
         domain Cell::Ready requires self.value == 0;
         trait Transform { machine step(input: u32) -> u32; }
         Double satisfies Transform {
             machine step(input: u32) -> u32 { input }
         }
         machine apply<const Impl: Transform>(input: u32) -> u32 { Impl::step(input) }
         machine use_ready(cell: @write Cell) requires cell in Ready {
             cell.value = apply::<Double>(7u32);
         }",
        true,
    );
    review_signature(
        "trait Transform { machine step(input: u32) -> u32 crashes? Trap; }
         Crashing satisfies Transform {
             machine step(input: u32) -> u32 crashes? Trap { crash Trap; }
         }
         machine apply<const Impl: Transform>(input: u32) -> u32 crashes? Trap { Impl::step(input) }
         machine main() crashes? Trap { let _ = apply::<Crashing>(1u32); }",
        false,
    );
}

#[test]
fn review_retains_effect_free_float_intrinsics() {
    review_signature(
        "machine store(slot: @write f64) { $slot = 6.0 / 8.0; }
         public machine exact() -> bool8 {
             mutable slot: f64;
             store(@write slot);
             let value: f64 = slot;
             value == 0.75
         }",
        true,
    );
}

#[test]
fn review_retains_signature_domains_and_machine_premises() {
    // A domain on a fixed array parameter expands into header requires that
    // the reviewed signature type already names.
    review_signature(
        "domain [u16; 4]::ZeroTail requires self[3] == 0;
         machine consume(values: [u16; 4] in ZeroTail) -> u16 {
             65535u16 + (values as -ZeroTail)[3]
         }",
        true,
    );
    // A private Boolean helper publishes `ensures result == true`, and a
    // private caller may name it as a premise.
    review_signature(
        "machine premise(kept: bool8) -> bool8 { true }
         machine witness(kept: bool8) -> bool8
         requires premise(kept)
         { premise(kept) }",
        true,
    );
    // A public contract cannot name a private machine.
    review_signature(
        "machine premise(kept: bool8) -> bool8 { true }
         public machine witness(kept: bool8) -> bool8
         requires premise(kept)
         { premise(kept) }",
        false,
    );
}

#[test]
fn review_retains_public_domains_traits_and_conformances() {
    // Public scalar domain with predicate, bodyless domain, and record-field domain.
    review_signature(
        "public domain u64::Delivered requires self >= 42u64 && self <= 42u64;
         public domain u64::Tagged;
         public data Box [copy] { value: u64; }
         public domain Box::NonZero requires self.value > 0u64;
         public data Pair [copy] { lo: u64 in Delivered; hi: u64 in Tagged; }",
        true,
    );
    // Negative twin: a public domain cannot target a private data type.
    review_signature(
        "data Secret [copy] { value: u64; }
         public domain Secret::NonZero requires self.value > 0u64;",
        false,
    );
    // Public ordinary trait with a type parameter and pure requirement.
    review_signature(
        "public trait Meter<Value> {
             machine measure(value: Value) -> u64 reaches none;
         }",
        true,
    );
    // Negative twin: a public trait cannot expose a private data type.
    review_signature(
        "data Secret {}
         public trait Leak {
             machine peek(value: Secret) -> u64 reaches none;
         }",
        false,
    );
    // Public Layout conformance and LayoutStorage with exact toolchain source identity.
    review_signature(
        "use {omega}/language/core/memory/layout.omg;
         public domain u64::Delivered requires self >= 42u64 && self <= 42u64;
         public data Pair [copy] { lo: u64 in Delivered; hi: u64; }
         public PairLayout satisfies |layout|::Layout<Pair> {
             machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
                 mutable entries: [|layout|::FieldEntry; 64];
                 entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 8 } };
                 entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 0 } };
                 |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 16, size_is_dynamic: false, align: 8 }
             }
         }
         public machine make() -> |layout|::LayoutStorage<Pair, PairLayout> {
             mutable value: |layout|::LayoutStorage<Pair, PairLayout>;
             value.lo = 42u64 as +Delivered;
             value.hi = 9u64;
             value
         }",
        true,
    );
    // Negative twin: a public conformance cannot implement a private trait.
    review_signature(
        "trait Hidden {}
         public Bad satisfies Hidden {}",
        false,
    );
}

#[test]
fn review_retains_boundary_traits_services_and_checked_adapter_providers() {
    // Public boundary trait reaching another public boundary trait.
    review_signature(
        "public boundary trait Base {
             machine ping() -> u64 reaches none;
         }
         public boundary trait Bridge {
             machine forward() -> u64 reaches Base;
         }",
        true,
    );
    // Negative twin: a public boundary trait cannot reach a private boundary trait.
    review_signature(
        "boundary trait Hidden {
             machine ping() -> u64 reaches none;
         }
         public boundary trait Leak {
             machine forward() -> u64 reaches Hidden;
         }",
        false,
    );
    // Pure-Omega selected boundary provider (`CheckedAdapter`) with a checked call.
    let build = r#"use api.omg as app;
        machine build(plan: @mutable BuildPlan) {
            plan.product = BuildProduct::Package { name: "boundary_provider" };
            Build::select_provider::<|app|::ReadValue, |app|::DefaultRead>(plan, linux_x86_64);
        }"#;
    let api = r#"boundary trait ReadValue {
            machine read() -> u64 reaches none;
        }
        DefaultRead satisfies ReadValue {
            machine read() -> u64 { 7u64 }
        }
        public machine observe() -> u64 reaches ReadValue {
            ReadValue::read()
        }"#;
    let (accepted, diagnostic) = project::check(
        "review-checked-adapter-provider",
        &[("build.omg", build), ("api.omg", api)],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    assert!(accepted, "{diagnostic}");
    // Negative twin: calling a boundary without a selected provider stays fail-closed.
    let unprovided_build = r#"machine build(plan: @mutable BuildPlan) {
            plan.product = BuildProduct::Package { name: "boundary_unprovided" };
        }"#;
    let (accepted, _diagnostic) = project::check(
        "review-unprovided-boundary",
        &[("build.omg", unprovided_build), ("api.omg", api)],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    assert!(!accepted);
}

#[test]
fn review_retains_effectful_private_conformances_and_reachable_generic_helpers() {
    // Positive: concrete private conformance member with mutable writes and const comparison,
    // plus a reachable private generic helper with writes.
    review_signature(
        "data Request { internal: u64; }
         const ZERO: u64 = 0u64;
         trait Writer {
             machine update(request: @mutable Request) -> u64 requires request.internal == ZERO;
         }
         LocalWriter satisfies Writer {
             machine update(request: @mutable Request) -> u64 requires request.internal == ZERO {
                 request.internal = 9u64;
                 7u64
             }
         }
         machine bump<const Delta: u64>(slot: @mutable u64) {
             $slot = Delta;
         }
         public machine run() -> u64 {
             mutable value: u64 = 0u64;
             bump::<5u64>(@mutable value);
             value
         }",
        true,
    );
    // Negative twin: private conformance member with an unchecked write-only dereference
    // fails review instead of bypassing checking.
    review_signature(
        "trait Bad {
             machine fail(slot: @write u64) requires $slot == 0u64;
         }
         LocalBad satisfies Bad {
             machine fail(slot: @write u64) requires $slot == 0u64 { $slot = 1u64; }
         }",
        false,
    );
}

#[test]
fn review_retains_private_proof_only_machines_and_rejects_public_generics() {
    // Positive: private mathematical/proof-only machine has no executable body and is retained
    // without failing package review.
    review_signature(
        "use {omega}/language/core/math/nat.omg;
         use {omega}/language/core/proof/foundation.omg as proof;
         public machine entry() -> u64 { 0u64 }
         machine add_comm(a: |nat|::Nat, b: |nat|::Nat)
         ensures |proof|::Identity::<|nat|::Nat>(|nat|::add(a, b), |nat|::add(b, a))
         { }",
        true,
    );
    // Public generic machine is retained when its interface exposes no private types.
    review_signature("public machine identity<T>(value: T) -> T { value }", true);
    // Negative twin: public generic machine exposing a private declaration fails closed.
    review_signature(
        "data Secret { value: u64; }
         public machine leak<T>(value: T) -> Secret { Secret { value: 1u64 } }",
        false,
    );
}

#[test]
fn review_retains_guarded_and_private_must_crash_ceilings_and_rejects_public_must_crash() {
    // Positive: guarded crash ceiling (scalar and indexed), private guaranteed crash,
    // and public boundary trait requirement with a crash ceiling.
    review_signature(
        "machine halt() crashes Abort { crash Abort; }
         machine check_index(items: @[u64; 2], index: u64) -> u64
         requires index < 2u64
         crashes? Trap items[index] == 0u64
         {
             transition items[index] == 0u64 { true -> bad(), false -> (items[index]) }
             machine bad() -> u64 crashes Trap { crash Trap; }
         }
         public boundary trait CheckedIo {
             machine read(slot: @mutable u64) -> u64 reaches none crashes? Trap;
         }
         public machine guard(ok: bool8) crashes? Abort {
             transition ok { true -> done(), false -> halt() }
             machine done() {}
         }",
        true,
    );
    // Negative twin: public guaranteed `crashes Abort` (Must) still fails closed
    // because the public review record only models may-crash ceilings.
    review_signature(
        "public machine always_abort() crashes Abort { crash Abort; }",
        false,
    );
}

#[test]
fn review_retains_public_domain_issuance_and_access_policy() {
    // Positive twin: IssuedBy with a checked issuer machine.
    review_signature(
        "use {omega}/language/core/memory/layout.omg as layout;
         use {omega}/language/core/types/reflect.omg as reflect;
         public data Cell { value: u64; }
         public domain Cell::Issued access |layout|::IssuedBy<|reflect|::callable(mint)>;
         public machine mint(value: u64) -> Cell ensures result in Cell::Issued {
             Cell { value: value }
         }",
        true,
    );
    // Positive twin: named AccessPolicy with External field observation.
    review_signature(
        "use {omega}/language/core/memory/access.omg;
         use {omega}/language/core/memory/layout.omg;
         use {omega}/language/core/types/reflect.omg;
         public data Regs { status: u32; }
         public domain Regs::Mmio access RegsPolicy;
         public RegsPolicy satisfies |layout|::AccessPolicy {
             machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
                 mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
                 |access|::observe(@mutable plan, |reflect|::field(Regs::status),
                     |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: false, exposure: |layout|::Exposure::Exported });
                 plan
             }
         }",
        true,
    );
    // Positive twin: named AccessPolicy with allow_consumers and auto_cleanup, plus core DroppedBy.
    review_signature(
        "use {omega}/language/core/memory/access.omg;
         use {omega}/language/core/memory/layout.omg;
         use {omega}/language/core/types/reflect.omg;
         public data Lease [linear] { id: u64; }
         public domain Lease::Held access LeasePolicy;
         public domain Lease::Auto access |layout|::DroppedBy<|reflect|::callable(close_lease)>;
         public LeasePolicy satisfies |layout|::AccessPolicy {
             machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
                 mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
                 |access|::allow_consumers(@mutable plan, [|reflect|::callable(close_lease)]);
                 |access|::auto_cleanup(@mutable plan, |reflect|::callable(close_lease));
                 plan
             }
         }
         public machine close_lease(lease: Lease) { let Lease { id as _ } = move lease; }",
        true,
    );
    // Negative twin: auto_cleanup without matching allow_consumers fails review.
    review_signature(
        "use {omega}/language/core/memory/access.omg;
         use {omega}/language/core/memory/layout.omg;
         use {omega}/language/core/types/reflect.omg;
         public data Lease [linear] { id: u64; }
         public domain Lease::Bad access BadLeasePolicy;
         public BadLeasePolicy satisfies |layout|::AccessPolicy {
             machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
                 mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
                 |access|::auto_cleanup(@mutable plan, |reflect|::callable(close_lease));
                 plan
             }
         }
         public machine close_lease(lease: Lease) { let Lease { id as _ } = move lease; }",
        false,
    );
    // Negative twin: unknown AccessPolicy fails closed.
    review_signature(
        "public data Regs { status: u32; }
         public domain Regs::Mmio access MissingPolicy;",
        false,
    );
}

#[test]
fn review_retains_checked_predicate_operands_for_calls_indexing_casts_and_layout() {
    // Positive twin: layout query, array indexing, numeric cast, and checked machine call.
    review_signature(
        "public data Row [copy] { cells: [i32; 4]; value: i32; }
         public machine limit() -> u64 { 10u64 }
         public machine installed(values: @[i32; 4]) -> bool8 { values[0] <= 10 }
         public machine check(row: Row, index: u64, bound: u64) -> u64
         requires index < 4 && row.cells[index] <= 10 && row.value >= 0 && row.value <= 4 && bound <= limit() && installed(@row.cells) == true
         ensures result == size_of::<Row>() && result >= (row.value as u64)
         {
             size_of::<Row>()
         }",
        true,
    );
    // Negative twin: public contract calling a private helper stays fail-closed.
    review_signature(
        "machine secret_limit() -> u64 { 10u64 }
         public machine check(bound: u64) -> u64
         requires bound <= secret_limit()
         { bound }",
        false,
    );
}

#[test]
fn review_retains_scalar_float_and_layout_derived_public_constants() {
    // Positive twin: fixed integer, negative-zero float, and target-dependent layout constants.
    review_signature(
        "public data Row [copy] { value: u64; }
         public const ANSWER: u32 = 42;
         public const ZERO: i32 = 0;
         public const NEG_ZERO: f64 = -0.0f64;
         public const RAW_SIZE: u64 = size_of::<Row>();
         public const DERIVED_SIZE: u64 = RAW_SIZE + 1u64;",
        true,
    );
    // Negative twin: overflowing integer constant stays fail-closed.
    review_signature("public const TOO_BIG: u8 = 300;", false);
}

#[test]
fn review_retains_target_native_binding_and_opaque_representation() {
    let api = r#"use {omega}/language/core/memory/representation.omg;
        public boundary data Handle;
        public data HandleWord { raw: u32; }
        public HandleRepr satisfies |representation|::OpaqueRepresentation<Handle, HandleWord> {}
        public boundary trait NativeHandles {
            machine make(seed: u32) -> Handle reaches none;
            machine value(handle: Handle) -> u32 reaches none;
        }
        public machine roundtrip() -> u32 reaches NativeHandles invokes NativeHandles {
            let handle: Handle = NativeHandles::make(7);
            NativeHandles::value(handle)
        }"#;
    let build = r#"use api.omg as app;
        use {omega}/language/core/process/external_binding.omg as native;
        machine build(plan: @mutable BuildPlan) {
            plan.product = BuildProduct::Package { name: "native_handle_pkg" };
            Build::select_representation::<|app|::Handle, |app|::HandleRepr>(plan);
            Build::bind_native::<|app|::NativeHandles::make>(plan, linux_x86_64,
                |native|::ForeignBinding::DllImport {
                    import: |native|::DllImport::ElfVersioned {
                        object: "libc.so.6",
                        symbol: "make_handle",
                        version: "GLIBC_2.2.5",
                    },
                });
            Build::bind_native::<|app|::NativeHandles::value>(plan, linux_x86_64,
                |native|::ForeignBinding::DllImport {
                    import: |native|::DllImport::ElfVersioned {
                        object: "libc.so.6",
                        symbol: "handle_value",
                        version: "GLIBC_2.2.5",
                    },
                });
        }"#;
    let (accepted, diagnostic) = project::check(
        "review-native-binding-and-opaque",
        &[("build.omg", build), ("api.omg", api)],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
            "--dangerously-accept-all",
        ],
    );
    assert!(accepted, "{diagnostic}");

    // Negative twin: binding a macOS Mach-O dylib locator for linux_x86_64 fails closed.
    let wrong_target_build = r#"use api.omg as app;
        use {omega}/language/core/process/external_binding.omg as native;
        machine build(plan: @mutable BuildPlan) {
            plan.product = BuildProduct::Package { name: "native_handle_wrong_target" };
            Build::select_representation::<|app|::Handle, |app|::HandleRepr>(plan);
            Build::bind_native::<|app|::NativeHandles::make>(plan, linux_x86_64,
                |native|::ForeignBinding::DllImport {
                    import: |native|::DllImport::MachODylibSymbol {
                        install_name: "/usr/lib/libSystem.B.dylib",
                        symbol: "_make_handle",
                    },
                });
            Build::bind_native::<|app|::NativeHandles::value>(plan, linux_x86_64,
                |native|::ForeignBinding::DllImport {
                    import: |native|::DllImport::MachODylibSymbol {
                        install_name: "/usr/lib/libSystem.B.dylib",
                        symbol: "_handle_value",
                    },
                });
        }"#;
    let (accepted, _diagnostic) = project::check(
        "review-native-binding-wrong-target",
        &[("build.omg", wrong_target_build), ("api.omg", api)],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
            "--dangerously-accept-all",
        ],
    );
    assert!(!accepted);
}

#[test]
fn review_retains_generic_const_provider_package_without_build_leak() {
    let provider = r#"public boundary trait Reading<const Tag: u64> {
            machine total() -> u64 reaches none ensures result >= 1000u64;
        }
        FirstReading<T, const Tag: u64> satisfies Reading<Tag> {
            machine total() -> u64 ensures result >= 1000u64 {
                transition Tag { 17u64 -> 1100u64, _ -> 1129u64 }
            }
        }
        data Holder<T> { value: T; }"#;
    let build = r#"use provider.omg;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Package { name: "generic_reading_provider" };
            configure::<17u64>(builder);
        }
        machine configure<const Tag: u64>(builder: @mutable BuildPlan) {
            Build::select_provider::<|provider|::Reading<Tag>, |provider|::FirstReading<[|provider|::Holder<u64>; 2], Tag>>(builder, linux_x86_64);
        }"#;
    let (accepted, diagnostic) = project::check(
        "review-generic-const-provider-package",
        &[("build.omg", build), ("provider.omg", provider)],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    assert!(accepted, "{diagnostic}");

    // Negative twin: a generic provider violating its trait ensures contract fails closed.
    let bad_provider = r#"public boundary trait Reading<const Tag: u64> {
            machine total() -> u64 reaches none ensures result >= 1000u64;
        }
        BadReading<const Tag: u64> satisfies Reading<Tag> {
            machine total() -> u64 ensures result >= 1000u64 { 5u64 }
        }
        public machine check() -> u64 { BadReading::<17u64>::total() }"#;
    let bad_build = r#"use provider.omg;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Package { name: "generic_reading_provider_bad" };
            Build::select_provider::<|provider|::Reading<17u64>, |provider|::BadReading<17u64>>(builder, linux_x86_64);
        }"#;
    let (accepted, _diagnostic) = project::check(
        "review-generic-const-provider-bad",
        &[("build.omg", bad_build), ("provider.omg", bad_provider)],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    assert!(!accepted);
}

#[test]
fn review_retains_build_service_declarations_with_dependency_build_ops() {
    let dependency_build = r#"use api.omg as leaf;
        machine build(plan: @mutable BuildPlan) {
            plan.product = BuildProduct::Package { name: "leaf_dep" };
            Build::select_provider::<|leaf|::LeafOp, |leaf|::LeafProvider>(plan, linux_x86_64);
        }"#;
    let dependency_api = r#"public boundary trait LeafOp {
            machine ping() -> u64 reaches none;
        }
        public LeafProvider satisfies LeafOp {
            machine ping() -> u64 { 42u64 }
        }"#;
    let root_build = r#"use {leaf_dep}/api.omg as leaf;
        use {omega}/build/dependency.omg;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Package { name: "root_with_build_service" };
            mutable dep: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
            |dependency|::with_alias(@mutable dep, "leaf_dep");
            let reach: [BoundaryServiceReference; 1] = [Build::service::<|leaf|::LeafOp>(builder)];
            let reg: DependencyRegistration = |dependency|::add(builder, dep, @reach[..]);
            Build::select_provider::<|leaf|::LeafOp, |leaf|::LeafProvider>(builder, linux_x86_64);
        }"#;
    let root_api = r#"use {leaf_dep}/api.omg as leaf;
        public machine call_leaf() -> u64 reaches |leaf|::LeafOp {
            |leaf|::LeafOp::ping()
        }"#;
    let (accepted, diagnostic) = project::check(
        "review-build-service-declarations",
        &[
            ("build.omg", root_build),
            ("api.omg", root_api),
            ("dep/build.omg", dependency_build),
            ("dep/api.omg", dependency_api),
        ],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    assert!(accepted, "{diagnostic}");

    // Negative twin: calling an unprovided boundary trait fails closed.
    let unprovided_root_api = r#"use {leaf_dep}/api.omg as leaf;
        public boundary trait ExtraOp {
            machine ping() -> u64 reaches none;
        }
        public machine call_leaf() -> u64 reaches |leaf|::LeafOp, ExtraOp {
            let first: u64 = |leaf|::LeafOp::ping();
            let second: u64 = ExtraOp::ping();
            first + second
        }"#;
    let (accepted, _diagnostic) = project::check(
        "review-build-service-unprovided",
        &[
            ("build.omg", root_build),
            ("api.omg", unprovided_root_api),
            ("dep/build.omg", dependency_build),
            ("dep/api.omg", dependency_api),
        ],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    assert!(!accepted);
}
