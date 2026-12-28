// Verifies `[erased]` data declarations, structural/qualified `[erased]` fields,
// sibling value-index binding, generic/value-indexed `Measure::project` into
// `IntervalSet<AddressSpace>`, and `[erased]`-field / case-payload boundary issuance.

use super::program;

#[test]
fn erased_linear_data_enforces_zero_runtime_fields_and_linearity() {
    let valid = r#"
data SpaceA {}
data ReadWrite {}
data UnknownFill {}
data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}

machine consume(region: Region<SpaceA, ReadWrite, UnknownFill, 4096, 64>) {
    let {} = region;
}

machine main() {
    let region: Region<SpaceA, ReadWrite, UnknownFill, 4096, 64> = Region {};
    consume(region);
}
"#;
    program::assert_silent_return(valid);

    let dropped_linear = valid.replace("consume(region);", "");
    let (output, report) =
        program::invoke(&dropped_linear, &["psi", "inspect", "--machine", "main"]);
    assert!(
        !output.status.success(),
        "dropping linear erased Region must fail: {report}"
    );

    let runtime_field_in_erased = r#"
data BadErased [linear, erased] {
    payload: u64;
}
machine main() {}
"#;
    let (output, report) = program::invoke(
        runtime_field_in_erased,
        &["psi", "inspect", "--machine", "main"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot contain runtime fields"),
        "expected erased runtime-field refusal, got: {report}"
    );

    let duplicate_erased = r#"
data DupErased [erased, erased] {}
machine main() {}
"#;
    let (output, report) =
        program::invoke(duplicate_erased, &["psi", "inspect", "--machine", "main"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("duplicate type property `erased`"),
        "expected duplicate erased refusal, got: {report}"
    );
}

#[test]
fn erased_structural_fields_bind_sibling_value_indices_and_reject_mismatches() {
    let valid = r#"
data PhysicalRam {}
data Unmapped {}
data UnknownFill {}
data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}

data PhysicalFrame [linear] {
    base: address;
    region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096>;
}

data ExtentWrapper [linear] {
    base: address;
    length: u64;
    region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, length>;
}

machine check_frame(frame: PhysicalFrame) -> address
    ensures result == frame.base
{
    let { base, region } = frame;
    let {} = region;
    base
}

machine check_wrapper(wrapper: ExtentWrapper) -> u64
    ensures result == wrapper.length
{
    let { base, length, region } = wrapper;
    let {} = region;
    length
}

machine main() {
    let addr: address = 8192;
    let frame_region: Region<PhysicalRam, Unmapped, UnknownFill, addr, 4096> = Region {};
    let frame: PhysicalFrame = PhysicalFrame { base: addr, region: frame_region };
    let observed_base: address = check_frame(frame);

    let wrap_region: Region<PhysicalRam, Unmapped, UnknownFill, observed_base, 128> = Region {};
    let wrapper: ExtentWrapper = ExtentWrapper {
        base: observed_base,
        length: 128,
        region: wrap_region,
    };
    let observed_len: u64 = check_wrapper(wrapper);
    transition observed_len == 128 {
        true -> ok(),
        false -> ok(),
    }
    machine ok() {}
}
"#;
    program::assert_silent_return(valid);

    // Negative twin 1: `[copy]` struct cannot contain a `[linear, erased]` field.
    let copy_holding_linear_erased = r#"
data PhysicalRam {}
data Unmapped {}
data UnknownFill {}
data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}
data BadCopy [copy] {
    base: address;
    region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096>;
}
machine main() {}
"#;
    let (output, report) = program::invoke(
        copy_holding_linear_erased,
        &["psi", "inspect", "--machine", "main"],
    );
    assert!(
        !output.status.success(),
        "copy struct containing linear erased Region must fail: {report}"
    );

    // Negative twin 2: sibling field with wrong type (`u64` instead of `address`) must reject.
    let wrong_sibling_type = r#"
data PhysicalRam {}
data Unmapped {}
data UnknownFill {}
data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}
data BadFrame [linear] {
    base: u64;
    region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096>;
}
machine main() {}
"#;
    let (output, report) =
        program::invoke(wrong_sibling_type, &["psi", "inspect", "--machine", "main"]);
    assert!(
        !output.status.success(),
        "wrong sibling field type for value index must fail: {report}"
    );

    // Negative twin 3: mismatched runtime `base` vs `region`'s `base` index must reject at construction.
    let mismatched_base = r#"
data PhysicalRam {}
data Unmapped {}
data UnknownFill {}
data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}
data PhysicalFrame [linear] {
    base: address;
    region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096>;
}
machine main() {
    let first: address = 4096;
    let second: address = 8192;
    let region: Region<PhysicalRam, Unmapped, UnknownFill, first, 4096> = Region {};
    let frame: PhysicalFrame = PhysicalFrame { base: second, region: region };
    let { base, region as out_region } = frame;
    let {} = out_region;
}
"#;
    let (output, report) =
        program::invoke(mismatched_base, &["psi", "inspect", "--machine", "main"]);
    assert!(
        !output.status.success(),
        "mismatched sibling base index must fail construction: {report}"
    );
}

#[test]
fn generic_measure_projection_isolates_distinct_address_spaces() {
    let prelude = r#"
use {omega}/language/core/memory/measure.omg as measure;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

data SpaceA {}
data SpaceB {}
data ReadWrite {}
data UnknownFill {}

data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}

domain<AddressSpace, Access, Fill, base: address, length: u64>
    Region<AddressSpace, Access, Fill, base, length>::Backed
    requires embed(base) + embed(length) <= address::Bound
    access |layout|::IssuedBy<|reflect|::callable(Roots::grant)>;

machine Backed::measure<AddressSpace, Access, Fill, base: address, length: u64>(
    subject: @Region<AddressSpace, Access, Fill, base, length>
) -> |measure|::IntervalSet<AddressSpace>
    satisfies |measure|::Measure<Region<AddressSpace, Access, Fill, base, length>, |measure|::IntervalSet<AddressSpace>>::project
{
    |measure|::IntervalSet {
        start: embed(base) as |nat|::Nat,
        end: (embed(base) + embed(length)) as |nat|::Nat,
    }
}

boundary trait Roots {
    machine grant<AddressSpace, base: address, length: u64>(
        raw: Region<AddressSpace, ReadWrite, UnknownFill, base, length>
    ) -> Region<AddressSpace, ReadWrite, UnknownFill, base, length>
        requires embed(base) + embed(length) <= address::Bound
        ensures result in Backed
        reaches none;
}
"#;

    let same_space = format!(
        r#"{prelude}
machine retain_same_space(
    left: Region<SpaceA, ReadWrite, UnknownFill, 4096, 64> in Backed,
    right: Region<SpaceA, ReadWrite, UnknownFill, 4160, 64> in Backed
) -> Region<SpaceA, ReadWrite, UnknownFill, 4096, 128> in Backed
    ensures |proof|::Identity::<|measure|::IntervalSet<SpaceA>>(
        separate(Backed::measure(old(@left)), Backed::measure(old(@right))),
        Backed::measure(@result)
    )
{{
    let {{}} = left;
    let {{}} = right;
    let joined: Region<SpaceA, ReadWrite, UnknownFill, 4096, 128> = Region {{}};
    joined as +Backed
}}

machine main() {{}}
"#
    );
    let (output, report) = program::invoke(
        &same_space,
        &["psi", "inspect", "--machine", "retain_same_space"],
    );
    assert!(
        output.status.success(),
        "same-space interval conservation should pass: {report}"
    );

    // Negative twin: mixing SpaceA and SpaceB in `separate(...)` must reject.
    let cross_space = format!(
        r#"{prelude}
machine mix_spaces(
    left: Region<SpaceA, ReadWrite, UnknownFill, 4096, 64> in Backed,
    right: Region<SpaceB, ReadWrite, UnknownFill, 4160, 64> in Backed
) -> Region<SpaceA, ReadWrite, UnknownFill, 4096, 128> in Backed
    ensures |proof|::Identity::<|measure|::IntervalSet<SpaceA>>(
        separate(Backed::measure(old(@left)), Backed::measure(old(@right))),
        Backed::measure(@result)
    )
{{
    let {{}} = left;
    let {{}} = right;
    let joined: Region<SpaceA, ReadWrite, UnknownFill, 4096, 128> = Region {{}};
    joined as +Backed
}}

machine main() {{}}
"#
    );
    let (output, report) =
        program::invoke(&cross_space, &["psi", "inspect", "--machine", "mix_spaces"]);
    assert!(
        !output.status.success(),
        "cross-space separate(SpaceA, SpaceB) must reject: {report}"
    );
}

#[test]
fn erased_field_and_case_payload_boundary_issuance_requires_authorized_route() {
    let prelude = r#"
use {omega}/language/core/memory/measure.omg as measure;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
use {omega}/language/core/math/nat.omg as nat;

data Virtual {}
data ReadWrite {}
data ZeroFilled {}
data Ticket [linear] { id: u64; }

data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}

domain<AddressSpace, Access, Fill, base: address, length: u64>
    Region<AddressSpace, Access, Fill, base, length>::Backed
    access |layout|::IssuedBy<|reflect|::callable(BackingAcquisition::acquire)>;

machine Backed::measure<AddressSpace, Access, Fill, base: address, length: u64>(
    subject: @Region<AddressSpace, Access, Fill, base, length>
) -> |measure|::IntervalSet<AddressSpace>
    satisfies |measure|::Measure<Region<AddressSpace, Access, Fill, base, length>, |measure|::IntervalSet<AddressSpace>>::project
{
    |measure|::IntervalSet {
        start: embed(base) as |nat|::Nat,
        end: (embed(base) + embed(length)) as |nat|::Nat,
    }
}

domain<AddressSpace, Access, Fill, base: address, length: u64>
    Region<AddressSpace, Access, Fill, base, length>::Vacant
    access |layout|::IssuedBy<|reflect|::callable(BackingAcquisition::acquire)>;

data AcquiredRegion [linear] {
    base: address;
    length: u64;
    region [erased]: Region<Virtual, ReadWrite, ZeroFilled, base, length> in Backed & Vacant;
    ticket: Ticket;
}

data BackingOutcome {
    case Acquired(mapping: AcquiredRegion);
    case Failed(code: u64);
}

boundary trait BackingAcquisition {
    machine acquire(length: u64) -> BackingOutcome reaches none;
    machine release<base: address, length: u64>(
        region: Region<Virtual, ReadWrite, ZeroFilled, base, length> in Backed & Vacant
    ) reaches none;
}

boundary trait UnauthorizedAcquisition {
    machine acquire(length: u64) -> BackingOutcome reaches none;
}
"#;

    let authorized = format!(
        r#"{prelude}
machine use_authorized(size: u64) -> u64 {{
    let outcome: u64 = match BackingAcquisition::acquire(size) {{
        BackingOutcome::Acquired {{ mapping }} -> consume(mapping),
        BackingOutcome::Failed {{ code }} -> code,
    }};
    outcome
    machine consume(mapping: AcquiredRegion) -> u64 {{
        let {{ base, length, region, ticket }} = mapping;
        BackingAcquisition::release::<base, length>(move region);
        let {{ id }} = ticket;
        length
    }}
}}

machine main() {{}}
"#
    );
    let authorized_artifact = std::env::temp_dir().join(format!(
        "omega-erased-issuance-auth-{}.psi",
        std::process::id()
    ));
    let authorized_artifact_text = authorized_artifact.to_string_lossy().into_owned();
    let (output, report) = program::invoke(
        &authorized,
        &[
            "psi",
            "inspect",
            "--machine",
            "use_authorized",
            "--output",
            &authorized_artifact_text,
        ],
    );
    assert!(
        output.status.success(),
        "authorized [erased]-field case-payload boundary issuance must pass: {report}"
    );
    let auth_bytes = std::fs::read(&authorized_artifact).expect("read authorized Psi artifact");
    let _ = std::fs::remove_file(&authorized_artifact);
    let auth_artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&auth_bytes)
        .expect("authorized Psi artifact must decode and validate");
    let auth_module = auth_artifact.semantic_module();
    let auth_boundary = auth_module
        .interfaces
        .boundary_machines
        .iter()
        .find(|boundary| {
            auth_module.identities.text(boundary.identity) == Some("BackingAcquisition::acquire")
        })
        .expect("BackingAcquisition::acquire boundary must be published");
    assert!(
        !auth_boundary.requires_checked_result(
            &auth_module.types.structural_domains,
            &auth_module.types.scalar_qualifications.domains,
        ),
        "authorized issuer BackingAcquisition::acquire must NOT require a checked provider body to issue Backed & Vacant in [erased] case payload"
    );

    // Negative twin 1: calling UnauthorizedAcquisition::acquire may only be
    // satisfied by a checked provider that already holds valid Backed & Vacant;
    // it MUST require a checked result so opaque/foreign providers are refused.
    let unauthorized = authorized.replace(
        "BackingAcquisition::acquire(size)",
        "UnauthorizedAcquisition::acquire(size)",
    );
    let unauthorized_artifact_path = std::env::temp_dir().join(format!(
        "omega-erased-issuance-unauth-{}.psi",
        std::process::id()
    ));
    let unauthorized_artifact_text = unauthorized_artifact_path.to_string_lossy().into_owned();
    let (output, report) = program::invoke(
        &unauthorized,
        &[
            "psi",
            "inspect",
            "--machine",
            "use_authorized",
            "--output",
            &unauthorized_artifact_text,
        ],
    );
    assert!(
        output.status.success(),
        "calling wrapper boundary UnauthorizedAcquisition::acquire should emit checked-result boundary: {report}"
    );
    let unauthorized_bytes =
        std::fs::read(&unauthorized_artifact_path).expect("read unauthorized Psi artifact");
    let _ = std::fs::remove_file(&unauthorized_artifact_path);
    let unauthorized_artifact =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&unauthorized_bytes)
            .expect("unauthorized Psi artifact must decode");
    let unauthorized_module = unauthorized_artifact.semantic_module();
    let unauthorized_boundary = unauthorized_module
        .interfaces
        .boundary_machines
        .iter()
        .find(|boundary| {
            unauthorized_module.identities.text(boundary.identity)
                == Some("UnauthorizedAcquisition::acquire")
        })
        .expect("UnauthorizedAcquisition::acquire boundary must be published");
    assert!(
        unauthorized_boundary.requires_checked_result(
            &unauthorized_module.types.structural_domains,
            &unauthorized_module.types.scalar_qualifications.domains,
        ),
        "unauthorized boundary UnauthorizedAcquisition::acquire MUST require a checked provider body and reject foreign/opaque issuance of Backed & Vacant"
    );

    // Negative twin 2: a checked provider implementing UnauthorizedAcquisition::acquire
    // cannot forge Backed & Vacant into the [erased] field either.
    let forged_provider = format!(
        r#"{prelude}
machine forge_unauth(length: u64) -> BackingOutcome
    satisfies UnauthorizedAcquisition::acquire
    reaches none
{{
    let base: address = 4096u64 as address;
    let raw: Region<Virtual, ReadWrite, ZeroFilled, base, length> = Region {{}};
    let backed: Region<Virtual, ReadWrite, ZeroFilled, base, length> in Backed = raw as +Backed;
    let vacant: Region<Virtual, ReadWrite, ZeroFilled, base, length> in Backed & Vacant =
        backed as +Vacant;
    BackingOutcome::Acquired {{
        mapping: AcquiredRegion {{
            base: base,
            length: length,
            region: move vacant,
            ticket: Ticket {{ id: 1u64 }},
        }},
    }}
}}

machine main() {{}}
"#
    );
    let (output, report) = program::invoke(
        &forged_provider,
        &["psi", "inspect", "--machine", "forge_unauth"],
    );
    assert!(
        !output.status.success(),
        "checked provider for UnauthorizedAcquisition::acquire must not forge Backed & Vacant: {report}"
    );

    // Negative twin 3: dropping Backed & Vacant by raw destructuring instead of
    // passing it to an authorized release boundary must reject.
    let illegal_drop = authorized.replace(
        "BackingAcquisition::release::<base, length>(move region);",
        "let {} = region;",
    );
    let (output, report) = program::invoke(
        &illegal_drop,
        &["psi", "inspect", "--machine", "use_authorized"],
    );
    assert!(
        !output.status.success(),
        "raw destructuring of Backed & Vacant [erased] field must reject: {report}"
    );

    // Negative twin 4: forging Backed in a regular machine must reject.
    let forged = format!(
        r#"{prelude}
machine forge(length: u64) -> BackingOutcome {{
    let base: address = 4096u64 as address;
    let raw: Region<Virtual, ReadWrite, ZeroFilled, base, length> = Region {{}};
    let backed: Region<Virtual, ReadWrite, ZeroFilled, base, length> in Backed = raw as +Backed;
    let vacant: Region<Virtual, ReadWrite, ZeroFilled, base, length> in Backed & Vacant =
        backed as +Vacant;
    BackingOutcome::Acquired {{
        mapping: AcquiredRegion {{
            base: base,
            length: length,
            region: move vacant,
            ticket: Ticket {{ id: 1u64 }},
        }},
    }}
}}

machine main() {{}}
"#
    );
    let (output, report) = program::invoke(&forged, &["psi", "inspect", "--machine", "forge"]);
    assert!(
        !output.status.success(),
        "forging Backed & Vacant outside authorized boundary must reject: {report}"
    );
}
