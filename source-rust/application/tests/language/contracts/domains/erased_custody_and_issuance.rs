// Verifies `[erased]` data declarations, structural/qualified `[erased]` fields,
// sibling value-index binding, generic/value-indexed `Measure::project` into
// `IntervalSet<AddressSpace>`, and `[erased]`-field / case-payload boundary issuance.

use super::program;

const PHYSICAL_REGION_HEADER: &str = "data PhysicalRam {}\ndata Unmapped {}\ndata UnknownFill {}\ndata Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}";

fn assert_inspect_refused(
    source: &str,
    machine_name: &str,
    expected_fragment: Option<&str>,
    context: &str,
) {
    let (output, report) = program::invoke(source, &["psi", "inspect", "--machine", machine_name]);
    assert!(!output.status.success(), "{context}: {report}");
    if let Some(fragment) = expected_fragment {
        assert!(
            report.contains(fragment),
            "{context}: expected `{fragment}`, got: {report}"
        );
    }
}

fn assert_boundary_requires_checked_result(
    source: &str,
    artifact_tag: &str,
    machine_name: &str,
    boundary_identity: &str,
    expected_checked_result: bool,
    context: &str,
) {
    let artifact_path = std::env::temp_dir().join(format!(
        "omega-erased-issuance-{artifact_tag}-{}.psi",
        std::process::id()
    ));
    let artifact_path_string = artifact_path.to_string_lossy().into_owned();
    let (output, report) = program::invoke(
        source,
        &[
            "psi",
            "inspect",
            "--machine",
            machine_name,
            "--output",
            &artifact_path_string,
        ],
    );
    assert!(output.status.success(), "{context}: {report}");
    let artifact_bytes = std::fs::read(&artifact_path).expect("read inspected Psi artifact");
    let _ = std::fs::remove_file(&artifact_path);
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact_bytes)
        .expect("inspected Psi artifact must decode and validate");
    let semantic_module = artifact.semantic_module();
    let boundary = semantic_module
        .interfaces
        .boundary_machines
        .iter()
        .find(|entry| semantic_module.identities.text(entry.identity) == Some(boundary_identity))
        .unwrap_or_else(|| panic!("{boundary_identity} boundary must be published"));
    assert_eq!(
        boundary.requires_checked_result(
            &semantic_module.types.structural_domains,
            &semantic_module.types.scalar_qualifications.domains,
        ),
        expected_checked_result,
        "{context}"
    );
}

#[test]
fn erased_linear_data_enforces_zero_runtime_fields_and_linearity() {
    let valid = r#"
data SpaceA {}
data ReadWrite {}
data UnknownFill {}
data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}

machine consume(region: Region<SpaceA, ReadWrite, UnknownFill, 4096, 64>) { let {} = region; }
machine main() {
    let region: Region<SpaceA, ReadWrite, UnknownFill, 4096, 64> = Region {};
    consume(region);
}
"#;
    program::assert_silent_return(valid);

    assert_inspect_refused(
        &valid.replace("consume(region);", ""),
        "main",
        None,
        "dropping linear erased Region must fail",
    );
    assert_inspect_refused(
        "data BadErased [linear, erased] { payload: u64; }\nmachine main() {}",
        "main",
        Some("cannot contain runtime fields"),
        "erased runtime-field refusal",
    );
    assert_inspect_refused(
        "data DupErased [erased, erased] {}\nmachine main() {}",
        "main",
        Some("duplicate type property `erased`"),
        "duplicate erased refusal",
    );
}

#[test]
fn erased_structural_fields_bind_sibling_value_indices_and_reject_mismatches() {
    let valid = format!(
        "{PHYSICAL_REGION_HEADER}
data PhysicalFrame [linear] {{
    base: address;
    region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096>;
}}
data ExtentWrapper [linear] {{
    base: address;
    length: u64;
    region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, length>;
}}
machine check_frame(frame: PhysicalFrame) -> address ensures result == frame.base {{
    let {{ base, region }} = frame;
    let {{}} = region;
    base
}}
machine check_wrapper(wrapper: ExtentWrapper) -> u64 ensures result == wrapper.length {{
    let {{ base, length, region }} = wrapper;
    let {{}} = region;
    length
}}
machine main() {{
    let addr: address = 8192;
    let frame_region: Region<PhysicalRam, Unmapped, UnknownFill, addr, 4096> = Region {{}};
    let frame: PhysicalFrame = PhysicalFrame {{ base: addr, region: frame_region }};
    let observed_base: address = check_frame(frame);
    let wrap_region: Region<PhysicalRam, Unmapped, UnknownFill, observed_base, 128> = Region {{}};
    let wrapper: ExtentWrapper = ExtentWrapper {{ base: observed_base, length: 128, region: wrap_region }};
    let observed_len: u64 = check_wrapper(wrapper);
    transition observed_len == 128 {{ true -> ok(), false -> ok(), }}
    machine ok() {{}}
}}"
    );
    program::assert_silent_return(&valid);

    // Negative twin 1-3: copy holding linear erased, wrong sibling index type, mismatched base index.
    for (body, context) in [
        (
            "data BadCopy [copy] { base: address; region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096>; }\nmachine main() {}",
            "copy struct containing linear erased Region must fail",
        ),
        (
            "data BadFrame [linear] { base: u64; region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096>; }\nmachine main() {}",
            "wrong sibling field type for value index must fail",
        ),
        (
            "data PhysicalFrame [linear] { base: address; region [erased]: Region<PhysicalRam, Unmapped, UnknownFill, base, 4096>; }\n\
             machine main() {\n\
                 let first: address = 4096;\n\
                 let second: address = 8192;\n\
                 let region: Region<PhysicalRam, Unmapped, UnknownFill, first, 4096> = Region {};\n\
                 let frame: PhysicalFrame = PhysicalFrame { base: second, region: region };\n\
                 let { base, region as out_region } = frame;\n\
                 let {} = out_region;\n\
             }",
            "mismatched sibling base index must fail construction",
        ),
    ] {
        assert_inspect_refused(
            &format!("{PHYSICAL_REGION_HEADER}\n{body}"),
            "main",
            None,
            context,
        );
    }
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
    let interval_join_program = |machine_name: &str, right_space: &str| {
        format!(
            "{prelude}
machine {machine_name}(
    left: Region<SpaceA, ReadWrite, UnknownFill, 4096, 64> in Backed,
    right: Region<{right_space}, ReadWrite, UnknownFill, 4160, 64> in Backed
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
machine main() {{}}"
        )
    };

    let same_space = interval_join_program("retain_same_space", "SpaceA");
    let (output, report) = program::invoke(
        &same_space,
        &["psi", "inspect", "--machine", "retain_same_space"],
    );
    assert!(
        output.status.success(),
        "same-space interval conservation should pass: {report}"
    );

    // Negative twin: mixing SpaceA and SpaceB in `separate(...)` must reject.
    assert_inspect_refused(
        &interval_join_program("mix_spaces", "SpaceB"),
        "mix_spaces",
        None,
        "cross-space separate(SpaceA, SpaceB) must reject",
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
        "{prelude}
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
machine main() {{}}"
    );
    assert_boundary_requires_checked_result(
        &authorized,
        "auth",
        "use_authorized",
        "BackingAcquisition::acquire",
        false,
        "authorized issuer BackingAcquisition::acquire must NOT require a checked provider body to issue Backed & Vacant in [erased] case payload",
    );

    // Negative twin 1: UnauthorizedAcquisition::acquire MUST require a checked result.
    let unauthorized = authorized.replace(
        "BackingAcquisition::acquire(size)",
        "UnauthorizedAcquisition::acquire(size)",
    );
    assert_boundary_requires_checked_result(
        &unauthorized,
        "unauth",
        "use_authorized",
        "UnauthorizedAcquisition::acquire",
        true,
        "unauthorized boundary UnauthorizedAcquisition::acquire MUST require a checked provider body and reject foreign/opaque issuance of Backed & Vacant",
    );

    // Negative twins 2 & 4: forging Backed & Vacant inside a checked provider or regular machine rejects.
    let forge_program = |machine_name: &str, satisfies_clause: &str| {
        format!(
            "{prelude}
machine {machine_name}(length: u64) -> BackingOutcome {satisfies_clause} {{
    let base: address = 4096u64 as address;
    let raw: Region<Virtual, ReadWrite, ZeroFilled, base, length> = Region {{}};
    let backed: Region<Virtual, ReadWrite, ZeroFilled, base, length> in Backed = raw as +Backed;
    let vacant: Region<Virtual, ReadWrite, ZeroFilled, base, length> in Backed & Vacant = backed as +Vacant;
    BackingOutcome::Acquired {{
        mapping: AcquiredRegion {{
            base: base,
            length: length,
            region: move vacant,
            ticket: Ticket {{ id: 1u64 }},
        }},
    }}
}}
machine main() {{}}"
        )
    };
    assert_inspect_refused(
        &forge_program(
            "forge_unauth",
            "satisfies UnauthorizedAcquisition::acquire reaches none",
        ),
        "forge_unauth",
        None,
        "checked provider for UnauthorizedAcquisition::acquire must not forge Backed & Vacant",
    );

    // Negative twin 3: dropping Backed & Vacant by raw destructuring rejects.
    assert_inspect_refused(
        &authorized.replace(
            "BackingAcquisition::release::<base, length>(move region);",
            "let {} = region;",
        ),
        "use_authorized",
        None,
        "raw destructuring of Backed & Vacant [erased] field must reject",
    );

    assert_inspect_refused(
        &forge_program("forge", ""),
        "forge",
        None,
        "forging Backed & Vacant outside authorized boundary must reject",
    );
}
