// Verifies core `Content` resource algebras (`IntervalSet` and `Quantity`),
// conservation laws, residuals, and boundary content guarantees across Psi and checking.

use super::program;

const ARBITRARY_ALGEBRA: &str = r#"use {omega}/language/core/memory/measure.omg as algebra;
data Region { length: u64; }
domain Region::Owned;
machine Owned::measure(subject: @Region) -> u64
satisfies |algebra|::Measure<Region, u64>::project { subject.length }
machine retain(input: Region in Owned) -> Region in Owned { input }
machine main() {}"#;

#[test]
fn a_declaring_package_cannot_choose_an_arbitrary_content_algebra() {
    let (output, report) = program::invoke(ARBITRARY_ALGEBRA, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("core Measure requires IntervalSet<Space> or Quantity<Unit>"),
        "{report}"
    );
}

#[test]
fn a_user_content_trait_keeps_its_declared_algebra() {
    let source = ARBITRARY_ALGEBRA
        .replace(
            "use {omega}/language/core/memory/measure.omg as algebra;",
            "trait Measure<Owner, A> { machine project(subject: @Owner) -> A; }",
        )
        .replace("|algebra|::Measure", "Measure")
        .replace("data Region", "public data Region")
        .replace("domain Region::Owned;", "public domain Region::Owned;")
        .replace("machine retain(", "public machine retain(");
    program::assert_silent_return(&source);
}

const FIELD_PROJECTION: &str = r#"use {omega}/language/core/memory/measure.omg as algebra;
use {omega}/language/core/math/nat.omg as nat;
data Bytes {}
data Region { length: u64; }
domain Region::Owned;
machine Owned::measure(subject: @Region) -> |algebra|::Quantity<Bytes>
satisfies |algebra|::Measure<Region, |algebra|::Quantity<Bytes>>::project {
    |algebra|::Quantity { magnitude: embed(subject.length) as |nat|::Nat }
}
machine retain(input: Region in Owned) -> Region in Owned { input }
machine main() {}"#;

#[test]
fn a_borrowed_view_reuses_only_its_own_content_membership() {
    let source = FIELD_PROJECTION.replace(
        "machine main() {}",
        r#"machine observed_length(input: Region, other: Region) -> u64
requires input in Owned
{
    let view: @Region in Owned = @input as +Owned;
    view.length
}
machine main() {}"#,
    );
    let inspect = &["psi", "inspect", "--machine", "observed_length"];
    let (output, report) = program::invoke(&source, inspect);
    assert!(output.status.success(), "{report}");

    let other = source.replace("@input as +Owned", "@other as +Owned");
    let (output, report) = program::invoke(&other, inspect);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("fresh content needs an authorized introduction"),
        "{report}"
    );
}

#[test]
fn a_content_projector_covers_each_carrier_lifetime_independently() {
    let source = FIELD_PROJECTION
        .replace("data Region {", "data Region<'left, 'right> {")
        .replace(
            "Owned::measure(subject: @Region)",
            "Owned::measure<'a, 'b>(subject: @Region<'a, 'b>)",
        )
        .replace("::Measure<Region,", "::Measure<Region<'a, 'b>,")
        .replace(
            "retain(input: Region in Owned) -> Region in Owned",
            "retain<'a, 'b>(input: Region<'a, 'b> in Owned) -> Region<'a, 'b> in Owned",
        );
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(output.status.success(), "{report}");

    let narrower = source
        .replace("subject: @Region<'a, 'b>", "subject: @Region<'a, 'a>")
        .replace("::Measure<Region<'a, 'b>,", "::Measure<Region<'a, 'a>,");
    let (output, report) = program::invoke(&narrower, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("content projection signature must match its declaring carrier"),
        "{report}"
    );
}

#[test]
fn a_content_projection_retains_the_selected_unit_and_its_subject_field() {
    let (output, report) =
        program::invoke(FIELD_PROJECTION, &["psi", "inspect", "--machine", "retain"]);
    assert!(output.status.success(), "{report}");
    let domain = report
        .lines()
        .find(|line| line.starts_with("domain ") && line.contains("Owned"))
        .expect(&report);
    assert!(
        domain.contains("kind: Quantity") && domain.contains("Bytes"),
        "{domain}"
    );
    assert!(
        domain.contains(r#"Quantity(RuntimeScalarEmbedding(["length"]))"#),
        "{domain}"
    );
}

#[test]
fn an_arbitrary_helper_call_remains_outside_the_content_projection_fragment() {
    let source = FIELD_PROJECTION
        .replace(
            "machine Owned::measure",
            "machine read(subject: @Region) -> u64 { subject.length }\nmachine Owned::measure",
        )
        .replace("embed(subject.length)", "embed(read(subject))");
    let (output, report) = program::invoke(&source, &["psi", "inspect", "--machine", "retain"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("content projection embed requires a subject field"),
        "{report}"
    );
}

#[test]
fn interval_projection_orders_proof_naturals_before_qualifying_the_resource() {
    let source = FIELD_PROJECTION
        .replace("data Region { length: u64; }", "data Region { base: address; length: u64; }")
        .replace("Quantity", "IntervalSet")
        .replace("magnitude: embed(subject.length) as |nat|::Nat", "start: embed(subject.base) as |nat|::Nat, end: (embed(subject.base) + embed(subject.length)) as |nat|::Nat");
    let (output, report) = program::invoke(&source, &["psi", "inspect", "--machine", "retain"]);
    assert!(output.status.success(), "{report}");
    let domain = report
        .lines()
        .find(|line| line.starts_with("domain ") && line.contains("Owned"))
        .expect(&report);
    assert!(domain.contains(r#"IntervalSet([(RuntimeScalarEmbedding(["base"]), Add(RuntimeScalarEmbedding(["base"]), RuntimeScalarEmbedding(["length"])))])"#), "{domain}");

    let reversed = source.replace("start: embed(subject.base) as |nat|::Nat, end: (embed(subject.base) + embed(subject.length))",
        "start: (embed(subject.base) + embed(subject.length)) as |nat|::Nat, end: embed(subject.base)");
    let (output, report) = program::invoke(&reversed, &["psi", "inspect", "--machine", "retain"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("content projection") && report.contains("not proved"),
        "{report}"
    );
}

const REBUILT_RESULT: &str = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/measure.omg as algebra;
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/types/reflect.omg;
data Bytes {}
data Region [linear] access RegionAccess { length: u64; }
RegionAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_consumers(@mutable plan, [|reflect|::callable(drop_region), |reflect|::callable(rebuild)]);
        |access|::auto_cleanup(@mutable plan, |reflect|::callable(drop_region));
        plan
    }
}
domain Region::Owned;
machine Owned::measure(subject: @Region) -> |algebra|::Quantity<Bytes>
satisfies |algebra|::Measure<Region, |algebra|::Quantity<Bytes>>::project {
    |algebra|::Quantity { magnitude: embed(subject.length) as |nat|::Nat }
}
machine drop_region(region: Region) { let Region { length as _ } = move region; }
machine retain(input: Region in Owned) -> Region in Owned
ensures |proof|::Identity::<|algebra|::Quantity<Bytes>>(Owned::measure(old(@input)), Owned::measure(@result))
{ input }
machine rebuild(input: Region in Owned) -> Region
ensures result in Owned,
    |proof|::Identity::<|algebra|::Quantity<Bytes>>(Owned::measure(old(@input)), Owned::measure(@result))
{
    let kept: Region in Owned = retain(input);
    let { length } = kept;
    Region { length: length }
}
machine main() {}"#;

#[test]
fn a_conservation_law_keeps_the_promised_membership_of_a_rebuilt_result() {
    let (output, report) = program::invoke(REBUILT_RESULT, &["--check"]);
    assert!(output.status.success(), "{report}");
    // The same promise over a rebuilt region of other content breaks the law.
    let other = REBUILT_RESULT.replace(
        "let { length } = kept;\n    Region { length: length }",
        "let { length as _ } = kept;\n    Region { length: 7u64 }",
    );
    assert_ne!(other, REBUILT_RESULT);
    let (output, report) = program::invoke(&other, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(!report.contains("internal compiler error"), "{report}");
    assert!(!report.contains("not supported yet"), "{report}");
}

#[test]
fn promising_content_membership_requires_a_qualified_returned_value() {
    let promise = FIELD_PROJECTION
        .replace(
            "-> Region in Owned { input }",
            "-> Region ensures result in Owned { input as -Owned }",
        )
        .replace("data Region", "public data Region")
        .replace("domain Region::Owned;", "public domain Region::Owned;")
        .replace("machine retain(", "public machine retain(");
    program::assert_silent_return(&promise);
    let forged = promise.replace("input as -Owned", "Region { length: 0u64 }");
    let (output, report) = program::invoke(&forged, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("normal completion does not establish its promised runtime membership"),
        "{report}"
    );
}

#[test]
fn installed_core_joins_two_owned_vacant_regions_only_under_its_contract() {
    let source = r#"use {omega}/language/core/memory/region.omg as ranges;
data Window [linear] {
    base: address;
    length: u64;
    region [erased]: |ranges|::Region<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, base, length> in |ranges|::Region::Backed & |ranges|::Region::Vacant;
}
machine join(
    left: Window,
    right: Window
) -> Window
requires
    embed(left.length) + embed(right.length) <= 18446744073709551615,
    left.length == 0u64 || right.length == 0u64 || embed(right.base) == embed(left.base) + embed(left.length)
{
    let { base as left_base, length as left_length, region as left_region } = move left;
    let { base as right_base, length as right_length, region as right_region } = move right;
    let merged_base: address = match left_length == 0u64 {
        true -> right_base,
        false -> left_base
    };
    let merged_length: u64 = left_length + right_length;
    let merged: |ranges|::Region<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, merged_base, merged_length> in |ranges|::Region::Backed & |ranges|::Region::Vacant =
        |ranges|::merge_vacant::<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, left_base, left_length, right_base, right_length, merged_base, merged_length>(move left_region, move right_region);
    Window { base: merged_base, length: merged_length, region: move merged }
}
machine main() {}"#;
    let inspect = &["psi", "inspect", "--machine", "join"];
    let (output, report) = program::invoke(source, inspect);
    assert!(output.status.success(), "{report}");

    let gap = source.replace("embed(left.base) + embed(left.length)", "embed(left.base)");
    let (output, report) = program::invoke(&gap, inspect);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires") && report.contains("merge_vacant"),
        "{report}"
    );
}

#[test]
fn installed_core_can_rejoin_every_admitted_cut() {
    let source = r#"use {omega}/language/core/memory/region.omg as ranges;
data Window [linear]
requires |ranges|::no_wrap(self.base, self.length)
{
    base: address;
    length: u64;
    region [erased]: |ranges|::Region<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, base, length> in |ranges|::Region::Backed & |ranges|::Region::Vacant;
}
machine rejoin(
    whole: Window,
    requested: u64
) -> Window
requires requested <= whole.length
{
    let { base, length, region as r } = move whole;
    let right_length: u64 = length - requested;
    let right_base: address = match requested == length {
        true -> base,
        false -> base + requested
    };
    let parts: |ranges|::VacantRegionParts<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, base, requested, right_base, right_length> =
        |ranges|::split_vacant::<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, base, length, requested, right_base, right_length>(move r);
    let { left, right } = move parts;
    let merged: |ranges|::Region<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, base, length> in |ranges|::Region::Backed & |ranges|::Region::Vacant =
        |ranges|::merge_vacant::<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, base, requested, right_base, right_length, base, length>(move left, move right);
    Window { base: base, length: length, region: move merged }
}
machine main() {}"#;
    let inspect = &["psi", "inspect", "--machine", "rejoin"];
    let (output, report) = program::invoke(source, inspect);
    assert!(output.status.success(), "{report}");

    let unchecked = source.replace("requires requested <= whole.length", "");
    let (output, report) = program::invoke(&unchecked, inspect);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove") || !output.status.success(),
        "{report}"
    );
}

#[test]
fn two_input_extents_can_be_repartitioned_into_two_new_extents() {
    let source = include_str!("../../../fixtures/contracts/pass/repartition_intervals/main.omg");
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "repartitioned-extents",
        false,
    )
    .unwrap();
    let artifact = scratch.path().join("redistribute.psi");
    let (output, report) = program::invoke(
        source,
        &[
            "psi",
            "inspect",
            "--machine",
            "redistribute",
            "--output",
            artifact.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(artifact).unwrap();
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(saved.to_bytes(), bytes);

    // Remove the geometric premises in the received machine. Its ordinary
    // return proof must identify the same law that its checked casts require.
    let mut module = saved.semantic_module().clone();
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!("redistribute has a machine entry")
    };
    let machine = module
        .machines
        .iter_mut()
        .find(|machine| machine.id == entry)
        .unwrap();
    let obligation = machine
        .ensures
        .iter()
        .find(|clause| {
            matches!(
                clause.proposition,
                semantic_vocabulary::Proposition::ContentConservation(_)
            )
        })
        .unwrap()
        .obligation;
    machine.contract.requires.clear();
    let refusal = terminal_semantics::content_transformations::forwarding::checked_returns(
        &module,
        module.machine(entry).unwrap(),
    )
    .unwrap_err();
    assert_eq!(refusal.unproved, Some(obligation));

    for start in [1, 3] {
        let changed = source.replace("base: 2, length: 6", &format!("base: {start}, length: 6"));
        let (output, report) =
            program::invoke(&changed, &["psi", "inspect", "--machine", "redistribute"]);
        assert!(
            !output.status.success()
                && report.contains("interval pieces")
                && report.contains("no proof found"),
            "{report}"
        );
    }
}

#[test]
fn empty_projections_conserve_content_while_consuming_distinct_claims() {
    let source =
        include_str!("../../../fixtures/contracts/pass/empty_interval_projection/main.omg");
    let inspect = ["psi", "inspect", "--machine", "redistribute"];
    let (output, report) = program::invoke(source, &inspect);
    assert!(output.status.success(), "{report}");
    let duplicate = source.replace("old(@right)", "old(@left)");
    let (output, report) = program::invoke(&duplicate, &inspect);
    assert!(
        !output.status.success() && report.contains("distinct content operands"),
        "{report}"
    );
}

#[test]
fn an_interval_residual_can_have_two_disjoint_pieces() {
    let source = include_str!("../../../fixtures/contracts/pass/interval_residual/main.omg");
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "content-residual",
        false,
    )
    .unwrap();
    let artifact = scratch.path().join("cut.psi");
    let inspect = ["psi", "inspect", "--machine", "cut"];
    let (output, report) = program::invoke(
        source,
        &[
            "psi",
            "inspect",
            "--machine",
            "cut",
            "--output",
            artifact.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(&artifact).unwrap();
    let received = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(received.to_bytes(), bytes);

    // Symmetric, chained, and separated-kept forms reduce to the same partition.
    let symmetric = source.replace(
        "    remainder(Granted::measure(old(@whole)), Granted::measure(@result.middle)),\n    separate(Granted::measure(@result.low), Granted::measure(@result.high)))",
        "    separate(Granted::measure(@result.low), Granted::measure(@result.high)),\n    remainder(Granted::measure(old(@whole)), Granted::measure(@result.middle)))",
    );
    let (output, report) = program::invoke(&symmetric, &inspect);
    assert!(output.status.success(), "{report}");

    let chained = source.replace(
        "    remainder(Granted::measure(old(@whole)), Granted::measure(@result.middle)),\n    separate(Granted::measure(@result.low), Granted::measure(@result.high)))",
        "    remainder(remainder(Granted::measure(old(@whole)), Granted::measure(@result.middle)), Granted::measure(@result.high)),\n    Granted::measure(@result.low))",
    );
    let (output, report) = program::invoke(&chained, &inspect);
    assert!(output.status.success(), "{report}");

    let separated_kept = source.replace(
        "    remainder(Granted::measure(old(@whole)), Granted::measure(@result.middle)),\n    separate(Granted::measure(@result.low), Granted::measure(@result.high)))",
        "    remainder(Granted::measure(old(@whole)), separate(Granted::measure(@result.low), Granted::measure(@result.high))),\n    Granted::measure(@result.middle))",
    );
    let (output, report) = program::invoke(&separated_kept, &inspect);
    assert!(output.status.success(), "{report}");

    // Out-of-bounds kept interval fails conservation at the authored contract line.
    let law_line = source
        .lines()
        .position(|line| line.contains("|proof|::Identity"))
        .unwrap()
        + 1;
    let outside = source.replace("base: 2, length: 4u64", "base: 8, length: 4u64");
    let (output, report) = program::invoke(&outside, &inspect);
    assert!(
        !output.status.success()
            && report.contains("no proof found")
            && report.contains(&format!("main.omg:{law_line}:")),
        "{report}"
    );

    // Residuals on both sides or nested inside `separate` are refused.
    let both_sides = source.replace(
        "    separate(Granted::measure(@result.low), Granted::measure(@result.high)))",
        "    remainder(Granted::measure(@result.low), Granted::measure(@result.high)))",
    );
    let (output, report) = program::invoke(&both_sides, &inspect);
    assert!(
        !output.status.success() && report.contains("independent containment proof"),
        "{report}"
    );

    let nested_in_separate = source.replace(
        "    remainder(Granted::measure(old(@whole)), Granted::measure(@result.middle)),\n    separate(Granted::measure(@result.low), Granted::measure(@result.high)))",
        "    Granted::measure(old(@whole)),\n    separate(Granted::measure(@result.low), remainder(Granted::measure(@result.middle), Granted::measure(@result.high))))",
    );
    let (output, report) = program::invoke(&nested_in_separate, &inspect);
    assert!(
        !output.status.success() && report.contains("independent containment proof"),
        "{report}"
    );

    // `residual` is proof-only and cannot be called in executable code.
    let in_body = source.replace(
        "let { base as start, length as previous_length } = whole;",
        "let _ = remainder(0u64, 0u64);\n    let { base as start, length as previous_length } = whole;",
    );
    let (output, report) = program::invoke(&in_body, &inspect);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn counted_quantity_residual_checks_exact_difference_and_refuses_underflow() {
    let source = r#"use {omega}/language/core/memory/measure.omg as algebra;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;
data Unit {}
data Bundle [linear] { count: u64; }
domain Bundle::Owned;
machine Owned::measure(subject: @Bundle) -> |algebra|::Quantity<Unit>
satisfies |algebra|::Measure<Bundle, |algebra|::Quantity<Unit>>::project {
    |algebra|::Quantity { magnitude: embed(subject.count) as |nat|::Nat }
}
data Split { kept: Bundle in Owned; rest: Bundle in Owned; }
machine take(whole: Bundle in Owned) -> Split
requires whole.count == 8u64
ensures |proof|::Identity::<|algebra|::Quantity<Unit>>(
    remainder(Owned::measure(old(@whole)), Owned::measure(@result.kept)),
    Owned::measure(@result.rest))
{
    let { count as previous } = whole;
    Split { kept: Bundle { count: 3u64 } as +Owned, rest: Bundle { count: 5u64 } as +Owned }
}
machine main() {}"#;
    let inspect = ["psi", "inspect", "--machine", "take"];
    let (output, report) = program::invoke(source, &inspect);
    assert!(output.status.success(), "{report}");

    let exceeds = source
        .replace("count: 3u64", "count: 9u64")
        .replace("count: 5u64", "count: 0u64");
    let (output, report) = program::invoke(&exceeds, &inspect);
    assert!(
        !output.status.success()
            && report.contains("total magnitude")
            && report.contains("no proof found"),
        "{report}"
    );
}

#[test]
fn opening_a_pair_preserves_ownership_of_each_qualified_field() {
    let source = r#"use {omega}/language/core/memory/region.omg as ranges;
machine forward(
    parts: |ranges|::VacantRegionParts<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, 4096, 32u64, 4128, 32u64>
) -> |ranges|::VacantRegionParts<|ranges|::ActiveVirtual, |ranges|::ReadWrite, |ranges|::UnknownFill, 4096, 32u64, 4128, 32u64> {
    let { left, right } = parts;
    |ranges|::VacantRegionParts { left: left, right: right }
}
machine main() {}"#;
    let inspect = &["psi", "inspect", "--machine", "forward"];
    let (output, report) = program::invoke(source, inspect);
    assert!(output.status.success(), "{report}");
    let reused = source.replace("right: right", "right: left");
    let (output, report) = program::invoke(&reused, inspect);
    assert!(!output.status.success(), "{report}");
}

// Machines that author their own interval laws over a package-local carrier;
// nothing calls them from `main`, so each law is checked from its body alone.
const AUTHORED_INTERVAL_LAWS: &str = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/measure.omg;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;
use {omega}/language/core/types/drop.omg;
use {omega}/language/core/types/reflect.omg;
data Region [linear] access RegionAccess { base: u64; length: u64; }
RegionAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_consumers(@mutable plan, [
            |reflect|::callable(drop_region),
            |reflect|::callable(rebuild),
            |reflect|::callable(merge),
            |reflect|::callable(reunite)
        ]);
        |access|::auto_cleanup(@mutable plan, |reflect|::callable(drop_region));
        plan
    }
}
machine drop_region(region: Region) { let Region { base as _, length as _ } = move region; }
domain Region::Owned;
machine Owned::content(region: @Region) -> |measure|::IntervalSet<|nat|::Nat>
satisfies |measure|::Measure<Region, |measure|::IntervalSet<|nat|::Nat>>::project {
    |measure|::IntervalSet { start: embed(region.base) as |nat|::Nat,
        end: (embed(region.base) + embed(region.length)) as |nat|::Nat }
}
data Parts { left: Region in Owned; right: Region in Owned; }
machine split(whole: Region in Owned, cut: u64) -> Parts
requires whole.base <= 1000 && whole.length <= 1000 && cut <= whole.length
ensures result.left.base == whole.base, result.left.length == cut,
    result.right.base == whole.base + cut, result.right.length == whole.length - cut,
    |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    Owned::content(old(@whole)),
    separate(Owned::content(@result.left), Owned::content(@result.right)))
{
    let left: Region in Owned = Region { base: whole.base, length: cut } as +Owned;
    let right: Region in Owned = Region { base: whole.base + cut, length: whole.length - cut } as +Owned;
    |drop|::drop(whole);
    Parts { left: left, right: right }
}
machine keep(region: Region in Owned) { |drop|::drop(region); }
machine forward(left: Region in Owned, right: Region in Owned) -> Parts
requires embed(left.base) + embed(left.length) == embed(right.base)
ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    separate(Owned::content(old(@left)), Owned::content(old(@right))),
    separate(Owned::content(@result.left), Owned::content(@result.right)))
{
    let pair: Parts = Parts { left: left, right: right };
    pair
}
machine choose(left: Region in Owned, right: Region in Owned, selected: bool8) -> Parts
requires embed(left.base) + embed(left.length) == embed(right.base)
ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    separate(Owned::content(old(@left)), Owned::content(old(@right))),
    separate(Owned::content(@result.left), Owned::content(@result.right)))
{
    transition selected {
        true -> Parts { left: left, right: right },
        false -> Parts { left: left, right: right },
    }
}
machine relay(left: Region in Owned, right: Region in Owned) -> Parts
requires embed(left.base) + embed(left.length) == embed(right.base)
ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    separate(Owned::content(old(@left)), Owned::content(old(@right))),
    separate(Owned::content(@result.left), Owned::content(@result.right)))
{ forward(left, right) }
machine rebuild(region: Region in Owned) -> Region in Owned
ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    Owned::content(old(@region)), Owned::content(@result))
{
    let { base, length } = region;
    Region { base: base, length: length } as +Owned
}
machine merge(left: Region in Owned, right: Region in Owned) -> Region in Owned
requires left.base <= 1000 && left.length <= 1000 && right.length <= 1000
    && right.base == left.base + left.length
ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    separate(Owned::content(old(@left)), Owned::content(old(@right))),
    Owned::content(@result))
{
    let { base as left_base, length as left_length } = left;
    let { base as right_base, length as right_length } = right;
    Region { base: left_base, length: left_length + right_length } as +Owned
}
machine reunite(whole: Region in Owned, cut: u64) -> Region in Owned
requires whole.base <= 1000 && whole.length <= 1000 && cut <= whole.length
ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    Owned::content(old(@whole)), Owned::content(@result))
{
    let parts: Parts = split(whole, cut);
    let joined: Region in Owned = merge(parts.left, parts.right);
    let { base, length } = joined;
    Region { base: base, length: length } as +Owned
}
machine main() {}"#;

fn check_authored_law(source: &str, machine: &str) -> (bool, String) {
    let (output, report) = program::invoke(source, &["psi", "inspect", "--machine", machine]);
    (output.status.success(), report)
}

#[test]
fn a_split_may_bind_its_pieces_and_drop_the_consumed_input() {
    let (accepted, report) = check_authored_law(AUTHORED_INTERVAL_LAWS, "split");
    assert!(accepted, "{report}");

    // `keep` takes the input by value without opening it in its own entry, so
    // the input's claim could outlive the two pieces built from its fields.
    let kept = AUTHORED_INTERVAL_LAWS.replace("|drop|::drop(whole);", "keep(whole);");
    let (accepted, report) = check_authored_law(&kept, "split");
    assert!(
        !accepted && report.contains("neither conserves nor opens it"),
        "{report}"
    );
}

#[test]
fn a_split_reads_a_helper_endpoint_through_its_scalar_guarantee() {
    let helper_source = AUTHORED_INTERVAL_LAWS
        .replace(
            "machine keep(region: Region in Owned)",
            "machine boundary(base: u64, count: u64) -> u64\nrequires base <= 1000 && count <= 1000\nensures embed(result) == embed(base) + embed(count)\n{ base + count }\nmachine keep(region: Region in Owned)",
        )
        .replace(
            "Region { base: whole.base + cut, length: whole.length - cut }",
            "Region { base: boundary(whole.base, cut), length: whole.length - cut }",
        );
    let (accepted, report) = check_authored_law(&helper_source, "split");
    assert!(accepted, "{report}");

    // A helper that promises nothing about its result leaves the gap open.
    let silent = helper_source.replace("ensures embed(result) == embed(base) + embed(count)\n", "");
    let (accepted, report) = check_authored_law(&silent, "split");
    assert!(!accepted, "{report}");
}

#[test]
fn inputs_returned_whole_conserve_content_only_when_they_are_separate() {
    // Directly, in both arms of a match, and through a call with the same law.
    for machine in ["forward", "choose", "relay"] {
        let (accepted, report) = check_authored_law(AUTHORED_INTERVAL_LAWS, machine);
        assert!(accepted, "{machine}: {report}");
    }

    let overlapping = AUTHORED_INTERVAL_LAWS.replace(
        "embed(left.base) + embed(left.length) == embed(right.base)",
        "embed(left.base) + embed(left.length) >= embed(right.base)",
    );
    let (accepted, report) = check_authored_law(&overlapping, "forward");
    assert!(
        !accepted && report.contains("interval pieces") && report.contains("no proof found"),
        "{report}"
    );
}

#[test]
fn an_opened_input_may_be_rebuilt_with_exactly_its_content() {
    let (accepted, report) = check_authored_law(AUTHORED_INTERVAL_LAWS, "rebuild");
    assert!(accepted, "{report}");
    let (accepted, report) = check_authored_law(AUTHORED_INTERVAL_LAWS, "merge");
    assert!(accepted, "{report}");

    let emptied = AUTHORED_INTERVAL_LAWS.replace(
        "    let { base, length } = region;\n    Region { base: base, length: length } as +Owned",
        "    let { base, length } = region;\n    Region { base: base, length: 0 } as +Owned",
    );
    assert_ne!(emptied, AUTHORED_INTERVAL_LAWS);
    let (accepted, report) = check_authored_law(&emptied, "rebuild");
    assert!(
        !accepted && report.contains("interval pieces") && report.contains("no proof found"),
        "{report}"
    );

    let shortened = AUTHORED_INTERVAL_LAWS.replace(
        "length: left_length + right_length } as +Owned",
        "length: left_length } as +Owned",
    );
    let (accepted, report) = check_authored_law(&shortened, "merge");
    assert!(
        !accepted && report.contains("do not reach the whole endpoint"),
        "{report}"
    );
}

#[test]
fn a_wrapper_composes_conserving_calls_and_reopens_their_result() {
    let (accepted, report) = check_authored_law(AUTHORED_INTERVAL_LAWS, "reunite");
    assert!(accepted, "{report}");

    // Dropping one piece and rebuilding the other loses the dropped content.
    let lost = AUTHORED_INTERVAL_LAWS.replace(
        "    let joined: Region in Owned = merge(parts.left, parts.right);",
        "    |drop|::drop(parts.right);\n    let joined: Region in Owned = rebuild(parts.left);",
    );
    assert_ne!(lost, AUTHORED_INTERVAL_LAWS);
    let (accepted, report) = check_authored_law(&lost, "reunite");
    assert!(!accepted, "{report}");
}

// Nested states declare their own explicit conservation laws (`state_contracts.md`,
// "Explicit call contracts") so enclosing machines rely on the written law.
const NESTED_STATES: &str = r#"machine hand_over(left: Region in Owned, right: Region in Owned) -> Parts
requires embed(left.base) + embed(left.length) == embed(right.base)
ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    separate(Owned::content(old(@left)), Owned::content(old(@right))),
    separate(Owned::content(@result.left), Owned::content(@result.right)))
{
    transition { _ -> carry(left, right) }
    machine carry(left: Region in Owned, right: Region in Owned) -> Parts
    requires embed(left.base) + embed(left.length) == embed(right.base)
    ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
        separate(Owned::content(old(@left)), Owned::content(old(@right))),
        separate(Owned::content(@result.left), Owned::content(@result.right)))
    { Parts { left: left, right: right } }
}
machine split_later(whole: Region in Owned, cut: u64) -> Parts
requires whole.base <= 1000 && whole.length <= 1000 && cut <= whole.length
ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
    Owned::content(old(@whole)),
    separate(Owned::content(@result.left), Owned::content(@result.right)))
{
    transition { _ -> cut_now(whole, cut) }
    machine cut_now(whole: Region in Owned, cut: u64) -> Parts
    requires whole.base <= 1000 && whole.length <= 1000 && cut <= whole.length
    ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
        Owned::content(old(@whole)),
        separate(Owned::content(@result.left), Owned::content(@result.right)))
    {
        let left: Region in Owned = Region { base: whole.base, length: cut } as +Owned;
        let right: Region in Owned = Region { base: whole.base + cut, length: whole.length - cut } as +Owned;
        |drop|::drop(whole);
        Parts { left: left, right: right }
    }
}
machine main() {}"#;

fn with_nested_states() -> String {
    AUTHORED_INTERVAL_LAWS.replace("machine main() {}", NESTED_STATES)
}

#[test]
fn a_nested_state_conserves_the_content_its_body_returns() {
    let source = with_nested_states();
    for machine in ["hand_over", "split_later"] {
        let (accepted, report) = check_authored_law(&source, machine);
        assert!(accepted, "{machine}: {report}");
    }

    // Omitting the nested state's written conservation law leaves its casts
    // introducing content nothing transfers (no implicit local call summary).
    let unwritten = source.replace(
        "    machine cut_now(whole: Region in Owned, cut: u64) -> Parts\n    requires whole.base <= 1000 && whole.length <= 1000 && cut <= whole.length\n    ensures |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(\n        Owned::content(old(@whole)),\n        separate(Owned::content(@result.left), Owned::content(@result.right)))\n",
        "    machine cut_now(whole: Region in Owned, cut: u64) -> Parts\n    requires whole.base <= 1000 && whole.length <= 1000 && cut <= whole.length\n",
    );
    assert_ne!(unwritten, source);
    let (accepted, report) = check_authored_law(&unwritten, "split_later");
    assert!(
        !accepted && report.contains("fresh content needs an authorized introduction"),
        "{report}"
    );

    // A gap between the rebuilt pieces breaks the nested state's written law.
    let gapped = source.replace(
        "Region { base: whole.base + cut, length: whole.length - cut } as +Owned;\n        |drop|",
        "Region { base: whole.base + cut + 1, length: whole.length - cut } as +Owned;\n        |drop|",
    );
    assert_ne!(gapped, source);
    let (accepted, report) = check_authored_law(&gapped, "split_later");
    assert!(!accepted, "{report}");
}

#[test]
fn an_issuer_must_conserve_content_when_it_splits_a_claim() {
    let source = AUTHORED_INTERVAL_LAWS.replace(
        "domain Region::Owned;",
        "domain Region::Owned access |layout|::IssuedBy<|reflect|::callable(split)>;",
    );
    let (accepted, report) = check_authored_law(&source, "split");
    assert!(accepted, "{report}");

    let gapped = source.replace(
        "length: whole.length - cut } as +Owned",
        "length: 0 } as +Owned",
    );
    assert_ne!(gapped, source);
    let (accepted, report) = check_authored_law(&gapped, "split");
    assert!(
        !accepted && report.contains("interval pieces") && report.contains("no proof found"),
        "{report}"
    );

    let forged = source.replace(
        "machine main() {}",
        "machine main() { let root: Region in Owned = Region { base: 0, length: 1 } as +Owned; |drop|::drop(root); }",
    );
    let (accepted, report) = check_authored_law(&forged, "main");
    assert!(
        !accepted && report.contains("fresh content needs an authorized introduction"),
        "{report}"
    );
}

// A cast never mints content, even for a domain with no access policy or backing:
// the root must come from an admitted provider.
#[test]
fn a_cast_cannot_mint_the_root_of_a_content_domain() {
    let source = AUTHORED_INTERVAL_LAWS.replace(
        "machine main() {}",
        "machine main() {\n    let root: Region in Owned = Region { base: 10, length: 80 } as +Owned;\n    |drop|::drop(root);\n}",
    );
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("fresh content needs an authorized introduction")
            && !report.contains("internal compiler error"),
        "{report}"
    );
}

const INDEPENDENT_PARTITION: &str = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/measure.omg;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;
use {omega}/language/core/types/reflect.omg;
data Region [linear] access RegionAccess { base: u64; length: u64; }
RegionAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_consumers(@mutable plan, [|reflect|::callable(drop_region), |reflect|::callable(partition)]);
        |access|::auto_cleanup(@mutable plan, |reflect|::callable(drop_region));
        plan
    }
}
domain Region::First;
domain Region::Second;
machine First::content(region: @Region) -> |measure|::IntervalSet<|nat|::Nat>
satisfies |measure|::Measure<Region, |measure|::IntervalSet<|nat|::Nat>>::project {
    |measure|::IntervalSet { start: embed(region.base) as |nat|::Nat,
        end: (embed(region.base) + embed(region.length)) as |nat|::Nat }
}
machine Second::content(region: @Region) -> |measure|::IntervalSet<|nat|::Nat>
satisfies |measure|::Measure<Region, |measure|::IntervalSet<|nat|::Nat>>::project {
    |measure|::IntervalSet { start: embed(region.base) as |nat|::Nat,
        end: (embed(region.base) + embed(region.length)) as |nat|::Nat }
}
machine drop_region(region: Region) { let { base as _, length as _ } = region; }
data Parts { left: Region in First & Second; right: Region in First & Second; }
machine partition(whole: Region in First & Second, requested: u64) -> Parts
requires whole.base == 10 && whole.length == 48 && requested == 16
ensures
    |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
        First::content(old(@whole)),
        separate(First::content(@result.left), First::content(@result.right))
    ),
    |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(
        Second::content(old(@whole)),
        separate(Second::content(@result.left), Second::content(@result.right))
    )
{
    let { base, length } = whole;
    Parts { left: Region { base: base, length: requested } as +First +Second,
        right: Region { base: base + requested, length: length - requested } as +First +Second }
}
machine main() {}
"#;

// Independent qualifications conserve separately, so a split stating a law for
// `First` alone leaves `Second` content unaccounted for.
#[test]
fn opening_an_input_needs_a_law_for_each_independent_qualification() {
    let (output, report) = program::invoke(INDEPENDENT_PARTITION, &["--check"]);
    assert!(output.status.success(), "{report}");

    let second_law = "    ),\n    |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(\n        Second::content(old(@whole)),\n        separate(Second::content(@result.left), Second::content(@result.right))\n    )";
    assert!(INDEPENDENT_PARTITION.contains(second_law));
    let first_only = INDEPENDENT_PARTITION.replace(second_law, "    )");
    let (output, report) = program::invoke(&first_only, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("no conservation law of this machine accounts for")
            && !report.contains("not supported yet"),
        "{report}"
    );
}

const GENERIC_TRANSFER: &str = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/measure.omg;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/types/reflect.omg;
data Units {}
data Payload {}
data Region [linear] access |layout|::DroppedBy<|reflect|::callable(cleanup_region)> { amount: u64; }
machine cleanup_region(region: Region) { let Region { amount as _ } = move region; }
domain Region::Owned;
machine Owned::content(region: @Region) -> |measure|::Quantity<Units>
satisfies |measure|::Measure<Region, |measure|::Quantity<Units>>::project {
    |measure|::Quantity { magnitude: embed(region.amount) as Nat }
}
trait Transfer<T> {
    machine transfer(region: Region in Owned) -> Region in Owned
    ensures |proof|::Identity::<|measure|::Quantity<Units>>(
        Owned::content(old(@region)),
        Owned::content(@result)
    );
}
ConservingTransfer satisfies Transfer<Payload> {
    machine transfer(region: Region in Owned) -> Region in Owned
    { region }
}
machine main() {}"#;

// A generic trait's content guarantee propagates to each applied implementation,
// which must prove it even without restating it.
#[test]
fn a_generic_trait_carries_its_content_guarantee_to_each_implementation() {
    let (output, report) = program::invoke(GENERIC_TRANSFER, &["--check"]);
    assert!(output.status.success(), "{report}");
}

fn with_transfer_contract() -> String {
    let transfer = r#"use {omega}/language/core/proof/foundation.omg as proof;
public boundary trait Transfer {
        machine pass(input: Region in Owned) -> Region
        reaches none
        ensures result in Owned,
            |proof|::Identity::<|algebra|::Quantity<Bytes>>(
                Owned::measure(old(@input)), Owned::measure(@result))
;
    }
    "#;
    FIELD_PROJECTION.replace(
        "machine main() {}",
        &format!("{transfer}machine main() {{}}"),
    )
}

#[test]
fn an_admitted_content_guarantee_reopens_with_its_actual_input_and_result() {
    use semantic_vocabulary::{ContentPlaceVersion, ContentTerm, Proposition};
    use terminal_psi::TerminalMachineResult;
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "source-content-guarantee",
        false,
    )
    .unwrap();
    let artifact = scratch.path().join("transfer.psi");
    let (output, report) = program::invoke(
        &with_transfer_contract(),
        &[
            "psi",
            "inspect",
            "--machine",
            "retain",
            "--output",
            artifact.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(&artifact).unwrap();
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = saved.semantic_module();
    let projection = module
        .types
        .structural_domains
        .iter()
        .find(|domain| {
            module
                .identities
                .text(domain.identity)
                .is_some_and(|text| text.contains("Owned"))
        })
        .unwrap()
        .content_projection
        .as_ref()
        .unwrap();
    let (contract, equation) = module
        .execution
        .declaration_contracts
        .iter()
        .find_map(|contract| {
            contract
                .ensures
                .iter()
                .find_map(|clause| match &clause.proposition {
                    Proposition::ContentConservation(equation) => Some((contract, equation)),
                    _ => None,
                })
        })
        .expect("the public bodyless contract retains its actual equation");
    assert_eq!(equation.algebra(), &projection.algebra);
    let TerminalMachineResult::Structural(returned) = &contract.result else {
        panic!("structural result")
    };
    let [input] = contract.structural_parameters.as_slice() else {
        panic!("one structural input")
    };
    let mut observed = [equation.left(), equation.right()].map(|term| {
        let ContentTerm::Projection {
            projection: owner,
            subject,
        } = term
        else {
            panic!("one projection per side")
        };
        assert_eq!(*owner, projection.identity);
        assert!(subject.segments.is_empty());
        (subject.version, subject.root)
    });
    observed.sort();
    assert_eq!(
        observed,
        [
            (ContentPlaceVersion::Entry, input.place),
            (ContentPlaceVersion::Current, returned.place)
        ]
    );
}

#[test]
fn a_content_guarantee_cannot_borrow_an_unqualified_input_or_an_entry_result() {
    let declaration = with_transfer_contract();
    let unqualified = declaration.replace("pass(input: Region in Owned)", "pass(input: Region)");
    let (output, report) = program::invoke(&unqualified, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("exact qualification on its observed place"),
        "{report}"
    );
    let invalid_old =
        declaration.replace("Owned::measure(@result)", "Owned::measure(old(@result))");
    let (output, report) = program::invoke(&invalid_old, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("has no entry content"), "{report}");
}

const FORWARDER: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/memory/measure.omg;
use {omega}/language/core/math/nat.omg;
public data Span [linear] {
    base: address;
    length: u64;
}
public domain Span::Tracked;
public machine Tracked::measure(span: @Span) -> |measure|::IntervalSet<|nat|::Nat>
satisfies |measure|::Measure<Span, |measure|::IntervalSet<|nat|::Nat>>::project {
    |measure|::IntervalSet {
        start: embed(span.base) as |nat|::Nat,
        end: (embed(span.base) + embed(span.length)) as |nat|::Nat
    }
}
public boundary trait InnerTransfer {
    machine transfer(storage: Span in Span::Tracked) -> Span
    reaches none
    ensures result in Span::Tracked,
        |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(Tracked::measure(old(@storage)), Tracked::measure(@result))
    crashes? Trap crashes? Abort;
}
public boundary trait Move {
    machine pass(storage: Span in Span::Tracked) -> Span
    reaches none
    ensures result in Span::Tracked,
        |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(Tracked::measure(old(@storage)), Tracked::measure(@result))
    crashes? Trap crashes? Abort;
}
machine forward(input: Span in Span::Tracked) -> Span
ensures
    result in Span::Tracked,
    |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(Tracked::measure(old(@input)), Tracked::measure(@result))
crashes? Trap crashes? Abort
{ CALL(input) }
machine main() {}"#;

#[test]
fn a_boundary_call_composes_the_declared_interval_law_at_its_normal_result() {
    use semantic_vocabulary::{ContentPlaceVersion, ContentTerm};
    use terminal_psi::{BoundaryContentGuarantee, OperationKind};

    let mut source = FORWARDER.replace("CALL", "Move::pass");
    source.push_str(r#"
machine keep(storage: Span in Span::Tracked) -> Span
satisfies Move::pass
reaches none
ensures result in Span::Tracked,
    |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(Tracked::measure(old(@storage)), Tracked::measure(@result))
crashes? Trap crashes? Abort
{ InnerTransfer::transfer(storage) }
Keeper satisfies Move { Move::pass = keep; }
"#);
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "boundary-content-call",
        false,
    )
    .unwrap();
    let artifact = scratch.path().join("forward.psi");
    let (command_output, report) = program::invoke(
        &source,
        &[
            "psi",
            "inspect",
            "--machine",
            "forward",
            "--output",
            artifact.to_str().unwrap(),
        ],
    );
    assert!(command_output.status.success(), "{report}");
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(artifact).unwrap())
            .unwrap();
    let module = saved.semantic_module();
    let [provider] = module.interfaces.provider_candidates.as_slice() else {
        panic!("one provider for the authored Move boundary")
    };
    let ordinal = module
        .machines
        .iter()
        .position(|machine| {
            module.entry == Some(terminal_psi::TargetMachineCallable::Machine(machine.id))
        })
        .unwrap();
    let machine = &module.machines[ordinal];
    let [row] = machine.content_partition_compositions.as_slice() else {
        panic!("one authored normal equation")
    };
    let operation = machine.operation(row.producer_operation).unwrap();
    let OperationKind::BoundaryCall {
        boundary,
        structural_arguments,
        completion_receipts,
        ..
    } = &operation.kind
    else {
        panic!("ordinary boundary call")
    };
    assert_eq!(*boundary, provider.boundary);
    let declaration = module.boundary_machine(*boundary).unwrap();
    let [BoundaryContentGuarantee::Conservation(law)] = declaration.content_guarantees.as_slice()
    else {
        panic!("declared interval law")
    };
    let [receipt] = completion_receipts.as_slice() else {
        panic!("one consumed input")
    };
    let [input] = structural_arguments.as_slice() else {
        panic!("one owned argument")
    };
    let result = operation.result.as_structural().unwrap();
    assert_eq!(row.source_report_fingerprint, law.report_fingerprint);
    assert_eq!(row.source, law.conservation);
    assert_eq!(row.input_claims, [receipt.claim]);
    assert_eq!(result.claims.len(), 1);
    let [
        ContentTerm::Projection {
            projection: left,
            subject: left_subject,
        },
        ContentTerm::Projection {
            projection: right,
            subject: right_subject,
        },
    ] = [row.derived.left(), row.derived.right()]
    else {
        panic!("two projections")
    };
    assert_eq!(left, right);
    assert_eq!(
        (left_subject.version, right_subject.version),
        (ContentPlaceVersion::Current, ContentPlaceVersion::Current)
    );
    let mut roots = [input.place, result.place];
    roots.sort_unstable();
    assert_eq!([left_subject.root, right_subject.root], roots);
    let receive = |module: &terminal_psi::TerminalModule| {
        let bytes = terminal_codec::encode_module(module).expect("the rows are encodable");
        terminal_codec::decode_module(&bytes)
    };
    receive(module).expect("the receiver admits the provider and its caller");

    let mut forged = module.clone();
    forged.machines[ordinal].content_partition_compositions[0].input_claims =
        vec![result.claims[0].claim];
    assert!(receive(&forged).is_err());
    forged.machines[ordinal].content_partition_compositions[0] = row.clone();
    forged.machines[ordinal].content_partition_compositions[0].substitutions[0]
        .target
        .root = result.place;
    assert!(receive(&forged).is_err());
    forged.machines[ordinal]
        .content_partition_compositions
        .clear();
    assert!(receive(&forged).is_err());

    // A provider must declare the boundary's equation even when its body preserves the input.
    let body = module
        .machines
        .iter()
        .position(|machine| machine.id == provider.candidate)
        .unwrap();
    let mut missing_law = module.clone();
    missing_law.machines[body]
        .contract
        .ensures
        .retain(|clause| {
            !matches!(
                clause.proposition,
                semantic_vocabulary::Proposition::ContentConservation(_)
            )
        });
    assert!(receive(&missing_law).is_err());
    // Leave the provider's promise and the caller's receipts intact. Its own call
    // can no longer establish that promise once the called boundary loses its law.
    let mut unproved_return = module.clone();
    let machine_for_provider = &module.machines[body];
    let [composition] = machine_for_provider
        .content_partition_compositions
        .as_slice()
    else {
        panic!("one transfer inside the provider")
    };
    let OperationKind::BoundaryCall {
        boundary: transfer, ..
    } = machine_for_provider
        .operation(composition.producer_operation)
        .unwrap()
        .kind
    else {
        panic!("provider forwards through a boundary")
    };
    assert_ne!(transfer, provider.boundary);
    let called = unproved_return
        .interfaces
        .boundary_machines
        .iter_mut()
        .find(|row| row.id == transfer)
        .unwrap();
    called
        .content_guarantees
        .retain(|law| !matches!(law, BoundaryContentGuarantee::Conservation(_)));
    unproved_return.machines[body]
        .content_partition_compositions
        .clear();
    assert!(receive(&unproved_return).is_err());
}

#[test]
fn counted_exchange_preserves_the_total_and_the_distinct_claims() {
    let source =
        include_str!("../../../fixtures/contracts/pass/counted_quantity_partition/main.omg");
    let inspect = ["psi", "inspect", "--machine", "redistribute"];
    let (output, report) = program::invoke(source, &inspect);
    assert!(output.status.success(), "{report}");

    // The content law is written first, while the published contract holds
    // ordinary guarantees before content laws. Refusals name the authored law.
    let mixed = source
        .replace("ensures |proof|", "ensures\n    |proof|")
        .replace(
            "Owned::measure(@result.high)))",
            "Owned::measure(@result.high))),\n    result.low.count == 2u64",
        );
    let (output, report) = program::invoke(&mixed, &inspect);
    assert!(output.status.success(), "{report}");
    let law_line = mixed
        .lines()
        .position(|line| line.contains("|proof|::Identity"))
        .unwrap()
        + 1;
    for magnitude in [5, 7] {
        let wrong = mixed.replace("count: 6u64", &format!("count: {magnitude}u64"));
        let (output, report) = program::invoke(&wrong, &inspect);
        assert!(
            !output.status.success()
                && report.contains("total magnitude")
                && report.contains("no proof found")
                && report.contains(&format!("main.omg:{law_line}:")),
            "{report}"
        );
    }

    let unclaimed = source.replace("Bundle [linear]", "Bundle");
    let (output, report) = program::invoke(&unclaimed, &inspect);
    assert!(
        !output.status.success() && report.contains("original content claim"),
        "{report}"
    );

    let duplicate = source.replace("old(@right)", "old(@left)");
    let (output, report) = program::invoke(&duplicate, &inspect);
    assert!(!output.status.success(), "{report}");
}

// A forwarder restates the interval law declared on `InnerTransfer::transfer`
// or a user boundary; calling a lawless boundary leaves its own promise unproved.
#[test]
fn a_forwarder_restates_the_interval_law_its_boundary_call_declares() {
    let core = FORWARDER.replace("CALL", "InnerTransfer::transfer");
    let (output, report) = program::invoke(&core, &["--check"]);
    assert!(output.status.success(), "{report}");
    let declared = FORWARDER.replace("CALL", "Move::pass");
    let (output, report) = program::invoke(&declared, &["--check"]);
    assert!(output.status.success(), "{report}");

    let lawless = declared.replace(
        ",\n        |proof|::Identity::<|measure|::IntervalSet<|nat|::Nat>>(Tracked::measure(old(@storage)), Tracked::measure(@result))",
        "",
    );
    assert_ne!(lawless, declared);
    let (output, report) = program::invoke(&lawless, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("declares no unchanged projection for its result"),
        "{report}"
    );
}
