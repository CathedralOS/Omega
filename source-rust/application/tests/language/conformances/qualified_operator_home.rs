// Verifies that domain-qualified operators keep their declaring module's visibility,
// access-plan restrictions, and result predicates when invoked across packages.

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::{path::Path, process::Output};

fn stage_customer() -> TemporaryDirectory {
    let fixture = support::repository_root().join(
        "source-rust/subsystems/compiler/tests/fixtures/operators/run/qualified_operator_home",
    );
    let scratch = TemporaryDirectory::create("qualified-operator-home", false).unwrap();
    for file in [
        "app/build.omg",
        "app/main.omg",
        "provider/build.omg",
        "provider/main.omg",
        "provider/operations/operations.omg",
        "provider/units/units.omg",
    ] {
        let target = scratch.path().join(file);
        std::fs::create_dir_all(target.parent().unwrap()).unwrap();
        std::fs::copy(fixture.join(file), target).unwrap();
    }
    scratch
}

fn run(scratch: &Path) -> Output {
    project::omega(
        &scratch.join("app"),
        &["run", "--target", "linux_x86_64", "build.omg"],
    )
}

#[test]
fn domain_operators_keep_their_declaring_module_and_visibility() {
    let scratch = stage_customer();
    let public = run(scratch.path());
    assert!(public.status.success(), "{public:?}");

    let declaration = scratch.path().join("provider/main.omg");
    let source = std::fs::read_to_string(&declaration).unwrap();
    let private = source.replacen("public machine +", "machine +", 1);
    assert_ne!(private, source);
    std::fs::write(declaration, private).unwrap();
    let refused = run(scratch.path());
    assert!(!refused.status.success(), "{refused:?}");
    let report = String::from_utf8(refused.stderr).unwrap();
    assert!(report.contains("with no declared `+`"), "{report}");
    let source = std::fs::read_to_string(scratch.path().join("app/main.omg")).unwrap();
    let (index, line) = source
        .lines()
        .enumerate()
        .find(|(_, line)| line.contains("distance_left + distance_right"))
        .unwrap();
    let location = format!("main.omg:{}:{}", index + 1, line.find('+').unwrap() + 1);
    assert!(report.contains(&location), "{report}");
}

#[test]
fn selecting_a_domain_operator_preserves_its_issuer_reader_and_writer_restrictions() {
    let scratch = stage_customer();
    let units = scratch.path().join("provider/units/units.omg");
    let permitted = std::fs::read_to_string(&units).unwrap();
    for (setting, narrowed, reason) in [
        (
            "|layout|::Issuance::Unrestricted",
            "|layout|::Issuance::Only { routes: [|reflect|::callable(stamp)] }",
            "not one of the domain's establishment routes",
        ),
        (
            "        plan\n",
            "        |access|::allow_readers(@mutable plan, |layout|::AccessRegion::Subject { schema: schema }, []);\n        plan\n",
            "not allowed to read",
        ),
        (
            "        plan\n",
            "        |access|::allow_writers(@mutable plan, |layout|::AccessRegion::Subject { schema: schema }, []);\n        plan\n",
            "not allowed to write",
        ),
    ] {
        let restricted = permitted.replacen(setting, narrowed, 1);
        assert_ne!(restricted, permitted);
        std::fs::write(&units, restricted).unwrap();
        let refused = run(scratch.path());
        assert!(!refused.status.success(), "{refused:?}");
        let report = String::from_utf8(refused.stderr).unwrap();
        assert!(
            report
                .lines()
                .any(|line| line.contains(reason) && line.contains("Ticket::Stamped::combine")),
            "{report}"
        );
    }
}

#[test]
fn operator_independent_composition_and_predicate_result_overloads_run_across_packages() {
    let scratch = stage_customer();
    let units_path = scratch.path().join("provider/units/units.omg");
    let provider_main_path = scratch.path().join("provider/main.omg");
    let provider_operations_path = scratch.path().join("provider/operations/operations.omg");
    let application_main_path = scratch.path().join("app/main.omg");
    let base_units = std::fs::read_to_string(&units_path).unwrap();
    std::fs::write(&provider_main_path, "use units/units.omg;\n").unwrap();
    std::fs::write(&provider_operations_path, "// unused in this test\n").unwrap();

    let extra_units = r#"
public machine + Distance::add(
    left: u32 in Distance,
    right: u32 in Distance
) -> u32 in Distance {
    ((left as -Distance) +% (right as -Distance)) as +Distance
}
public domain u32::Positive requires self > 0;
public domain u32::NonZero requires self >= 1;
public machine choose(value: u32) -> u32 in Positive
requires value > 0
{ value as +Positive }
public machine choose(value: u32) -> u32 in NonZero
requires value >= 1
{ value as +NonZero }
public machine + Span::add_distance(
    left: u32 in Distance & Span,
    right: u32 in Distance & Span
) -> u32 in Distance & Span {
    ((left as -Distance -Span) +% (right as -Distance -Span)) as +Distance +Span
}
"#;
    let comparison_operator = r#"
public machine > Positive::greater(left: u32 in Positive, right: u32) -> bool8 {
    (left as -Positive) > right
}
"#;
    let application_main = r#"
use {measure}/units/units.omg;

machine pass_combined(value: u32 in |units|::u32::Distance & |units|::u32::Span)
    -> u32 in |units|::u32::Distance & |units|::u32::Span
{
    value
}

machine main() crashes? Trap {
    let left: u32 in |units|::u32::Distance & |units|::u32::Span =
        pass_combined(4u32 as + |units|::u32::Distance + |units|::u32::Span);
    let right: u32 in |units|::u32::Distance & |units|::u32::Span =
        9u32 as + |units|::u32::Distance + |units|::u32::Span;
    let combined: u32 in |units|::u32::Distance & |units|::u32::Span = left + right;
    let positive: u32 in |units|::u32::Positive = |units|::choose(7u32);
    let nonzero: u32 in |units|::u32::NonZero = |units|::choose(11u32);
    transition (combined as - |units|::u32::Distance - |units|::u32::Span) == 13u32
        && (positive as - |units|::u32::Positive) == 7u32
        && (nonzero as - |units|::u32::NonZero) == 11u32
    {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;

    // 1. Two operator-owning qualifications compose and predicate result overloads
    //    select cleanly across packages, both before and after adding a comparison.
    std::fs::write(&application_main_path, application_main).unwrap();
    for suffix in ["", comparison_operator] {
        std::fs::write(
            &units_path,
            format!("{base_units}\n{extra_units}\n{suffix}"),
        )
        .unwrap();
        let output = run(scratch.path());
        assert!(
            output.status.success(),
            "expected Psi exit 0, got: {output:?}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    // 2. A false result predicate rejects independently of successful operator selection.
    let bad_predicate = r#"
public domain u32::Small requires self < 5;
public machine + Small::bad_add(
    left: u32 in Distance & Small,
    right: u32 in Distance & Small
) -> u32 in Distance & Small {
    ((left as -Distance -Small) +% (right as -Distance -Small)) as +Distance +Small
}
"#;
    let bad_main = r#"
use {measure}/units/units.omg;

machine main() {
    let left: u32 in |units|::u32::Distance & |units|::u32::Small =
        3u32 as + |units|::u32::Distance + |units|::u32::Small;
    let right: u32 in |units|::u32::Distance & |units|::u32::Small =
        4u32 as + |units|::u32::Distance + |units|::u32::Small;
    let _sum: u32 in |units|::u32::Distance & |units|::u32::Small = left + right;
}
"#;
    std::fs::write(
        &units_path,
        format!("{base_units}\n{extra_units}\n{bad_predicate}"),
    )
    .unwrap();
    std::fs::write(&application_main_path, bad_main).unwrap();
    let refused = run(scratch.path());
    assert!(
        !refused.status.success(),
        "false result predicate must reject independently of operator selection"
    );
}
