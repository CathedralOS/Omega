//! A caller imports the domain, while each operator runs in its declaring module.

#[path = "support/project.rs"]
mod project;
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
    assert!(report.contains("no operator `+` is declared"), "{report}");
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
