#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::{project, reject_unranked_wait};
use std::{fs, path::Path};

#[test]
fn neither_selector_requirements_nor_aliasing_rank_a_retry() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_conditional_store");
    let read = |file: &str| fs::read_to_string(fixture.join(file)).unwrap();
    let application = read("application/main.omg");
    let supplier = read("supplier/main.omg");
    let application_build = read("application/build.omg");
    let supplier_build = read("supplier/build.omg");
    for (parameter_type, comparison, first, other, yes, no) in [
        ("u32", "choose == 7", "choose == 7", "choose != 7", "7", "8"),
        (
            "bool8",
            "choose",
            "choose == true",
            "choose == false",
            "true",
            "false",
        ),
    ] {
        let supplier = supplier
            .replace("choose: u32", &format!("choose: {parameter_type}"))
            .replace("choose == 7", comparison)
            .replace(
                "choose != 7",
                if parameter_type == "bool8" {
                    "!choose"
                } else {
                    "choose != 7"
                },
            );
        let scratch = project::stage(
            "conditional-provider-store",
            &[
                ("supplier/main.omg", &supplier),
                ("supplier/build.omg", &supplier_build),
                ("application/build.omg", &application_build),
            ],
        );
        for (requirement, actual, entry_argument) in [
            (first, "@right", yes),
            (other, "@right", no),
            ("", "@right", yes),
            ("", "@left", yes),
        ] {
            let mut source = application
                .replace("choose: u32", &format!("choose: {parameter_type}"))
                .replace("@right, choose", &format!("{actual}, choose"))
                .replace("work(7)", &format!("work({entry_argument})"));
            if !requirement.is_empty() {
                source = source.replacen(
                    "reaches |signals|::Clear terminates? {",
                    &format!("reaches |signals|::Clear requires {requirement} terminates? {{"),
                    1,
                );
            }
            let application_directory = scratch.path().join("application");
            reject_unranked_wait(&application_directory, &source);
        }
    }
}
