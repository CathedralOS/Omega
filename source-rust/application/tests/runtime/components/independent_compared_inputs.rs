#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::{project, reject_unranked_wait};
use std::{fs, path::Path};

#[test]
fn comparing_a_resident_with_a_pivot_does_not_rank_a_retry() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_compared_inputs");
    let read = |file: &str| fs::read_to_string(fixture.join(file)).unwrap();
    let application_source = read("application/main.omg");
    let scratch = project::stage(
        "independent-compared-inputs",
        &[
            ("supplier/main.omg", &read("supplier/main.omg")),
            ("supplier/build.omg", &read("supplier/build.omg")),
            ("application/build.omg", &read("application/build.omg")),
        ],
    );
    let application = scratch.path().join("application");
    for (requirement, wait_predicate, actual, example) in [
        ("", "sampled < pivot", "pivot", "1, 4, 9"),
        ("", "pivot > sampled", "pivot", "1, 4, 9"),
        ("", "sampled >= pivot", "pivot", "1, 4, 9"),
        ("", "sampled < pivot", "other", "1, 4, 9"),
        (
            " requires input != pivot",
            "sampled == pivot",
            "pivot",
            "1, 4, 9",
        ),
        (
            " requires input == pivot",
            "sampled == pivot",
            "pivot",
            "4, 4, 9",
        ),
        (
            " requires input >= pivot",
            "sampled < pivot",
            "pivot",
            "8, 4, 9",
        ),
    ] {
        let source = application_source
            .replace("sampled < pivot", wait_predicate)
            .replace("wait(@signal, pivot)", &format!("wait(@signal, {actual})"))
            .replace("{\n    mutable", &format!("{requirement} {{\n    mutable"))
            .replace("work(1, 4, 9);", &format!("work({example});"));
        reject_unranked_wait(&application, &source);
    }
}
