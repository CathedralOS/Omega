#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::{project, reject_unranked_wait};
use std::{fs, path::Path};

#[test]
fn conditional_writes_do_not_rank_a_retry() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_guarded_word");
    let read = |file: &str| fs::read_to_string(fixture.join(file)).unwrap();
    let application = read("application/main.omg");
    let supplier = read("supplier/main.omg");
    for (name, condition, on_match, otherwise) in [
        (
            "rewrite input",
            "input == 1",
            "0",
            "signal.word.store(input, Publish);",
        ),
        ("keep prior input", "input == 1", "0", ""),
        ("wrong comparison", "input == 0", "0", ""),
        (
            "held by own branch",
            "input == 1",
            "input",
            "signal.word.store(1, Publish);",
        ),
        (
            "held on each arm",
            "input == 1",
            "1",
            "signal.word.store(1, Publish);",
        ),
    ] {
        let supplier = supplier
            .replace("input == 1", condition)
            .replace("signal.word.store(input, Publish);", otherwise)
            .replace("store(0, Publish)", &format!("store({on_match}, Publish)"));
        let supplier = if on_match == "input" {
            supplier
                .replace("clear(signal)", "clear(signal, input)")
                .replace(
                    "clear(signal: @Signal)",
                    "clear(signal: @Signal, input: u32)",
                )
        } else {
            supplier
        };
        let scratch = project::stage(
            "guarded-word-effects",
            &[
                ("supplier/main.omg", &supplier),
                ("supplier/build.omg", &read("supplier/build.omg")),
                ("application/build.omg", &read("application/build.omg")),
            ],
        );
        let application_directory = scratch.path().join("application");
        reject_unranked_wait(&application_directory, &application);
        if name == "keep prior input" {
            let source = application
                .replace("work(input: u32)", "work(input: u32, selector: u32)")
                .replace("normalize(@signal, input)", "normalize(@signal, selector)")
                .replace("work(1)", "work(1, 0)");
            reject_unranked_wait(&application_directory, &source);
        }
    }
}
