#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::{project, reject_unranked_wait};
use std::{fs, path::Path};

#[test]
fn independent_stores_allow_explicit_polling_but_cannot_rank_retries() {
    let (producer, producer_build, consumer, consumer_build) = sources();
    for (provider, second, stuck) in [
        ("OrderedWrites", "@right", false),
        ("OrderedWrites", "@left", true),
        ("WrongField", "@right", true),
        ("NoWrites", "@right", true),
    ] {
        let source = consumer.replace("@right, 1, input", &format!("{second}, 1, input"));
        let project = project::stage(
            "independent-atomic-store",
            &[
                ("supplier/main.omg", &producer),
                ("supplier/build.omg", &producer_build),
                ("application/main.omg", &source),
                (
                    "application/build.omg",
                    &consumer_build.replace("OrderedWrites", provider),
                ),
            ],
        );
        let root = project.path().join("application");
        reject_unranked_wait(&root, &source);
        if stuck {
            continue;
        }
        project::write(&root, &[("main.omg", &source)]);
        let (command_succeeded, report) = project::status(&project::omega(
            &root,
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--build-dir",
                "out",
                "build.omg",
            ],
        ));
        assert!(command_succeeded, "{report}");
        let listing = fs::read_to_string(root.join("out/omega-components.tsv")).unwrap();
        assert!(listing.contains(".so"), "{listing}");
        project::assert_native_returns(&root.join("out/viewer"), provider);
    }
}

fn sources() -> (String, String, String, String) {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_store");
    let read = |name: &str| fs::read_to_string(fixture.join(name)).unwrap();
    (
        read("supplier/main.omg"),
        read("supplier/build.omg"),
        read("application/main.omg"),
        read("application/build.omg"),
    )
}

#[test]
fn repeated_stores_and_an_entry_requirement_do_not_rank_a_retry() {
    let (mut producer, producer_build, consumer, consumer_build) = sources();
    // Fourteen declarations denote 16,384 calls to write the same word. The
    // receipt must depend on the checked helper graph and its final store.
    let mut helper_name = String::from("set_word");
    for level in 0..14 {
        let next = format!("set_twice_{level}");
        producer.push_str(&format!(
            "\nmachine {next}(signal: @Signal, input: u32) {{ {helper_name}(signal, input); {helper_name}(signal, input); }}"
        ));
        helper_name = next;
    }
    producer = producer.replace(
        "set_word(first, input);",
        &format!("{helper_name}(first, input);"),
    );
    let scratch = project::stage(
        "symbolic-independent-atomic-store",
        &[
            ("supplier/main.omg", &producer),
            ("supplier/build.omg", &producer_build),
            ("application/build.omg", &consumer_build),
        ],
    );
    let application_directory = scratch.path().join("application");
    for (alias, has_requirement) in [(false, true), (true, true), (false, false)] {
        let mut source = consumer.clone();
        if alias {
            source = source.replace("@right, 1, input", "@left, 1, input");
        }
        if !has_requirement {
            source = source.replace("requires input != 1", "");
        }
        reject_unranked_wait(&application_directory, &source);
    }
}
