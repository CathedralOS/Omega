//! Explicit bit placements keep the declared scalar width across construction,
//! native execution, and independent reception of the saved layout.
#[path = "support/declared_exit.rs"]
mod declared_exit;
use declared_exit::project;
use semantic_vocabulary::{AuthoredBitFragments, AuthoredFieldStorage};
use terminal_codec::{CanonicalTerminalArtifact, ClosedTerminalModule};

const SOURCE: &str = include_str!("fixtures/layouts/run/fragmented_record/main.omg");
const BUILD: &str = include_str!("fixtures/layouts/run/fragmented_record/build.omg");

#[test]
fn split_bits_share_a_byte_and_preserve_their_neighbors_in_native_and_saved_psi() {
    let artifact = project::stage("fragmented-header-psi", &[]);
    let path = artifact.path().join("header.psi");
    {
        let source = project::stage(
            "fragmented-header-source",
            &[
                ("main.omg", SOURCE),
                ("build.omg", BUILD),
                ("expected_native_exit.txt", "0"),
            ],
        );
        declared_exit::assert_declared_exit(source.path(), "build.omg");
        let output = project::omega(
            source.path(),
            &[
                "--emit-psi",
                path.to_str().unwrap(),
                "--target",
                target::TargetProfile::host().target_name(),
                "build.omg",
            ],
        );
        assert!(output.status.success(), "{output:?}");
    }
    let saved = CanonicalTerminalArtifact::from_bytes(&std::fs::read(&path).unwrap()).unwrap();
    let module = saved.semantic_module();
    let target = target::TargetProfile::host().target_name();
    let mut matching = module
        .layouts
        .target_layout_applications
        .iter()
        .flat_map(|application| &application.realizations)
        .filter(|realization| {
            realization.target == target
                && realization
                    .fields
                    .iter()
                    .any(|field| matches!(field.storage, AuthoredFieldStorage::Fragmented(_)))
        });
    let realization = matching.next().expect("saved Header layout");
    assert!(matching.next().is_none());
    assert_eq!(
        (
            realization.storage.byte_size,
            realization.storage.byte_alignment
        ),
        (2, 1)
    );
    let member = |number| {
        let field = realization
            .schema_argument
            .fields
            .iter()
            .find(|field| field.identity == Some(number))
            .unwrap()
            .record_field;
        &realization
            .fields
            .iter()
            .find(|placed| placed.field == field)
            .unwrap()
            .storage
    };
    let fragments = |number| {
        let AuthoredFieldStorage::Fragmented(recipe) = member(number) else {
            panic!("field {number} has a fragment recipe")
        };
        recipe
            .fragments()
            .iter()
            .map(|bit| {
                (
                    bit.container_byte_offset,
                    bit.container_width_bits,
                    bit.destination_lsb,
                    bit.source_lsb,
                    bit.width,
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(fragments(1), [(0, 8, 5, 1, 2), (0, 8, 7, 0, 1)]);
    assert_eq!(fragments(2), [(0, 8, 0, 0, 5)]);
    assert_eq!(member(3), &AuthoredFieldStorage::Direct { byte_offset: 1 });
    let run = project::omega(artifact.path(), &["run", "--target", target, "header.psi"]);
    let (ok, stderr) = project::status(&run);
    assert!(
        ok && stderr.lines().any(|line| line == "Psi exit 0"),
        "{run:?}"
    );

    // Both narrow fields use the low eight bits of one 16-bit transfer. Its
    // physical byte changes with the target, as does the safe marker offset.
    for (little, packed_byte) in [(true, 0), (false, 1)] {
        for marker in [packed_byte, 1 - packed_byte] {
            let mut received = module.clone();
            for application in &mut received.layouts.target_layout_applications {
                for input in &mut application.target_inputs {
                    input.little_endian = little;
                }
                for realization in &mut application.realizations {
                    realization.little_endian = little;
                    for field in &mut realization.fields {
                        match &mut field.storage {
                            AuthoredFieldStorage::Direct { byte_offset } => *byte_offset = marker,
                            AuthoredFieldStorage::Fragmented(recipe) => {
                                *recipe = AuthoredBitFragments::new(
                                    recipe.fragments().iter().copied().map(|mut part| {
                                        part.container_width_bits = 16;
                                        part
                                    }),
                                );
                            }
                            _ => panic!("unexpected Header field storage"),
                        }
                    }
                }
            }
            let encoded = ClosedTerminalModule::new(received).unwrap();
            let reopened = ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes());
            if marker == packed_byte {
                assert!(
                    reopened
                        .unwrap_err()
                        .to_string()
                        .contains("destination bits overlap")
                );
            } else {
                reopened.expect("whole field shares the container but occupies disjoint bits");
            }
        }
    }

    let mut corrupt = module.clone();
    let recipe = corrupt
        .layouts
        .target_layout_applications
        .iter_mut()
        .flat_map(|application| &mut application.realizations)
        .flat_map(|layout| &mut layout.fields)
        .find_map(|field| match &mut field.storage {
            AuthoredFieldStorage::Fragmented(recipe) if recipe.fragments().len() == 2 => {
                Some(recipe)
            }
            _ => None,
        })
        .unwrap();
    *recipe = AuthoredBitFragments::new([recipe.fragments()[0]]);
    let encoded =
        ClosedTerminalModule::new(corrupt).expect("a missing fragment still has a wire encoding");
    let refusal = ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes()).unwrap_err();
    assert!(
        refusal.to_string().contains("fragment source ranges"),
        "{refusal}"
    );
}

#[test]
fn fixed_placements_cover_declared_bits_and_refuse_destination_overlap() {
    // Keep the same layout and store; a refinement changes the legal values only.
    let refined = SOURCE
        .replace(
            "public data Header",
            "domain u8::Mode requires self <= 7u8;\npublic data Header",
        )
        .replace("mode: u3;", "mode: u8 in Mode;")
        .replace("= 5u3;", "= 5u8 as +Mode;")
        .replace("= 2u3;", "= 2u8 as +Mode;")
        .replace("header.mode == 5u3", "(header.mode as -Mode) == 5u8")
        .replace("header.mode == 2u3", "(header.mode as -Mode) == 2u8");
    let fixtures = [
        (
            refined.clone(),
            "fragment source ranges do not tile the declaration representation",
        ),
        (
            SOURCE.replace("At { offset: 1 }", "At { offset: 0 }"),
            "overlap",
        ),
        (
            SOURCE.replace("destination_lsb: 7", "destination_lsb: 4"),
            "overlap",
        ),
        (
            SOURCE.replace("source_lsb: 1, width: 2", "source_lsb: 0, width: 2"),
            "fragment source ranges have a gap or overlap",
        ),
        (
            SOURCE.replace("destination_lsb: 7", "destination_lsb: 8"),
            "invalid transfer container or destination",
        ),
        (
            SOURCE.replace("schema.fields[2].key", "schema.fields[0].key"),
            "mixes or repeats whole-field placements",
        ),
        (
            SOURCE.replace("entry_count: 4", "entry_count: 2"),
            "fragment source ranges",
        ),
        (
            SOURCE
                .replace("channel: u5", "channel: u4")
                .replace("27u5", "11u4")
                .replace("source_lsb: 0, width: 5", "source_lsb: 0, width: 4"),
            "shared byte view lacks complete readable bit coverage",
        ),
    ];
    for (source, expected) in fixtures {
        let program = project::stage(
            "invalid-fragmented-header",
            &[("main.omg", &source), ("build.omg", BUILD)],
        );
        let check = project::omega(program.path(), &["--check", "build.omg"]);
        let (ok, stderr) = project::status(&check);
        assert!(!ok && stderr.contains(expected), "{expected}: {check:?}");
    }
    let complete = refined
        .replace(
            "destination_lsb: 5, source_lsb: 1, width: 2",
            "destination_lsb: 1, source_lsb: 1, width: 7",
        )
        .replace(
            "container: 0, container_width: 8, destination_lsb: 0, source_lsb: 0, width: 5",
            "container: 2, container_width: 8, destination_lsb: 0, source_lsb: 0, width: 5",
        )
        .replace(
            "destination_lsb: 7, source_lsb: 0",
            "destination_lsb: 0, source_lsb: 0",
        )
        .replace("size_fixed: 2", "size_fixed: 3")
        .replace("    let bytes: @[u8; 2] = @header as @[u8; 2];\n", "")
        .replace("            && bytes[0] == 59u8 && bytes[1] == 166u8 ", " ");
    let source = project::stage(
        "full-width-refined-header",
        &[
            ("main.omg", &complete),
            ("build.omg", BUILD),
            ("expected_native_exit.txt", "0"),
        ],
    );
    declared_exit::assert_declared_exit(source.path(), "build.omg");
}
