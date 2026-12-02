use super::program;
use platform_custody::temporary_directory::TemporaryDirectory;
use semantic_vocabulary::{Proposition, ScalarTerm};

#[test]
fn a_saved_wrapper_guarantees_the_value_of_its_second_shared_input() {
    let source = r#"
public data ReadWord = machine(word: @u64) -> u64 reaches none;

machine second<const F: ReadWord>(first: @u64, second_word: @u64) -> u64
ensures F::ensures(second_word, result)
reaches none {
    F(second_word)
}

machine read_word(word: @u64) -> u64 ensures result == $word reaches none { $word }

machine main() crashes? Trap {
    let first: u64 = 7u64;
    let later: u64 = 29u64;
    let value: u64 = second::<read_word>(@first, @later);
    transition value == 29u64 { true -> done(), _ -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    let consumer = TemporaryDirectory::create("saved-borrowed-callback-result", false).unwrap();
    let path = consumer.path().join("wrapper.psi");
    // invoke stages the source in a separate directory and drops it on return.
    let (producer, report) = program::invoke(source, &["--emit-psi", path.to_str().unwrap()]);
    assert!(producer.status.success(), "{report}");
    let manifest = report
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .expect("producer reports its manifest");
    let saved =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(path).unwrap())
            .expect("fresh consumer admits the saved program");
    assert_eq!(saved.manifest().identity().to_string(), manifest);
    let mut wrappers =
        saved.semantic_module().machines.iter().filter(|machine| {
            machine.parameter_order.len() == 2 && machine.result.scalar().is_some()
        });
    let wrapper = wrappers.next().expect("the published two-input wrapper");
    assert!(wrappers.next().is_none());
    let second_place = wrapper.structural_parameters[1].place;
    let result = wrapper.result.scalar().unwrap().id;
    let reads_second = |value: &ScalarTerm, field: &ScalarTerm| {
        matches!(value, ScalarTerm::Value { id, .. } if *id == result)
            && matches!(field, ScalarTerm::IntegerField { root, path, .. } if *root == second_place && path.is_empty())
    };
    assert!(
        wrapper.ensures.iter().any(|clause| matches!(
            &clause.proposition,
            Proposition::Equal(left, right) if reads_second(left, right) || reads_second(right, left)
        )),
        "saved wrapper lost the selected callback guarantee: {:?}", wrapper.ensures
    );

    let replay = program::project::omega(
        consumer.path(),
        &[
            "run",
            "--trusted-artifact",
            manifest,
            "--outputs",
            "observed",
            "wrapper.psi",
        ],
    );
    assert!(replay.status.success(), "{replay:?}");
    assert_eq!(
        std::fs::read_to_string(consumer.path().join("observed/termination.tsv")).unwrap(),
        "psi\treturn\n"
    );
}
