#[test]
fn a_dispatch_field_uses_the_data_parameters_declared_implementation() {
    let source = r#"
        trait Tag<T> { machine mark(); }
        Selected satisfies Tag<bool> { machine mark() {} }
        data Holder<T, Policy satisfies Tag<T>> [copy] { flag: T; }
        machine project(holder: Holder<bool, Selected>) -> bool {
            transition holder.flag { true -> yes(), false -> no() }
            machine yes() -> bool { true }
            machine no() -> bool { false }
        }
    "#;
    let check = |text| crate::qualified_operator_home_tests::checked(&[("main.omg", text)]);
    check(source).unwrap();

    let wrong = source.replace(
        "Selected satisfies Tag<bool>",
        "Selected satisfies Tag<u64>",
    );
    let error = check(&wrong).unwrap_err();
    assert!(
        error.contains("does not supply the declared `Tag` application of `Holder`"),
        "{error}"
    );
}

#[test]
fn a_dispatch_subject_uses_the_lifetimes_of_its_declared_return_type() {
    let source = r#"
        data Outcome<View, Backing> {
            case Ready(view: View);
            case Rejected(returned: Backing);
        }
        data Storage { value: u64; }
        machine view<'storage, T>(storage: @'storage mutable T)
            -> Outcome<@'storage mutable T, @'storage mutable T> {
            Outcome::Ready { view: storage }
        }
        machine store(storage: @mutable Storage) {
            transition view::<Storage>(storage) {
                Outcome::Ready { view } -> done(),
                Outcome::Rejected { returned } -> done()
            }
            machine done() {}
        }
    "#;
    let type_source =
        |source| crate::qualified_operator_home_tests::checked(&[("main.omg", source)]);
    type_source(source).unwrap();

    // A caller's binder cannot repair an unbound lifetime in the returned case.
    let invalid = source
        .replace("machine store(", "machine store<'foreign>(")
        .replace("-> Outcome<@'storage", "-> Outcome<@'foreign");
    assert!(
        type_source(&invalid)
            .unwrap_err()
            .contains("lifetime argument `'foreign`")
    );
}

#[test]
fn boolean_locals_and_inferred_dispatch_subjects_keep_their_real_type() {
    let source = r#"
        data Choice { case A; case B; }
        domain u64::Small requires self <= 8;
        machine case_subject(value: Choice) -> u64 {
            transition value in Choice::A { true -> 41u64, _ -> 0u64 }
        }
        machine domain_subject(value: u64) -> u64 {
            transition value in Small { true -> 41u64, _ -> 0u64 }
        }
        machine negated_subject(value: bool) -> u64 {
            transition !value { true -> 41u64, _ -> 0u64 }
        }
        machine ordinary(value: Choice, bit: bool, count: u64) -> bool {
            let membership: bool = value in Choice::A;
            let domain_membership: bool = count in Small;
            let literal: bool = true;
            let negated: bool = !bit;
            let comparison: bool = count <= 8u64;
            comparison
        }
    "#;
    let resolved = crate::resolve_fixture(source);
    let typed = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let mut captured = 0;
    let mut authored = 0;
    for machine in typed.machines() {
        for state in typed.machine_states(machine) {
            for statement in typed.statement_table.statements(state.statement_nodes) {
                let crate::source_state::statement::StatementNode::LocalData(local) = statement
                else {
                    continue;
                };
                if local.role == language_core::LocalBindingRole::DispatchSubject {
                    captured += 1;
                } else if [
                    "membership",
                    "domain_membership",
                    "literal",
                    "negated",
                    "comparison",
                ]
                .contains(&local.name.as_str())
                {
                    authored += 1;
                } else {
                    continue;
                }
                let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } = typed
                    .type_reference_table
                    .type_reference(local.type_reference)
                else {
                    panic!("{} retains its actual Bool type", local.name.as_str());
                };
                assert_eq!(
                    typed.symbols.builtin_type_atom(*symbol),
                    Some(symbols::BuiltinTypeAtom::Bool)
                );
            }
        }
    }
    assert_eq!(captured, 3);
    assert_eq!(authored, 5);
}
