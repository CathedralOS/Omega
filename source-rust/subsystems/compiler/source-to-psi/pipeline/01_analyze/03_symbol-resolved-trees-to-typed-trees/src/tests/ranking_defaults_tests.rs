/* Default views belong to typed subject selection, not source-name guessing. */
use crate::source_state::TypedTrees;
use semantic_vocabulary::RankingViewId;
use source_declarations::RankingWitness;

fn resolve_and_type(source: &str) -> TypedTrees {
    let resolved = crate::resolve_fixture(source);
    for machine in resolved.machines.iter() {
        if let Some(witness) = &machine.termination_plan.implementation_witness
            && witness.view_path.is_empty()
        {
            assert_eq!(witness.ranking_view, RankingViewId::NULL);
        }
    }
    crate::lower_symbol_resolved_trees(&resolved).expect("ranking subjects type")
}

fn witness<'program>(program: &'program TypedTrees, name: &str) -> &'program RankingWitness {
    program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == name)
        .expect("named machine exists")
        .termination_plan
        .implementation_witness
        .as_ref()
        .expect("machine retains its ranking witness")
}

#[test]
fn ranking_defaults_follow_typed_carriers_and_selected_length() {
    let program = resolve_and_type(
        r#"
        data Counter { length: i32; }
        data Inner { remaining: u64; }
        data State { inner: Inner; }
        data Holder<'a> { items: @'a [u8]; }
        machine natural(n: u64) terminates by n {}
        machine remaining(n: u64) terminates by 4u64 - n {}
        machine signed_difference(n: i32) terminates by 4i32 - n {}
        machine comparison(n: u64) terminates by n < 4u64 {}
        machine called(n: u64) terminates by later(n) {}
        machine later(n: u64) -> u64 { n }
        machine signed(n: i32) terminates by n {}
        machine slice(items: @[u8]) terminates by items {}
        machine length(items: @[u8]) terminates by items.length {}
        machine field(counter: @Counter) terminates by counter.length {}
        machine nested_field(state: State) terminates by state.inner.remaining {}
        machine slice_field<'a>(holder: Holder<'a>) terminates by holder.items {}
        machine addr_rank(addr: address) terminates by addr {}
        machine width_unsigned<const N: u64>(n: u<N>) terminates by n {}
        machine width_signed<const N: u64>(n: i<N>) terminates by n {}
        machine explicit(n: i32) terminates by n -> Nat::Descending {}
        machine pair(index: u64, limit: u64) terminates by (index, limit) {}
        machine distance(index: u64, limit: u64) terminates by (index, limit) -> Nat::BoundedDistance {}
        "#,
    );
    for (name, expected) in [
        ("natural", RankingViewId::NAT_DESCENDING),
        ("remaining", RankingViewId::NAT_DESCENDING),
        ("signed_difference", RankingViewId::NULL),
        ("comparison", RankingViewId::NULL),
        ("called", RankingViewId::NAT_DESCENDING),
        ("slice", RankingViewId::SLICE_LENGTH),
        ("length", RankingViewId::NAT_DESCENDING),
        ("nested_field", RankingViewId::NAT_DESCENDING),
        ("slice_field", RankingViewId::SLICE_LENGTH),
        ("addr_rank", RankingViewId::NAT_DESCENDING),
        ("width_unsigned", RankingViewId::NAT_DESCENDING),
        ("width_signed", RankingViewId::NULL),
        ("explicit", RankingViewId::NULL),
        ("distance", RankingViewId::NULL),
        ("pair", RankingViewId::NULL),
        ("signed", RankingViewId::NULL),
        ("field", RankingViewId::NULL),
    ] {
        let witness = witness(&program, name);
        assert_eq!(witness.ranking_view, expected, "{name}");
        assert_eq!(
            witness.view_path,
            if name == "explicit" {
                "Nat::Descending"
            } else if name == "distance" {
                "Nat::BoundedDistance"
            } else {
                expected.canonical_path().unwrap_or_default()
            },
            "{name}"
        );
    }
}

#[test]
fn ranking_defaults_preserve_exact_binders_and_bound_shell_traversal() {
    use crate::source_state::types::TypeReferenceNode;

    let mut program = resolve_and_type("machine natural(n: u64) terminates by n {}");
    let machine = program.machines()[0].clone();
    let entry = program.machine_states(&machine)[0].clone();
    let parameter = program.state_parameters(&entry)[0].clone();
    let mut reference = parameter.type_reference;
    for _ in 0..140 {
        reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: reference,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
    }
    program
        .state_parameters
        .get_mut(entry.parameters.handle_at(0))
        .type_reference = reference;
    let settle = |program: &mut TypedTrees| {
        {
            let mut machine = program.machine_mut(0);
            let witness = machine
                .termination_plan
                .implementation_witness
                .as_mut()
                .unwrap();
            witness.ranking_view = RankingViewId::NULL;
            witness.view_path.clear();
        }
        program.ranking_expression_custody[0].view =
            source_declarations::RankingViewSelection::Unresolved;
        crate::lowerer::progress::settle_machine_ranking_defaults(program, &Default::default());
        program.machines()[0]
            .termination_plan
            .implementation_witness
            .as_ref()
            .unwrap()
            .ranking_view
    };
    assert_eq!(settle(&mut program), RankingViewId::NAT_DESCENDING);

    let subject = program
        .ranking_expression_custody_for(machine.symbol)
        .unwrap()
        .subjects[0];
    let crate::source_state::expression::ExpressionNode::Name(path) =
        program.expression_table.expression_mut(subject)
    else {
        panic!("the authored subject is a name");
    };
    path.symbol = machine.symbol;
    path.head_symbol = machine.symbol;
    assert_eq!(
        settle(&mut program),
        RankingViewId::NULL,
        "the same spelling cannot replace the parameter identity"
    );

    let crate::source_state::expression::ExpressionNode::Name(path) =
        program.expression_table.expression_mut(subject)
    else {
        panic!("the authored subject is still a name");
    };
    path.symbol = parameter.symbol;
    path.head_symbol = parameter.symbol;
    let missing = program
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: Default::default(),
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });
    program
        .state_parameters
        .get_mut(entry.parameters.handle_at(0))
        .type_reference = missing;
    assert_eq!(
        settle(&mut program),
        RankingViewId::NULL,
        "a missing type supplies no canonical carrier"
    );
}
