use super::*;
use crate::source_state::{
    data::TypeParameter,
    domain::ProofFact,
    expression::NamePath,
    machine::Machine,
    name::Identifier,
    signature::SignatureContract,
    state::State,
    statement::StatementNode,
    trait_definition::{Conformance, ConformanceRow, TraitDefinition},
};
use crate::source_symbols::SymbolTableBuilder;
use symbols::SymbolNameRef;

fn fixture() -> (
    TypedTrees,
    [SymbolHandle; 2],
    ExpressionHandle,
    ExpressionHandle,
) {
    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let declarations = symbols.insert_children(
        root,
        [
            (SymbolKind::Trait, SymbolNameRef::Static("Default")),
            (SymbolKind::Conformance, SymbolNameRef::Static("First")),
            (SymbolKind::Conformance, SymbolNameRef::Static("Second")),
        ],
    );
    let declaring = declarations.handle_at(0);
    let maps = [declarations.handle_at(1), declarations.handle_at(2)];
    let members = symbols.insert_children(
        declaring,
        [
            (SymbolKind::TypeParameter, SymbolNameRef::Static("N")),
            (SymbolKind::Machine, SymbolNameRef::Static("apply")),
        ],
    );
    let binder = members.handle_at(0);
    let requirement = members.handle_at(1);
    let machines = maps.map(|map| {
        symbols
            .insert_children(map, [(SymbolKind::Machine, SymbolNameRef::Static("apply"))])
            .handle_at(0)
    });
    let states = machines.map(|machine| {
        symbols
            .insert_children(
                machine,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .handle_at(0)
    });
    let nested = symbols
        .insert_children(
            states[0],
            [(SymbolKind::Machine, SymbolNameRef::Static("child"))],
        )
        .handle_at(0);
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let name = Identifier::generated("N");
    let parameters = program.data_type_parameters.insert_many([TypeParameter {
        symbol: binder,
        name: name.clone(),
        kind: TypeParameterKind::Const {
            type_reference: Default::default(),
        },
        ..Default::default()
    }]);
    program.push_trait_definition(TraitDefinition {
        symbol: declaring,
        type_parameters: parameters,
        ..Default::default()
    });
    let path = NamePath::resolved(vec![name], binder, binder);
    let shared = program.expression_table.insert_name_path(&path);
    let nested_only = program.expression_table.insert_name_path(&path);
    let facts = program.proof_facts.insert_many([
        ProofFact::Expression(shared),
        ProofFact::Expression(nested_only),
    ]);
    let contracts = program.signature_contracts.insert_many([SignatureContract {
        facts,
        ..Default::default()
    }]);
    program.push_machine(Machine {
        symbol: nested,
        body_is_present: true,
        contracts,
        ..Default::default()
    });
    for ((map, machine), state) in maps.into_iter().zip(machines).zip(states) {
        program
            .symbols
            .record_declaration_owner(machine, map)
            .unwrap();
        program.push_conformance(Conformance {
            symbol: map,
            trait_symbol: declaring,
            rows: vec![ConformanceRow {
                declaring_trait: declaring,
                declaring_trait_name: Identifier::generated("Default"),
                requirement,
                requirement_name: Identifier::generated("apply"),
                realization_machine: machine,
                realization_state: state,
                realization_name: Identifier::generated("apply"),
                source: ConformanceRowSource::TraitDefault,
            }],
            ..Default::default()
        });
        let mut body = State {
            symbol: state,
            ..Default::default()
        };
        program
            .statement_table
            .push_statement(&mut body.statement_nodes, StatementNode::Expression(shared));
        let mut realization = Machine {
            symbol: machine,
            ..Default::default()
        };
        program.push_machine_state(&mut realization, body);
        program.push_machine(realization);
    }
    (program, machines, shared, nested_only)
}

#[test]
fn nested_contract_reads_bind_to_the_selected_realization_once() {
    let (program, [first, second], shared, nested_only) = fixture();
    let demanded = DeclarationSelection::from_symbols([first]);
    let found = reads(&program, selected_defaults(&program, Some(&demanded))).unwrap();
    assert_eq!(
        found
            .iter()
            .map(|read| (read.expression, read.member.machine))
            .collect::<Vec<_>>(),
        [(shared, first), (nested_only, first)]
    );

    let demanded = DeclarationSelection::from_symbols([second]);
    let found = reads(&program, selected_defaults(&program, Some(&demanded))).unwrap();
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].expression, shared);
    assert_eq!(found[0].member.machine, second);
}

#[test]
fn shared_read_refuses_two_selected_realizations() {
    let (mut program, machines, _, _) = fixture();
    let demanded = DeclarationSelection::from_symbols(machines);
    assert_eq!(
        prepare(&mut program, Some(&demanded)).unwrap_err(),
        "a default expression belongs to two selected implementations"
    );
    let empty = DeclarationSelection::from_symbols([]);
    assert_eq!(prepare(&mut program, Some(&empty)), Ok(()));
}
