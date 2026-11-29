//! Bodyless headers retain the qualifications generated for their exact formals.

use crate::source_state::domain::ProofFact;
use crate::source_state::expression::ExpressionNode;

#[test]
fn an_inherited_header_keeps_the_qualified_argument_of_its_record() {
    let program = super::qualified_operator_home_tests::checked(&[(
        "record.omg",
        r#"
domain u32::Measure;
trait Identity<T> { machine id(x: T) -> T; }
trait Parent<U>: Identity<U> {}
Plain satisfies Parent<u32> { machine id(x: u32) -> u32 { x } }
Measured satisfies Parent<u32 in Measure> {
    machine id(x: u32 in Measure) -> u32 in Measure { x }
}
"#,
    )])
    .unwrap();
    let argument = |name: &str| {
        let record = program
            .conformances()
            .iter()
            .find(|record| program.symbols.name(record.symbol) == name)
            .unwrap();
        let [row] = record.rows.as_slice() else {
            panic!("expected one inherited member");
        };
        let (_, _, header) = program
            .named_conformance_member(record.symbol, row.requirement)
            .unwrap()
            .unwrap();
        let [argument] = program
            .type_reference_table
            .type_reference_handles(record.arguments)
        else {
            panic!("expected one schema argument");
        };
        let parameters = program.state_parameters.span(header.parameters).unwrap();
        let [parameter] = parameters.as_array().unwrap();
        let expected = program.normalized_type_identity(*argument);
        assert_eq!(
            program.normalized_type_identity(parameter.type_reference),
            expected
        );
        assert_eq!(
            program.normalized_type_identity(header.return_type),
            expected
        );
        expected
    };
    assert_ne!(argument("Plain"), argument("Measured"));
}

#[test]
fn a_bodyless_boundary_keeps_its_qualified_formal_in_the_complete_header() {
    let program = super::qualified_operator_home_tests::checked(&[(
        "header.omg",
        "domain u32::Tagged; boundary machine transfer(input: u32 in Tagged) -> u32 in Tagged;",
    )])
    .expect("an ordinary qualified boundary header types");
    let machine = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "transfer")
        .unwrap();
    assert!(!machine.body_is_present);
    let entries = program.machine_states(machine);
    let [entry] = entries.as_array().expect("one actual bodyless entry");
    assert!(entry.contracts.is_empty());
    let (owner, signature) = program
        .bodyless_declaration(machine.symbol)
        .unwrap()
        .unwrap();
    assert_eq!(owner, machine.symbol);
    assert_eq!(signature.symbol, machine.symbol);
    assert_eq!(signature.contracts, machine.contracts);
    let parameters = program.state_parameters.span(signature.parameters).unwrap();
    let [parameter] = parameters.as_array().expect("one actual source formal");
    let memberships = program
        .signature_contracts
        .span(signature.contracts)
        .unwrap()
        .iter()
        .flat_map(|contract| program.proof_facts.span_or_empty(contract.facts))
        .filter_map(|fact| match fact {
            ProofFact::Membership(membership) => Some(membership),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(memberships.len(), 1);
    let ExpressionNode::Name(subject) = program.expression_table.expression(memberships[0].value)
    else {
        panic!("the original qualified input remains the membership subject");
    };
    assert_eq!(subject.symbol, parameter.symbol);
}

#[test]
fn a_bodyful_machine_keeps_its_qualified_formal_requirement_with_its_state() {
    let program = super::qualified_operator_home_tests::checked(&[(
        "body.omg",
        "domain u32::Tagged; machine value(input: u32 in Tagged) -> u32 in Tagged { input }",
    )])
    .expect("an ordinary qualified machine types");
    let machine = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "value")
        .unwrap();
    assert!(machine.body_is_present);
    assert!(
        program
            .machine_states(machine)
            .iter()
            .flat_map(|state| program.signature_contracts.span_or_empty(state.contracts))
            .flat_map(|contract| program.proof_facts.span_or_empty(contract.facts))
            .any(|fact| matches!(fact, ProofFact::Membership(_)))
    );
    assert!(
        !program
            .signature_contracts
            .span_or_empty(machine.contracts)
            .iter()
            .flat_map(|contract| program.proof_facts.span_or_empty(contract.facts))
            .any(|fact| matches!(fact, ProofFact::Membership(_)))
    );
}

#[test]
fn a_nested_alias_parameter_includes_each_qualified_carrier() {
    let program = super::qualified_operator_home_tests::checked(&[(
        "header.omg",
        "domain u64::Outer = TaggedWord::Audited;
         domain TaggedWord::Audited = u64::Audit;
         data TaggedWord = u64 in u64::Mix;
         domain u64::Mix = IssuedWord::MarkedIssued;
         domain IssuedWord::MarkedIssued = u64::Marked;
         data IssuedWord = u64 in u64::Issued;
         domain u64::Audit;
         domain u64::Marked;
         domain u64::Issued;
         boundary machine transfer(value: u64 in u64::Outer) -> u64 in u64::Outer;",
    )])
    .unwrap();
    let machine = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "transfer")
        .unwrap();
    let state = program.machine_states(machine).first().unwrap();
    let parameter = &program.state_parameters(state)[0];
    let applied = crate::source_state::operator::declared_domain_constraints(
        &program,
        parameter.type_reference,
    );
    let mut names = applied
        .iter()
        .map(|constraint| {
            program
                .domain_definition(constraint.symbol)
                .unwrap()
                .name
                .as_str()
        })
        .collect::<Vec<_>>();
    names.sort_unstable();
    assert_eq!(names, ["u64::Audit", "u64::Issued", "u64::Marked"]);
}
