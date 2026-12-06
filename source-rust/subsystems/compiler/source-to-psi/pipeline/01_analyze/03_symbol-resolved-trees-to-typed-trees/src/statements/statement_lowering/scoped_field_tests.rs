use crate::qualified_operator_home_tests::packages;
use crate::source_state::statement::StatementNode;
use crate::source_state::types::TypeReferenceNode;

#[test]
fn field_initializer_uses_the_explicit_receivers_package() {
    let left = "data Packet { value: u32; } machine read_left(packet: @Packet) -> u32 { let from_left: u32 = packet.value; from_left }";
    let right = "data Packet { value: u64; } machine read_right(packet: @Packet) -> u64 { let from_right: u64 = packet.value; from_right }";
    let program = packages(&[(1, "left.omg", left), (2, "right.omg", right)], &[]).unwrap();
    let locals = program
        .machines()
        .iter()
        .flat_map(|machine| program.machine_states(machine))
        .flat_map(|state| program.statement_table.statements(state.statement_nodes))
        .filter_map(|node| match node {
            StatementNode::LocalData(local) => Some(local),
            _ => None,
        });
    let mut observed = locals
        .filter_map(|local| {
            let expected = match local.name.as_str() {
                "from_left" => "u32",
                "from_right" => "u64",
                _ => return None,
            };
            let TypeReferenceNode::Named { name, .. } = program
                .type_reference_table
                .type_reference(local.type_reference)
            else {
                panic!("{} lost the selected field's type", local.name.as_str());
            };
            assert_eq!(name.as_str(), expected);
            Some(local.name.as_str())
        })
        .collect::<Vec<_>>();
    observed.sort_unstable();
    assert_eq!(observed, ["from_left", "from_right"]);
}
