use crate::source_state::TypedTrees;
use crate::source_state::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use crate::source_state::machine::Machine;
use crate::source_state::state::State;
use crate::source_symbols::JoinedPath;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct RankingExpressionCustody {
    pub machine: symbols::SymbolHandle,
    pub subjects: Vec<ExpressionHandle>,
    pub view: source_declarations::RankingViewSelection,
    pub view_arguments: Vec<ExpressionHandle>,
    pub rank_range: Option<ExpressionHandle>,
}

impl source_symbol_table::owner_rows::OwnedRow for RankingExpressionCustody {
    fn row_owner(&self) -> symbols::SymbolHandle {
        self.machine
    }
}

pub fn resolve_machine_witness_subjects(
    program: &TypedTrees,
    machine: &Machine,
) -> Option<Vec<ExpressionHandle>> {
    let witness = machine.termination_plan.implementation_witness.as_ref()?;
    if let Some(custody) = program.ranking_expression_custody_for(machine.symbol) {
        return (custody.subjects.len() == witness.subjects.len())
            .then(|| custody.subjects.clone());
    }
    resolve_machine_witness_expressions(program, machine, &witness.subjects)
}

pub fn resolve_machine_witness_expressions(
    program: &TypedTrees,
    machine: &Machine,
    rendered: &[String],
) -> Option<Vec<ExpressionHandle>> {
    let root_state = program.machine_states(machine).first()?;
    resolve_witness_expressions(program, root_state, rendered)
}

pub fn resolve_witness_expressions(
    program: &TypedTrees,
    state: &State,
    rendered: &[String],
) -> Option<Vec<ExpressionHandle>> {
    rendered
        .iter()
        .map(|expected| {
            if expected == "value" {
                return None;
            }
            program
                .expression_table
                .iter_expressions()
                .filter(|(handle, _)| witness_expression_text(program, *handle) == *expected)
                .find_map(|(handle, _)| {
                    expression_belongs_to_state(program, state, handle).then_some(handle)
                })
                .or_else(|| {
                    program
                        .expression_table
                        .iter_expressions()
                        .find_map(|(handle, _)| {
                            (witness_expression_text(program, handle) == *expected)
                                .then_some(handle)
                        })
                })
        })
        .collect()
}

pub fn witness_expression_text(program: &TypedTrees, expression: ExpressionHandle) -> String {
    match program.expression_table.expression(expression) {
        ExpressionNode::Integer(literal) => literal.to_string(),
        ExpressionNode::Name(path) => program
            .expression_table
            .name_path_members(path.members)
            .joined_path_with("."),
        ExpressionNode::Member(member) => format!(
            "{}.{}",
            witness_expression_text(program, member.receiver),
            member.member.as_str()
        ),
        ExpressionNode::Binary(binary) if matches!(binary.operator, BinaryOperator::Subtract) => {
            format!(
                "{} - {}",
                witness_expression_text(program, binary.left),
                witness_expression_text(program, binary.right)
            )
        }
        _ => "value".to_string(),
    }
}

fn expression_belongs_to_state(
    program: &TypedTrees,
    state: &State,
    expression: ExpressionHandle,
) -> bool {
    let Some(root) = ranked_expression_root(program, expression) else {
        return false;
    };
    program.state_parameter_by_symbol(state, root).is_some()
}

fn ranked_expression_root(
    program: &TypedTrees,
    expression: ExpressionHandle,
) -> Option<symbols::SymbolHandle> {
    match program.expression_table.expression(expression) {
        ExpressionNode::Name(path) => Some(path.symbol),
        ExpressionNode::Member(member) => ranked_expression_root(program, member.receiver),
        ExpressionNode::Cast(cast) => ranked_expression_root(program, cast.value),
        _ => None,
    }
}
