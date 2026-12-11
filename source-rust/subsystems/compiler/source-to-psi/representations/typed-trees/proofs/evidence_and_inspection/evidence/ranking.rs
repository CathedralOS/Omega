use crate::source_state::TypedTrees;
use crate::source_state::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use crate::source_state::machine::Machine;
use crate::source_state::state::State;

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
    let mut resolved = Vec::with_capacity(rendered.len());
    let mut scratch = String::new();
    for expected in rendered {
        if expected == "value" {
            return None;
        }
        let mut fallback = None;
        let mut matched = None;
        for (handle, node) in program.expression_table.iter_expressions() {
            let is_renderable = match node {
                ExpressionNode::Integer(_)
                | ExpressionNode::Name(_)
                | ExpressionNode::Member(_) => true,
                ExpressionNode::Binary(binary) => {
                    matches!(binary.operator, BinaryOperator::Subtract)
                }
                _ => false,
            };
            if !is_renderable {
                continue;
            }
            scratch.clear();
            write_witness_expression_text(program, handle, &mut scratch);
            if scratch != *expected {
                continue;
            }
            if expression_belongs_to_state(program, state, handle) {
                matched = Some(handle);
                break;
            }
            fallback.get_or_insert(handle);
        }
        resolved.push(matched.or(fallback)?);
    }
    Some(resolved)
}

pub fn witness_expression_text(program: &TypedTrees, expression: ExpressionHandle) -> String {
    let mut out = String::new();
    write_witness_expression_text(program, expression, &mut out);
    out
}

fn write_witness_expression_text(
    program: &TypedTrees,
    expression: ExpressionHandle,
    out: &mut String,
) {
    use std::fmt::Write as _;

    match program.expression_table.expression(expression) {
        ExpressionNode::Integer(literal) => {
            let _ = write!(out, "{literal}");
        }
        ExpressionNode::Name(path) => {
            for (index, member) in program
                .expression_table
                .name_path_members(path.members)
                .iter()
                .enumerate()
            {
                if index > 0 {
                    out.push('.');
                }
                out.push_str(member.as_str());
            }
        }
        ExpressionNode::Member(member) => {
            write_witness_expression_text(program, member.receiver, out);
            out.push('.');
            out.push_str(member.member.as_str());
        }
        ExpressionNode::Binary(binary) if matches!(binary.operator, BinaryOperator::Subtract) => {
            write_witness_expression_text(program, binary.left, out);
            out.push_str(" - ");
            write_witness_expression_text(program, binary.right, out);
        }
        _ => out.push_str("value"),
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
    mut expression: ExpressionHandle,
) -> Option<symbols::SymbolHandle> {
    loop {
        match program.expression_table.expression(expression) {
            ExpressionNode::Name(path) => return Some(path.symbol),
            ExpressionNode::Member(member) => expression = member.receiver,
            ExpressionNode::Cast(cast) => expression = cast.value,
            _ => return None,
        }
    }
}
