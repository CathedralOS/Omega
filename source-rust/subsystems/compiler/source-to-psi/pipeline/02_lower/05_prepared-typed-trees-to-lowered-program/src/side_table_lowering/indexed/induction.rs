//! Check how each induction step obtains and cites its matched children.
//! The kernel proves the resulting case obligations and rank inequalities.

use super::super::context::LoweredMachinePlan;
use super::*;
use crate::MachineNames;
use crate::body::Signature;
use crate::read::families::{FamilyRank, FamilyTheorem, FamilyTheoremCase};
use syntax_trees::expression::{MatchFieldAction, MatchPattern};
use syntax_trees::item::Item;
use syntax_trees::statement::{StatementNode, TransitionGuardNode, TransitionTargetNode};

pub(in super::super) fn is_theorem(context: &SideTableContext<'_>, machine: &Machine) -> bool {
    let syntax = context.syntax;
    let Some(state) = single_state(syntax, machine) else {
        return false;
    };
    let [formal] = syntax.items.state_parameters(state.parameters) else {
        return false;
    };
    !state.return_type.is_valid()
        && family(
            context,
            syntax.items.state_parameter(*formal).type_reference,
        )
        .is_some()
}

pub(in super::super) fn prepare(
    context: &mut SideTableContext<'_>,
    plan: LoweredMachinePlan,
    signature: &Signature,
) -> Checked<()> {
    if context.indexed.records.is_empty() {
        return Ok(());
    }
    let syntax = context.syntax;
    let id = plan.machine_id;
    let Some(machine) = context.machine_decl(plan.source) else {
        return Ok(());
    };
    let Some(state) = single_state(syntax, machine) else {
        return Ok(());
    };
    let formals = syntax.items.state_parameters(state.parameters);
    if signature.result.is_none()
        && let [formal] = formals
        && let formal = syntax.items.state_parameter(*formal)
        && let Some(index) = family(context, formal.type_reference)
    {
        let record = &context.indexed.records[index];
        let invalid = || unsupported(id, "invalid indexed induction telescope");
        let params = syntax.items.type_parameters(machine.type_parameters);
        let args = arguments(syntax, formal.type_reference).ok_or_else(invalid)?;
        if args.len() != params.len()
            || args.len() != record.types.len() + record.indices.len()
            || formal.relevance != BindingRelevance::Erased
            || !signature.requires.is_empty()
            || signature.ensures.is_empty()
            || machine.is_public
            || !params
                .iter()
                .zip(args)
                .all(|(param, &arg)| argument_name(syntax, arg) == Some(param.name.as_str(syntax)))
        {
            return Err(invalid());
        }
        let values = parameters(context, id, machine.type_parameters)?;
        if values
            .iter()
            .map(FamilyValue::integer)
            .ne(record.indices.iter().map(FamilyValue::integer))
        {
            return Err(invalid());
        }
        let [rank] = syntax
            .expressions
            .expression_handles(machine.ranking_subjects)
        else {
            return Err(unsupported(id, "indexed induction rank"));
        };
        let rank = values
            .iter()
            .position(|param| Some(param.name.as_str()) == name(syntax, *rank))
            .ok_or_else(invalid)?;
        if values[rank]
            .integer()
            .is_none_or(|ty| ty.sign() != semantic_vocabulary::IntegerSign::Unsigned)
        {
            return Err(invalid());
        }
        let [statement] = syntax.items.statements(state.statements) else {
            return Err(unsupported(id, "indexed induction body"));
        };
        let StatementNode::Dispatch(dispatch) = syntax.statements.statement(*statement) else {
            return Err(unsupported(id, "indexed induction dispatch"));
        };
        let dispatch = syntax.statements.dispatch(*dispatch);
        let [subject] = syntax.statements.expression_handles(dispatch.subjects) else {
            return Err(invalid());
        };
        if name(syntax, *subject) != Some(formal.name.as_str(syntax))
            || dispatch.arms.len() != record.cases.len()
        {
            return Err(invalid());
        }
        let mut cases = vec![None; record.cases.len()];
        for arm in &dispatch.arms {
            let [pattern] = arm.patterns.as_ref() else {
                return Err(invalid());
            };
            let capture = pattern.capture;
            let MatchPattern::Destructure(pattern) = pattern.pattern else {
                return Err(unsupported(id, "indexed induction pattern"));
            };
            if !matches!(arm.guard, TransitionGuardNode::Always) || pattern.guard.is_valid() {
                return Err(invalid());
            }
            let ExpressionNode::Name { members, .. } = syntax.expressions.expression(pattern.head)
            else {
                return Err(invalid());
            };
            let [qualifier, tag] = syntax.expressions.identifier_path_members(*members) else {
                return Err(invalid());
            };
            if qualifier.as_str(syntax) != context.indexed.names[index] {
                return Err(invalid());
            }
            let position = record
                .cases
                .iter()
                .position(|case| case.name == tag.as_str(syntax))
                .ok_or_else(invalid)?;
            let case = &record.cases[position];
            let TransitionTargetNode::Named(target) =
                syntax.statements.transition_target(arm.target)
            else {
                return Err(unsupported(id, "induction step target"));
            };
            let ExpressionNode::Call(call) = syntax.expressions.expression(*target) else {
                return Err(unsupported(id, "induction step call"));
            };
            let step = machine
                .nested_machines
                .handles()
                .find_map(|handle| match syntax.items.item(handle) {
                    Item::Machine(step)
                        if step.name.as_str(syntax) == call.target.as_str(syntax) =>
                    {
                        Some(step)
                    }
                    _ => None,
                })
                .ok_or_else(|| unsupported(id, "missing induction step"))?;
            let step_state = single_state(syntax, step).ok_or_else(invalid)?;
            let fields = syntax.items.data_payload_fields(
                variant(context, index, position)
                    .ok_or_else(invalid)?
                    .payload,
            );
            let bindings = syntax.expressions.match_fields(pattern.fields);
            let inputs = syntax.expressions.expression_handles(call.arguments);
            let step_params = syntax.items.state_parameters(step_state.parameters);
            if step_params.len() != inputs.len()
                || step_state.return_type.is_valid()
                || !step.type_parameters.is_empty()
            {
                return Err(invalid());
            }
            let mut children = Vec::new();
            for (&parameter, &input) in step_params.iter().zip(inputs) {
                let parameter = syntax.items.state_parameter(parameter);
                let field_name = parameter.name.as_str(syntax);
                let field = fields
                    .iter()
                    .find(|field| field.name.as_str(syntax) == field_name)
                    .ok_or_else(invalid)?;
                let projected = match syntax.expressions.expression(input) {
                    ExpressionNode::Member(member) => {
                        member.member.as_str(syntax) == field_name
                            && matches!(syntax.expressions.expression(member.receiver),ExpressionNode::SavedSubject(saved) if saved.capture==capture)
                    }
                    _ => !capture.is_valid() && name(syntax, input) == Some(field_name),
                };
                if !projected || !bindings.iter().any(|binding|binding.member.as_str(syntax)==field_name && matches!(&binding.action, MatchFieldAction::Bind(ident) if ident.as_str(syntax)==field_name)) || parameter.relevance!=field.relevance {
                    return Err(unsupported(id,"induction step does not receive the matched payload"));
                }
                if family(context, field.type_reference) == Some(index) {
                    let expected = arguments(syntax, field.type_reference).ok_or_else(invalid)?;
                    let supplied =
                        arguments(syntax, parameter.type_reference).ok_or_else(invalid)?;
                    if family(context, parameter.type_reference) != Some(index)
                        || expected
                            .iter()
                            .map(|&arg| argument_name(syntax, arg))
                            .ne(supplied.iter().map(|&arg| argument_name(syntax, arg)))
                    {
                        return Err(invalid());
                    }
                    children.push((field_name, expected));
                } else if context.type_reference_type(field.type_reference)
                    != context.type_reference_type(parameter.type_reference)
                {
                    return Err(invalid());
                }
            }
            let mut cited = vec![false; case.children.len()];
            for &statement in syntax.items.statements(step_state.statements) {
                let StatementNode::Call(call) = syntax.statements.statement(statement) else {
                    return Err(unsupported(id, "indexed citation statement"));
                };
                let ExpressionNode::Call(citation) = syntax.expressions.expression(call.expression)
                else {
                    return Err(invalid());
                };
                if citation.target.as_str(syntax) != machine.name.as_str(syntax) {
                    return Err(invalid());
                }
                let [input] = syntax.expressions.expression_handles(citation.arguments) else {
                    return Err(invalid());
                };
                let (child, at) = children
                    .iter()
                    .find(|(child, _)| Some(*child) == name(syntax, *input))
                    .ok_or_else(invalid)?;
                if static_arguments(syntax, citation)
                    .iter()
                    .map(|arg| static_name(syntax, arg))
                    .ne(at.iter().map(|&arg| argument_name(syntax, arg)))
                {
                    return Err(unsupported(id, "induction citation at different indices"));
                }
                let child_index = fields
                    .iter()
                    .filter(|field| family(context, field.type_reference) == Some(index))
                    .position(|field| field.name.as_str(syntax) == *child)
                    .ok_or_else(invalid)?;
                cited[child_index] = true;
            }
            let requires = contracts::indexed_clauses(
                context,
                id,
                &values,
                Some(case),
                None,
                Some((step, step_state)),
            )?;
            if cases[position]
                .replace(FamilyTheoremCase {
                    requires,
                    cited,
                    source: Some(arm.source_span),
                })
                .is_some()
            {
                return Err(invalid());
            }
        }
        let theorem = FamilyTheorem {
            record: record.record,
            ensures: signature.ensures.clone(),
            ensures_text: Vec::new(),
            cases: cases
                .into_iter()
                .collect::<Option<_>>()
                .ok_or_else(invalid)?,
            rank: Some(FamilyRank::Index(rank as u32)),
        };
        let names = MachineNames {
            machine: machine.name.as_str(syntax).to_owned(),
            declared: Some(machine.name.source_span()),
            ..Default::default()
        };
        context
            .indexed
            .theorems
            .push((id, machine_symbol(id), names, theorem));
    }
    Ok(())
}
