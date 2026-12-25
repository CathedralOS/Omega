// Open carrier-family generic machine declaration-form checks (pass 1d-carrier).

use super::*;
use crate::SourceOrigin;
use crate::body::{Signature, ValueType};
use arena::IdTable;
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::item::{CapabilityContractKind, Item, ProofFact, TypeParameterKind};

pub(super) fn lower_open_carrier_family_forms(
    scope: &DeclarationFormsScope<'_>,
    forms: &mut Vec<terminal_check_tables::compilation::GenericForms>,
) -> Checked<()> {
    let input = &scope.input;
    let target = scope.target;
    let primary_generic_machines = scope.primary_generic_machines;
    let entry_id = scope.entry_id;

    // 1d. Open carrier-family generic machine checks (e.g. `requires |integer|::is_integer::<T>()`
    //     or `requires |integer|::is_fixed_width_integer::<T>()`).
    if !primary_generic_machines.is_empty() {
        let mut root_by_symbol: arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle> =
            arena::FlatFnvMap::with_capacity(input.syntax.roots.items.len());
        for &item in &input.syntax.roots.items {
            if let Some(sym) = input.resolved.item_symbol(input.dense_index, item) {
                root_by_symbol.insert(sym.raw(), item);
            }
        }
        for &(idx, handle) in primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let type_params = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters);
            if type_params.len() != 1 || !matches!(type_params[0].kind, TypeParameterKind::Type) {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            if requires_facts.is_empty() {
                continue;
            }
            fn detect_carrier_family(
                input: &SideTableLoweringInput<'_>,
                root_by_symbol: &arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>,
                owner_source_id: source_text::SourceId,
                expr: syntax_trees::expression::ExpressionHandle,
                depth: usize,
            ) -> Option<&'static str> {
                if !expr.is_valid() || depth >= 16 {
                    return None;
                }
                match input.syntax.expressions.expression(expr) {
                    syntax_trees::expression::ExpressionNode::Binary(b)
                        if b.operator == syntax_trees::expression::BinaryOperator::And =>
                    {
                        detect_carrier_family(
                            input,
                            root_by_symbol,
                            owner_source_id,
                            b.left,
                            depth + 1,
                        )
                        .or_else(|| {
                            detect_carrier_family(
                                input,
                                root_by_symbol,
                                owner_source_id,
                                b.right,
                                depth + 1,
                            )
                        })
                    }
                    syntax_trees::expression::ExpressionNode::Call(call) => {
                        let sym = input
                            .resolved
                            .expression_symbol(input.dense_index, expr)
                            .or_else(|| {
                                input
                                    .dense_index
                                    .expression_slot(expr)
                                    .and_then(|slot| input.typed.call_target_for_expression(slot))
                                    .and_then(SymbolId::new)
                            })
                            .or_else(|| {
                                call.callee
                                    .is_valid()
                                    .then(|| {
                                        input
                                            .resolved
                                            .expression_symbol(input.dense_index, call.callee)
                                    })
                                    .flatten()
                            })?;
                        let &item = root_by_symbol.get(sym.raw())?;
                        let Item::Machine(m) = input.syntax.items.item(item) else {
                            return None;
                        };
                        if m.name.source_span().source_id == owner_source_id {
                            return None;
                        }
                        match m.name.as_str(input.syntax) {
                            "is_integer" => Some("is_integer"),
                            "is_signed_integer" => Some("is_signed_integer"),
                            "is_unsigned_integer" => Some("is_unsigned_integer"),
                            "is_fixed_width_integer" => Some("is_fixed_width_integer"),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            fn has_unqualified_premise(
                input: &SideTableLoweringInput<'_>,
                expr: syntax_trees::expression::ExpressionHandle,
                depth: usize,
            ) -> bool {
                if !expr.is_valid() || depth >= 16 {
                    return false;
                }
                match input.syntax.expressions.expression(expr) {
                    syntax_trees::expression::ExpressionNode::Binary(b)
                        if b.operator == syntax_trees::expression::BinaryOperator::And =>
                    {
                        has_unqualified_premise(input, b.left, depth + 1)
                            || has_unqualified_premise(input, b.right, depth + 1)
                    }
                    syntax_trees::expression::ExpressionNode::Unary(u)
                        if u.operator == syntax_trees::expression::UnaryOperator::LogicalNot =>
                    {
                        matches!(
                            input.syntax.expressions.expression(u.operand),
                            syntax_trees::expression::ExpressionNode::Member(m_handle)
                                if input
                                    .syntax
                                    .expressions
                                    .member(*m_handle)
                                    .member
                                    .as_str(input.syntax)
                                    == "qualified"
                        )
                    }
                    _ => false,
                }
            }
            let owner_source_id = machine_def.name.source_span().source_id;
            let Some(family) = requires_facts.iter().find_map(|fact| match fact {
                ProofFact::Expression(e) => {
                    detect_carrier_family(input, &root_by_symbol, owner_source_id, *e, 0)
                }
                _ => None,
            }) else {
                continue;
            };
            let establishes_unqualified = requires_facts.iter().any(|fact| match fact {
                ProofFact::Expression(e) => has_unqualified_premise(input, *e, 0),
                _ => false,
            });
            if !establishes_unqualified {
                let stmts = input.syntax.items.statements(entry_state.statements);
                let calls_fixed_width_query = stmts.iter().any(|&stmt| {
                    let expr = match input.syntax.statements.statement(stmt) {
                        syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                        syntax_trees::statement::StatementNode::Transition(t_handle) => input
                            .syntax
                            .statements
                            .transition_target(input.syntax.statements.transition(*t_handle).target)
                            .expression(),
                        _ => None,
                    };
                    let Some(expr) = expr else {
                        return false;
                    };
                    let syntax_trees::expression::ExpressionNode::Call(call) =
                        input.syntax.expressions.expression(expr)
                    else {
                        return false;
                    };
                    let sym = input
                        .resolved
                        .expression_symbol(input.dense_index, expr)
                        .or_else(|| {
                            call.callee
                                .is_valid()
                                .then(|| {
                                    input
                                        .resolved
                                        .expression_symbol(input.dense_index, call.callee)
                                })
                                .flatten()
                        });
                    sym.and_then(|s| root_by_symbol.get(s.raw()).copied())
                        .is_some_and(|item| {
                            matches!(input.syntax.items.item(item), Item::Machine(m)
                            if m.name.source_span().source_id != owner_source_id
                                && matches!(
                                    m.name.as_str(input.syntax),
                                    "width_bits" | "min" | "max" | "is_signed"
                                ))
                        })
                });
                if calls_fixed_width_query {
                    return Err(crate::reject(
                        entry_id,
                        SourceOrigin::Authored(machine_def.name.source_span()),
                        "integer carrier query requires `carrier().fixed_width && !carrier().qualified`",
                    ));
                }
            }

            let rep_ty = if family == "is_signed_integer" {
                typed_trees::side_table::TypeId::I8
            } else {
                typed_trees::side_table::TypeId::U8
            };
            let spec_args = [rep_ty.raw()];
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let param = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) =
                    context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    param.type_reference,
                                    ty,
                                    &spec_args,
                                )
                                .ok()
                                .flatten()
                        })
                else {
                    params_ok = false;
                    break;
                };
                if matches!(param_ty, ValueType::Rigid(_)) {
                    params_ok = false;
                    break;
                }
                parameters.push(param_ty);
                formal_names.push(param.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Some(ret_ty) = context
                    .type_reference_type(entry_state.return_type)
                    .and_then(|ty| {
                        context
                            .lower_type_for_reference(
                                entry_id,
                                entry_state.return_type,
                                ty,
                                &spec_args,
                            )
                            .ok()
                    })
                else {
                    continue;
                };
                if matches!(ret_ty, Some(ValueType::Rigid(_))) {
                    continue;
                }
                ret_ty
            } else {
                None
            };
            let mut signature = Signature::unread();
            signature.parameters = parameters;
            signature.result = result_type;
            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body(
                &mut context,
                &signatures,
                entry_id,
                handle,
                &entry_state,
                &spec_args,
                Vec::new(),
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            if !publish_layout_observation_scalar_applications(
                &context.layout_observations,
                &mut elaboration.module,
            ) {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(terminal_check_tables::names::MachineNames {
                machine: Box::from(machine_def.name.as_str(input.syntax)),
                declared: Some(machine_def.name.source_span()),
                state: Box::from("entry"),
                formals: formal_names
                    .into_iter()
                    .map(String::into_boxed_str)
                    .collect(),
                ..Default::default()
            });
            elaboration.names = names;
            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: Box::from(machine_def.name.as_str(input.syntax)),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }
    Ok(())
}
