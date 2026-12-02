//! Width, scalar-value, const-expression, requirement, record-receiver, and static-argument substitution.

use arena::HandleSpan;
use symbols::SymbolHandle;
use typed_trees::static_operand_binding::{Operand, Served, Stop, Value, unserved};

use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, TableNamePath,
};
use crate::source_state::references::StaticArgumentCall;
use crate::source_state::statement::StatementNode;
use crate::source_state::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBindingValue,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_state::{CopiedCallableBody, TypedTrees};

use super::requirements::Selection;
use super::sites::Site;
use super::symbol_order;

/// Closes each integer whose width is a value parameter, `u<N>` or `i<N>`,
/// in every type written since `type_start`. numeric_values.md,
/// "Width-indexed integers": `u13` and `u<13>` "are exactly the same type",
/// so with `13` for `N` the application is replaced by the builtin type of
/// that carrier, the very symbol the shorthand names; no later stage sees a
/// width that is still a name. A carrier no source spelled has no symbol
/// yet and is installed here.
///
/// "Zero widths ... reject": an application that gives such a parameter
/// zero, or a width no carrier has, is rejected at the call that applies it.
pub(super) fn substitute_widths(
    program: &mut TypedTrees,
    type_start: usize,
    operands: &[Operand],
) -> Served<()> {
    for operand in operands {
        let Some(literal) = operand
            .closed_value
            .as_ref()
            .and_then(Value::integer_literal)
        else {
            continue;
        };
        let table = &program.type_reference_table;
        let occurrences = table
            .type_reference_rows_from(type_start)
            .filter_map(|(handle, node)| {
                let TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } = node
                else {
                    return None;
                };
                let sign = program.symbols.integer_family(*base_symbol)?;
                let [argument] = table.type_reference_handles(*arguments) else {
                    return None;
                };
                // Copying the signature may already have replaced the binder
                // with this operand's own value reference; that exact handle
                // is the same width (`apply_copied_callable_interface`).
                let substituted = matches!(
                    operand.value,
                    StaticMachineBindingValue::Const(actual) if actual == *argument
                );
                (substituted
                    || matches!(
                        table.type_reference(*argument),
                        TypeReferenceNode::Named { symbol, .. } if *symbol == operand.parameter
                    ))
                .then_some((handle, sign))
            })
            .collect::<Vec<_>>();
        for (occurrence, sign) in occurrences {
            let letter = match sign {
                numerics::integer_carrier::IntegerSign::Unsigned => 'u',
                numerics::integer_carrier::IntegerSign::Signed => 'i',
            };
            let Some(carrier) = literal
                .value_u64()
                .filter(|width| *width > 0)
                .and_then(|width| numerics::integer_carrier::FixedInteger::new(sign, width))
            else {
                let width = literal.canonical_spelling();
                return Err(Stop::Rejected(format!(
                    "this application gives `{letter}<{}>` the width {width}: an integer width \
                     is a positive `u64`",
                    program.symbols.name(operand.parameter),
                )));
            };
            let replacement = program
                .fixed_integer_reference(carrier)
                .map_err(Stop::Defect)?;
            program
                .type_reference_table
                .substitute_from(occurrence, replacement)
                .map_err(Stop::Defect)?;
        }
    }
    Ok(())
}

/// Replaces each value parameter by its operand's closed value in every
/// expression written since `expression_start`: the generated machine's own
/// contract and body. A name that is the parameter and nothing more becomes
/// the value. An integer literal carries the parameter's type as its landing
/// and a Boolean has only the one type, so either is typed as the parameter
/// was.
pub(super) fn substitute_values(
    program: &mut TypedTrees,
    expression_start: usize,
    operands: &[Operand],
) -> Served<()> {
    if operands
        .iter()
        .all(|operand| operand.closed_value.is_none())
    {
        return Ok(());
    }
    let value_of = |symbol: SymbolHandle| {
        operands
            .iter()
            .find(|operand| operand.parameter == symbol)
            .and_then(|operand| operand.closed_value.as_ref())
    };
    let named = program
        .expression_table
        .iter_expressions_from(expression_start)
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Name(path)
                if path.symbol.is_valid()
                    && !path.static_application.is_valid()
                    && path.members.count() == 1 =>
            {
                value_of(path.symbol).map(|value| (handle, value))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    for (handle, value) in named {
        let node = value.expression(program)?;
        *program.expression_table.expression_mut(handle) = node;
    }
    // Fold field projections over newly materialized struct literals (such as
    // `Setting.minimum` after `Setting` becomes `Configuration { minimum: 7 }`)
    // so both contract clauses and bodies see the projected field value directly.
    loop {
        let projections = program
            .expression_table
            .iter_expressions_from(expression_start)
            .filter_map(|(handle, node)| {
                let ExpressionNode::Member(member) = node else {
                    return None;
                };
                let ExpressionNode::StructLiteral(literal) =
                    program.expression_table.expression(member.receiver)
                else {
                    return None;
                };
                if literal.case_symbol.is_some() {
                    return None;
                }
                let field_symbol = member.selection.field_symbol();
                let field_name = member.member.as_str();
                let field = program
                    .expression_table
                    .struct_fields(literal.fields)
                    .iter()
                    .find(|field| {
                        (field_symbol.is_valid() && field.field_symbol == field_symbol)
                            || (!field_name.is_empty() && field.name.as_str() == field_name)
                    })?;
                Some((handle, field.value))
            })
            .collect::<Vec<_>>();
        if projections.is_empty() {
            break;
        }
        for (handle, field_value) in projections {
            let copied = program.expression_table.copy_graph(None, field_value);
            let node = program.expression_table.expression(copied.root).clone();
            *program.expression_table.expression_mut(handle) = node;
        }
    }
    Ok(())
}

/// Evaluates closed integer `ConstExpression` type references copied into a
/// specialized machine (`Index<Count + 1>` after `Count = 3` -> `Index<4>`)
/// and settles them in place so type identity and downstream readers see the
/// canonical literal form. A closed expression with no value (`Count + 1`
/// after `Count = 255` with `Count: u8`, or a division by zero) refuses the
/// application rather than settling a number its carrier does not hold.
pub(super) fn settle_const_expressions(
    program: &mut TypedTrees,
    type_start: usize,
    operands: &[Operand],
) -> Served<()> {
    let mut candidates = Vec::new();
    for (handle, node) in program
        .type_reference_table
        .type_reference_rows_from(type_start)
    {
        if let TypeReferenceNode::ConstExpression(expression) = node
            && let Some(value) = substituted_const_int(program, *expression, operands)?
        {
            candidates.push((handle, value));
        }
    }
    for (handle, value) in candidates {
        typed_trees::constant_arguments::settle_const_argument(
            program,
            handle,
            ExpressionNode::Integer(value),
        )
        .map_err(Stop::Rejected)?;
    }
    Ok(())
}

/// The integer value of a const expression once each value parameter is
/// its operand's literal, which carries the parameter's type as its landing.
/// The fold is exact (`const_integer::exact_value`): `None` leaves an
/// expression it cannot decide as written, and a closed expression with no
/// value is refused.
pub(super) fn substituted_const_int(
    program: &TypedTrees,
    expression: ExpressionHandle,
    operands: &[Operand],
) -> Served<Option<numeric_literals::IntegerLiteral>> {
    use crate::source_state::const_integer::{ExactInteger, Operators, exact_value};
    let operand_literal = |path: &TableNamePath| {
        if !path.symbol.is_valid()
            || path.static_application.is_valid()
            || path.members.count() != 1
        {
            return None;
        }
        operands
            .iter()
            .find(|operand| operand.parameter == path.symbol)
            .and_then(|operand| operand.closed_value.as_ref())
            .and_then(Value::integer_literal)
            .cloned()
    };
    match exact_value(
        &program.expression_table,
        expression,
        Operators::Ring,
        &operand_literal,
    ) {
        ExactInteger::Value { value, landing } => {
            let literal = numeric_literals::IntegerLiteral::from_integer(value);
            Ok(Some(match landing {
                Some(landing) => literal.with_landing(landing),
                None => literal,
            }))
        }
        ExactInteger::Undecided => Ok(None),
        ExactInteger::Refused(refusal) => Err(Stop::Rejected(format!(
            "the constant argument `{}` of this application has no value: {refusal}",
            program.expression_table.display_name(expression)
        ))),
    }
}

/// Folds a struct literal const expression (such as `Configuration { minimum: Base + 4 }`)
/// once enclosing value parameters are supplied, producing a new struct literal
/// whose fields carry their closed values.
pub(super) fn substituted_const_struct(
    program: &mut TypedTrees,
    expression: ExpressionHandle,
    operands: &[Operand],
) -> Served<Option<ExpressionHandle>> {
    use crate::source_state::expression::TableStructLiteralField;
    if !program.expression_table.expression_is_valid(expression) {
        return Ok(None);
    }
    let ExpressionNode::StructLiteral(literal) =
        program.expression_table.expression(expression).clone()
    else {
        return Ok(None);
    };
    let written_fields = program
        .expression_table
        .struct_fields(literal.fields)
        .to_vec();
    let mut folded_fields = Vec::with_capacity(written_fields.len());
    let mut changed = false;
    for field in written_fields {
        let value = if let Some(integer) = substituted_const_int(program, field.value, operands)? {
            changed = true;
            program
                .expression_table
                .insert(ExpressionNode::Integer(integer))
        } else if let Some(nested) = substituted_const_struct(program, field.value, operands)? {
            changed = true;
            nested
        } else if matches!(
            program.expression_table.expression(field.value),
            ExpressionNode::Boolean(_)
        ) {
            field.value
        } else {
            return Ok(None);
        };
        folded_fields.push(TableStructLiteralField {
            name: field.name,
            field_symbol: field.field_symbol,
            value,
        });
    }
    if !changed {
        return Ok(None);
    }
    let mut folded = literal;
    folded.fields = program.expression_table.insert_struct_fields(folded_fields);
    Ok(Some(
        program
            .expression_table
            .insert(ExpressionNode::StructLiteral(folded)),
    ))
}

/// Points each copied call through an implementation parameter at the
/// operation the implementation selected for that requirement. The call
/// keeps the binding the author wrote, which still names the parameter's
/// requirement, and drops the qualifier that named the parameter: the
/// generated machine has no parameter to qualify by.
pub(super) fn select_requirements(
    program: &mut TypedTrees,
    body: &CopiedCallableBody,
    selections: &[Selection],
) {
    if selections.is_empty() {
        return;
    }
    let selected = |target: SymbolHandle| {
        selections
            .iter()
            .find(|selection| selection.placeholder == target)
            .map(|selection| selection.dispatch.clone())
    };
    let calls = program
        .expression_table
        .iter_expressions_from(body.first_expression)
        .take(body.expression_count)
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Call(call) => selected(call.target_symbol).map(|found| (handle, found)),
            _ => None,
        })
        .collect::<Vec<_>>();
    for (handle, dispatch) in calls {
        if let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle) {
            call.target_symbol = dispatch.realization_state;
            call.receiver = ExpressionHandle::invalid();
            call.static_requirement_dispatch = Some(dispatch);
        }
    }
    for &handle in &body.statements {
        if let StatementNode::Call(call) = program.statement_table.statement_mut(handle)
            && let Some(dispatch) = selected(call.target_symbol)
        {
            call.target_symbol = dispatch.realization_state;
            call.receiver_root_symbol = SymbolHandle::invalid();
            call.receiver_symbol = SymbolHandle::invalid();
            call.receiver = HandleSpan::empty();
            call.static_requirement_dispatch = Some(dispatch);
        }
    }
}

/// Classify operation-record receivers while they still name their authored
/// binders. The operands already retain the exact schema-checked application.
/// General const expression substitution can then replace ordinary value uses
/// without erasing receiver provenance. Member checks wait for the copier to
/// apply the enclosing arguments to the call's complete target metadata.
pub(super) fn copied_record_receivers<'a>(
    program: &TypedTrees,
    bodies: impl Iterator<Item = &'a CopiedCallableBody>,
    operands: &[Operand],
) -> Vec<(Site, SymbolHandle, SymbolHandle, TypeReferenceHandle)> {
    let mut records = operands
        .iter()
        .filter_map(|operand| {
            let StaticMachineBindingValue::Const(reference) = operand.value else {
                return None;
            };
            let symbol = operand.argument.symbol;
            let resolved = if program.conformance_by_symbol(symbol).is_some()
                || program
                    .trait_definition_by_symbol(symbol)
                    .is_some_and(|trait_| trait_.is_boundary)
            {
                Some(symbol)
            } else if program.const_declaration_by_symbol(symbol).is_some()
                && let Ok(selected) = program.named_record_selection(symbol)
            {
                match selected.target {
                    crate::source_state::trait_definition::StaticRecordTarget::Implementation(
                        conformance,
                    ) => Some(conformance),
                    crate::source_state::trait_definition::StaticRecordTarget::BoundarySlotView {
                        slot,
                        ..
                    } => Some(slot),
                }
            } else {
                None
            };
            resolved.map(|selected| (operand.parameter, selected, reference))
        })
        .collect::<Vec<_>>();
    let mut receivers = Vec::new();
    if records.is_empty() {
        return receivers;
    }
    records.sort_unstable_by_key(|(parameter, _, _)| symbol_order(*parameter));
    let selected_record = |parameter| {
        records
            .binary_search_by_key(&symbol_order(parameter), |(parameter, _, _)| {
                symbol_order(*parameter)
            })
            .ok()
            .map(|position| records[position])
    };
    for body in bodies {
        receivers.extend(
            program
                .expression_table
                .iter_expressions_from(body.first_expression)
                .take(body.expression_count)
                .filter_map(|(handle, node)| match node {
                    ExpressionNode::Call(call) if !call.build_selection.is_valid() => program
                        .expression_table
                        .name_path_node(call.receiver)
                        .and_then(|path| selected_record(path.symbol))
                        .map(|(binder, selected, reference)| {
                            (Site::Expression(handle), binder, selected, reference)
                        }),
                    _ => None,
                }),
        );
        for &handle in &body.statements {
            let record = program
                .statement_table
                .statement(handle)
                .as_call()
                .filter(|call| call.receiver_root_symbol == call.receiver_symbol)
                .and_then(|call| {
                    selected_record(call.receiver_symbol).map(|(binder, selected, reference)| {
                        (Site::Statement(handle), binder, selected, reference)
                    })
                });
            if let Some(record) = record {
                receivers.push(record);
            }
        }
    }
    receivers
}

pub(super) fn substitute_record_receivers(
    program: &mut TypedTrees,
    receivers: &[(Site, SymbolHandle, SymbolHandle, TypeReferenceHandle)],
) -> Served<()> {
    for &(site, binder, selected, reference) in receivers {
        let call = site.call(program).ok_or(Stop::Defect(
            "a copied static record call changed its statement or expression kind",
        ))?;
        let target = match call {
            StaticArgumentCall::Expression(_, call) => call.target_symbol,
            StaticArgumentCall::Statement(call) => call.target_symbol,
        };
        program
            .static_record_bound_requirement(program.symbols.get(binder).parent, binder, target)
            .map_err(Stop::Rejected)?
            .ok_or(unserved("record receiver lost its declared schema"))?;
        let application = call.application();
        if !program
            .expression_table
            .static_machine_application_is_valid(application)
        {
            return Err(Stop::Defect("record receiver lost its source application"));
        }
        let source = program
            .expression_table
            .static_machine_application_mut(application);
        if source
            .source_record_receiver
            .is_some_and(|known| known != binder)
        {
            return Err(Stop::Defect("record call changed its original receiver"));
        }
        source.source_record_receiver = Some(binder);
        let is_boundary_slot = program
            .trait_definition_by_symbol(selected)
            .is_some_and(|trait_| trait_.is_boundary);
        let requirement_application = if is_boundary_slot {
            let slot_decl = program
                .trait_definition_by_symbol(selected)
                .ok_or(unserved(
                    "boundary slot receiver lost its trait declaration",
                ))?;
            let (declaring_owner, _) = program.trait_machine_signature(target).ok_or(unserved(
                "a static record call lost its exact declared requirement",
            ))?;
            crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(slot_decl)
                .declaring_scope(program, declaring_owner.symbol)
                .ok_or(unserved(
                    "boundary slot does not inherit the called requirement's declaring trait",
                ))?;
            TypeReferenceHandle::invalid()
        } else {
            let binder_owner = program.symbols.get(binder).parent;
            if matches!(
                program.type_reference_table.type_reference(reference),
                crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. }
                    if *base_symbol == selected
            ) {
                program
                    .prepare_applied_callable_signatures_for_application(binder_owner, reference)
                    .map_err(unserved)?;
            }
            let applied_scope =
                crate::source_state::trait_definition::AppliedTraitScope::from_conformance_type_reference(
                    program,
                    reference,
                    binder_owner,
                );
            program
                .named_conformance_member_at(selected, target, applied_scope)
                .map_err(unserved)?
                .ok_or(unserved(
                    "a static record call lost its exact declared requirement",
                ))?;
            // If the caller supplied a `const` alias of a named conformance,
            // point `requirement_application` at the resolved conformance itself.
            // Preserve applied generic conformances (`Selected<7>`) with their
            // explicit arguments so member specialization closes them.
            if matches!(
                program.type_reference_table.type_reference(reference),
                crate::source_state::types::TypeReferenceNode::Named { symbol, .. }
                    if *symbol == selected
            ) || matches!(
                program.type_reference_table.type_reference(reference),
                crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. }
                    if *base_symbol == selected
            ) {
                reference
            } else {
                let name = crate::source_state::name::Identifier::generated(
                    program.symbols.name(selected),
                );
                program.type_reference_table.insert(
                    crate::source_state::types::TypeReferenceNode::Named {
                        symbol: selected,
                        name,
                    },
                )
            }
        };
        match site {
            Site::Expression(handle) => {
                let ExpressionNode::Call(call) = program.expression_table.expression(handle) else {
                    return Err(Stop::Defect("a copied static record lost its exact call"));
                };
                let receiver = call.receiver;
                let ExpressionNode::Name(path) = program.expression_table.expression_mut(receiver)
                else {
                    return Err(Stop::Defect(
                        "a static record receiver changed its expression kind",
                    ));
                };
                path.head_symbol = selected;
                path.symbol = selected;
                if let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle)
                {
                    call.requirement_application = requirement_application;
                }
            }
            Site::Statement(handle) => {
                let StatementNode::Call(call) = program.statement_table.statement_mut(handle)
                else {
                    return Err(Stop::Defect("a copied static record lost its exact call"));
                };
                call.receiver_root_symbol = selected;
                call.receiver_symbol = selected;
            }
            Site::MachineValue(_) => {}
        }
    }
    Ok(())
}

/// Replaces each parameter a copied call passes on as a static argument
/// (`forward<T>` in the body of `relay`) by the operand's own argument. The
/// copied application is then unbound again, with this machine as its
/// holder, so it is bound and served from its new arguments like an
/// authored one.
///
/// A Build selection, `Build::select_provider::<Reading<Tag>, Provider<Tag>>(..)`
/// in a helper generic in `Tag`, is left exactly as written. Its operands
/// are not static arguments of a machine to generate: they are the request
/// the call was authored with, which names the helper's parameters by their
/// declarations. provider_selection.md, "Declaration and choice": "Helpers
/// forward that argument", and a selection keeps the declaration that wrote
/// it as its author. So the generated machine holds the authored request,
/// and whoever reads the selection takes the value of each parameter from
/// this machine's application (`MachineSpecialization::binding_application`,
/// read by `crate::source_state::product_operand::capture_static_environment`).
fn replace_static_arguments(
    program: &mut TypedTrees,
    arguments: &mut [StaticMachineArgument],
    operands: &[Operand],
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
) -> Served<()> {
    for argument in arguments {
        argument.authored_machine_application = StaticMachineApplicationHandle::invalid();
        if let Some(operand) = operands
            .iter()
            .find(|operand| operand.parameter == argument.symbol)
        {
            if matches!(
                operand.value,
                StaticMachineBindingValue::RuntimeValue { .. }
            ) {
                if let Some((_, applied)) = substitutions
                    .iter()
                    .find(|(binder, _)| *binder == operand.parameter)
                    && let TypeReferenceNode::Named { symbol, .. } =
                        *program.type_reference_table.type_reference(*applied)
                {
                    argument.symbol = symbol;
                    argument.type_reference = *applied;
                }
                continue;
            }
            *argument = operand.argument.clone();
            if matches!(operand.value, StaticMachineBindingValue::Type(_))
                && let Some((_, applied)) = substitutions
                    .iter()
                    .find(|(binder, _)| *binder == operand.parameter)
            {
                argument.type_reference = *applied;
            }
            continue;
        }
        if argument.type_reference.is_valid()
            && let TypeReferenceNode::ConstExpression(expression) = *program
                .type_reference_table
                .type_reference(argument.type_reference)
        {
            if let Some(literal) = substituted_const_int(program, expression, operands)? {
                argument.type_reference = TypeReferenceHandle::invalid();
                argument.const_literal = Some(literal);
                argument.symbol = SymbolHandle::invalid();
                argument.path = Box::default();
                argument.type_reference = program
                    .static_operand_type_reference(argument)
                    .map_err(Stop::Defect)?;
                continue;
            }
            if let Some(folded) = substituted_const_struct(program, expression, operands)? {
                argument.symbol = SymbolHandle::invalid();
                argument.path = Box::default();
                argument.const_literal = None;
                argument.type_reference = program
                    .type_reference_table
                    .insert(TypeReferenceNode::ConstExpression(folded));
                continue;
            }
        }
        if let Some(application) = &mut argument.application {
            replace_static_arguments(program, &mut application.arguments, operands, substitutions)?;
            if application.member.is_valid() {
                let mut member = program
                    .expression_table
                    .static_member(application.member)
                    .ok_or(Stop::Defect(
                        "qualified static member has no owning expression record",
                    ))?
                    .clone();
                replace_static_arguments(
                    program,
                    std::slice::from_mut(&mut member),
                    operands,
                    substitutions,
                )?;
                *program
                    .expression_table
                    .static_member_mut(application.member)
                    .ok_or(Stop::Defect(
                        "qualified static member lost its owning expression record",
                    ))? = member;
            } else if argument.type_reference.is_valid()
                && argument.symbol.is_valid()
                && program.conformance_by_symbol(argument.symbol).is_some()
            {
                argument.type_reference = TypeReferenceHandle::invalid();
                argument.type_reference = program
                    .static_operand_type_reference(argument)
                    .map_err(Stop::Defect)?;
            }
        }
    }
    Ok(())
}

pub(super) fn substitute_arguments(
    program: &mut TypedTrees,
    body: &CopiedCallableBody,
    holder: SymbolHandle,
    operands: &[Operand],
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
) -> Served<()> {
    let mut callables = operands
        .iter()
        .filter_map(|operand| match &operand.value {
            StaticMachineBindingValue::Machine(argument) => {
                Some((operand.parameter, argument.symbol))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    callables.sort_unstable_by_key(|(binder, _)| symbol_order(*binder));
    let selected_callable = |target| {
        callables
            .binary_search_by_key(&symbol_order(target), |(binder, _)| symbol_order(*binder))
            .ok()
            .map(|position| callables[position].1)
    };
    let mut applications = Vec::new();
    let mut substitute_call = |program: &mut TypedTrees, site: Site| -> Served<()> {
        let Some(call) = site.static_fields_mut(program) else {
            return Ok(());
        };
        let mut arguments = call.arguments.clone();
        let target = *call.target;
        let target = program
            .closed_requirement_application(target)
            .map_or(target, |closed| closed.template);
        replace_static_arguments(program, &mut arguments, operands, substitutions)?;
        let mut interrupt = match site {
            Site::Expression(handle) => match program.expression_table.expression(handle) {
                ExpressionNode::Call(call) => call.installed_interrupt_operation.clone(),
                _ => None,
            },
            Site::Statement(handle) => match program.statement_table.statement(handle) {
                StatementNode::Call(call) => call.installed_interrupt_operation.clone(),
                _ => None,
            },
            Site::MachineValue(_) => None,
        };
        if let Some(request) = &mut interrupt {
            request.prepared = None;
            replace_static_arguments(
                program,
                std::slice::from_mut(&mut request.registrar),
                operands,
                substitutions,
            )?;
            replace_static_arguments(
                program,
                std::slice::from_mut(&mut request.timer_slot),
                operands,
                substitutions,
            )?;
        }
        if let Site::Expression(handle) = site
            && let ExpressionNode::Call(call) = program.expression_table.expression(handle)
            && call.callback_result_relation.is_valid()
        {
            if let Some(selected) = selected_callable(call.callback_result_relation) {
                let declaration = program
                    .unique_machine_by_entry_state_symbol(selected)
                    .map_or(selected, |(machine, _)| machine.symbol);
                if let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle)
                {
                    call.callback_result_relation = declaration;
                    call.target_symbol = declaration;
                }
            }
            return Ok(());
        }
        let call = site
            .static_fields_mut(program)
            .ok_or(Stop::Defect("a copied call lost its source occurrence"))?;
        *call.arguments = arguments;
        *call.target = target;
        let rebound = selected_callable(target);
        if let Some(selected) = rebound {
            *call.parameter = target;
            *call.target = selected;
        }
        applications.push((call.application, rebound.map(|selected| (target, selected))));
        if let Some(request) = interrupt {
            match site {
                Site::Expression(handle) => {
                    if let ExpressionNode::Call(call) =
                        program.expression_table.expression_mut(handle)
                    {
                        call.installed_interrupt_operation = Some(request);
                    }
                }
                Site::Statement(handle) => {
                    if let StatementNode::Call(call) = program.statement_table.statement_mut(handle)
                    {
                        call.installed_interrupt_operation = Some(request);
                    }
                }
                Site::MachineValue(_) => {}
            }
        }
        Ok(())
    };
    let calls = program
        .expression_table
        .iter_expressions_from(body.first_expression)
        .take(body.expression_count)
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Call(call) if !call.build_selection.is_valid() => {
                Some(Site::Expression(handle))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    for site in calls {
        substitute_call(program, site)?;
    }
    for &handle in &body.statements {
        match program.statement_table.statement(handle) {
            StatementNode::Call(_) => substitute_call(program, Site::Statement(handle))?,
            StatementNode::Transition(transition) => {
                let targets = transition.targets();
                for handle in targets {
                    if let crate::source_state::statement::TransitionTargetNode::Named {
                        path,
                        static_machine_parameter,
                        ..
                    } = program.statement_table.transition_target_mut(handle)
                        && let Some(target) = selected_callable(path.symbol)
                    {
                        *static_machine_parameter = path.symbol;
                        path.symbol = target;
                    }
                }
            }
            _ => {}
        }
    }
    for (application, rebound) in applications {
        if !application.is_valid() {
            continue;
        }
        let mut arguments = program
            .expression_table
            .static_machine_application_arguments_mut(application)
            .to_vec();
        let forwarded = arguments
            .iter()
            .enumerate()
            .filter_map(|(position, argument)| {
                let operand = operands
                    .iter()
                    .find(|operand| operand.parameter == argument.symbol)?;
                matches!(operand.value, StaticMachineBindingValue::Machine(_))
                    .then_some((u32::try_from(position).ok()?, operand.parameter))
            })
            .collect::<Vec<_>>();
        replace_static_arguments(program, &mut arguments, operands, substitutions)?;
        let table = &mut program.expression_table;
        table
            .static_machine_application_arguments_mut(application)
            .swap_with_slice(&mut arguments);
        table.set_static_machine_application_bindings(application, &[]);
        let entry = table.static_machine_application_mut(application);
        if let Some((old_target, new_target)) = rebound
            && entry.registration_operation == old_target
        {
            entry.registration_operation = new_target;
        }
        entry.lexical_owner = holder;
        entry.forwarded_machine_binders = forwarded.into_boxed_slice();
    }
    Ok(())
}
