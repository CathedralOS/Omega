//! Specialize closed applications of generic named implementations (`Impl<Args>`)
//! into closed `Conformance` declarations so trait arguments, static record operands,
//! and boundary calling policies read one ordinary closed conformance.

use arena::HandleSpan;
use symbols::{SymbolHandle, SymbolKind};
use typed_trees::data_applications;
use typed_trees::static_operand_binding::{Operand, Served, Stop, unserved};

use crate::source_state::expression::{
    ExpressionNode, StaticMachineArgument, StaticSymbolApplication,
};
use crate::source_state::name::Identifier;
use crate::source_state::static_applications::StaticMachineBindingValue;
use crate::source_state::trait_definition::{
    AppliedTraitScope, Conformance, ImplementationValueIdentity, TraitApplicationArguments,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_state::{
    CapturedMachineApplication, CapturedMachineDeclaration, CapturedMachineState, TypedTrees,
};

use super::GeneratedMachines;
use super::copy::{copied_symbol, copy_declarations};
use super::substitution::{substitute_widths, substituted_const_aggregate, substituted_const_int};

fn has_closeable_generic_conformance(program: &TypedTrees) -> bool {
    program.conformances().iter().any(|conformance| {
        !conformance.type_parameters.is_empty() && conformance.lifetime_parameters.is_empty()
    })
}

fn is_candidate_conformance_occurrence(
    program: &TypedTrees,
    occurrence: TypeReferenceHandle,
) -> bool {
    if !program
        .type_reference_table
        .contains_type_reference(occurrence)
    {
        return false;
    }
    match program.type_reference_table.type_reference(occurrence) {
        TypeReferenceNode::Generic { base_symbol, .. } => {
            base_symbol.is_valid()
                && program.symbols.symbols().nodes().is_valid(*base_symbol)
                && program.symbols.get(*base_symbol).kind == SymbolKind::Conformance
                && program
                    .conformance_by_symbol(*base_symbol)
                    .is_some_and(|conformance| {
                        !conformance.type_parameters.is_empty()
                            && conformance.lifetime_parameters.is_empty()
                    })
        }
        TypeReferenceNode::ConstExpression(expression) => {
            program.expression_table.expression_is_valid(*expression)
                && matches!(
                    program.expression_table.expression(*expression),
                    ExpressionNode::Name(path) if path.static_application.is_valid()
                )
        }
        _ => false,
    }
}

/// Close every applied generic implementation appearing inside trait requirements
/// (such as `|calling|::Calling<GenericPolicy<Box<u64>, PolicyWidth>>`),
/// trait refinements, or conformance trait arguments. Open applications whose
/// arguments still name enclosing binders are left untouched.
pub(super) fn close_declared_applications(
    program: &mut TypedTrees,
    generated: &mut GeneratedMachines,
) -> Served<()> {
    if !has_closeable_generic_conformance(program) {
        return Ok(());
    }
    let mut roots = Vec::new();
    for trait_def in program.traits() {
        let owner = trait_def.symbol;
        for requirement in program
            .trait_requirements(trait_def)
            .iter()
            .chain(trait_def.refines.iter())
        {
            if requirement.arguments.is_empty() {
                continue;
            }
            for &arg in program
                .type_reference_table
                .type_reference_handles(requirement.arguments)
            {
                if is_candidate_conformance_occurrence(program, arg) {
                    roots.push((owner, arg));
                }
            }
        }
    }
    for conformance in program.conformances() {
        if conformance.arguments.is_empty() {
            continue;
        }
        let owner = conformance.symbol;
        for &arg in program
            .type_reference_table
            .type_reference_handles(conformance.arguments)
        {
            if is_candidate_conformance_occurrence(program, arg) {
                roots.push((owner, arg));
            }
        }
    }
    for (owner, reference) in roots {
        close_type_reference(program, owner, reference, generated)?;
    }
    Ok(())
}

fn close_type_reference(
    program: &mut TypedTrees,
    supplying_owner: SymbolHandle,
    occurrence: TypeReferenceHandle,
    generated: &mut GeneratedMachines,
) -> Served<()> {
    if !program
        .type_reference_table
        .contains_type_reference(occurrence)
    {
        return Ok(());
    }
    let (base_symbol, mut static_args) =
        match program.type_reference_table.type_reference(occurrence) {
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } => {
                let base_symbol = *base_symbol;
                // Only close direct or nested applied conformances. Rewriting a
                // conformance argument inside a data type such as
                // `LayoutStorage<Pair, CAbiPolicy<Pair>>` here would split that
                // data type's identity from occurrences outside trait headers.
                if !base_symbol.is_valid()
                    || !program.symbols.symbols().nodes().is_valid(base_symbol)
                    || program.symbols.get(base_symbol).kind != SymbolKind::Conformance
                    || program.conformance_by_symbol(base_symbol).is_none()
                {
                    return Ok(());
                }
                let lifetime_arguments_empty = lifetime_arguments.is_empty();
                let arg_handles = program
                    .type_reference_table
                    .type_reference_handles(*arguments)
                    .to_vec();
                for &arg in &arg_handles {
                    close_type_reference(program, supplying_owner, arg, generated)?;
                }
                if !lifetime_arguments_empty {
                    return Ok(());
                }
                let Some(conformance) = program.conformance_by_symbol(base_symbol) else {
                    return Ok(());
                };
                if conformance.type_parameters.is_empty()
                    || !conformance.lifetime_parameters.is_empty()
                    || program.conformance_type_parameters(conformance).len() != arg_handles.len()
                {
                    return Ok(());
                }
                let mut converted = Vec::with_capacity(arg_handles.len());
                for &arg in &arg_handles {
                    let Ok(static_arg) = program.static_operand_from_type_reference(arg) else {
                        return Ok(());
                    };
                    converted.push(static_arg);
                }
                (base_symbol, converted)
            }
            TypeReferenceNode::ConstExpression(expression) => {
                let expression = *expression;
                if !program.expression_table.expression_is_valid(expression) {
                    return Ok(());
                }
                let ExpressionNode::Name(path) = program.expression_table.expression(expression)
                else {
                    return Ok(());
                };
                let app_handle = path.static_application;
                if !app_handle.is_valid() {
                    return Ok(());
                }
                let Some(member_arg) = program.expression_table.static_member(app_handle) else {
                    return Ok(());
                };
                let Some(application) = &member_arg.application else {
                    return Ok(());
                };
                if application.member.is_valid() {
                    return Ok(());
                }
                let base_symbol = if member_arg.symbol.is_valid() {
                    member_arg.symbol
                } else {
                    path.resolved_symbol().unwrap_or_default()
                };
                if !application.lifetime_arguments.is_empty()
                    || !base_symbol.is_valid()
                    || !program.symbols.symbols().nodes().is_valid(base_symbol)
                {
                    return Ok(());
                }
                let Some(conformance) = program.conformance_by_symbol(base_symbol) else {
                    return Ok(());
                };
                if conformance.type_parameters.is_empty()
                    || !conformance.lifetime_parameters.is_empty()
                    || program.conformance_type_parameters(conformance).len()
                        != application.arguments.len()
                {
                    return Ok(());
                }
                let args = application.arguments.to_vec();
                (base_symbol, args)
            }
            _ => return Ok(()),
        };
    close_static_arguments(program, &mut static_args, supplying_owner, generated)?;
    if !base_symbol.is_valid() || !program.symbols.symbols().nodes().is_valid(base_symbol) {
        return Ok(());
    }
    let Some(conformance) = program.conformance_by_symbol(base_symbol) else {
        return Ok(());
    };
    if conformance.type_parameters.is_empty() || !conformance.lifetime_parameters.is_empty() {
        return Ok(());
    }
    let param_slice = program.conformance_type_parameters(conformance);
    if param_slice.len() != static_args.len() {
        return Ok(());
    }
    let parameters = param_slice.to_vec();
    let Some(operands) = bind_closed_operands(program, &parameters, &static_args, supplying_owner)?
    else {
        return Ok(());
    };
    let closed_symbol = specialize_conformance(
        program,
        base_symbol,
        &static_args,
        &operands,
        supplying_owner,
        generated,
    )?;
    let replacement = named_type_reference(program, closed_symbol);
    program
        .type_reference_table
        .substitute_from(occurrence, replacement)
        .map_err(Stop::Defect)?;
    Ok(())
}

/// Close any applied generic implementation arguments inside a static call's
/// argument list (such as `selected::<Base + 4, Selected<Base + 4>>()` once
/// `Base` has been substituted). Returns `true` if any argument was rewritten.
pub(super) fn close_static_arguments(
    program: &mut TypedTrees,
    arguments: &mut [StaticMachineArgument],
    supplying_owner: SymbolHandle,
    generated: &mut GeneratedMachines,
) -> Served<bool> {
    if arguments.is_empty() {
        return Ok(false);
    }
    let mut changed = false;
    for argument in arguments {
        let Some(application) = &mut argument.application else {
            continue;
        };
        if application.member.is_valid() {
            continue;
        }
        if close_static_arguments(
            program,
            &mut application.arguments,
            supplying_owner,
            generated,
        )? {
            changed = true;
        }
        if !application.lifetime_arguments.is_empty()
            || !argument.symbol.is_valid()
            || !program.symbols.symbols().nodes().is_valid(argument.symbol)
        {
            continue;
        }
        let arg_len = application.arguments.len();
        let Some(conformance) = program.conformance_by_symbol(argument.symbol) else {
            continue;
        };
        if conformance.type_parameters.is_empty() || !conformance.lifetime_parameters.is_empty() {
            continue;
        }
        let param_slice = program.conformance_type_parameters(conformance);
        if param_slice.len() != arg_len {
            continue;
        }
        let conformance_symbol = conformance.symbol;
        let parameters = param_slice.to_vec();
        let app_args = &argument
            .application
            .as_ref()
            .expect("validated static application")
            .arguments;
        let Some(operands) = bind_closed_operands(program, &parameters, app_args, supplying_owner)?
        else {
            continue;
        };
        let closed_symbol = specialize_conformance(
            program,
            conformance_symbol,
            app_args,
            &operands,
            supplying_owner,
            generated,
        )?;
        argument.symbol = closed_symbol;
        argument.application = None;
        argument.type_reference = named_type_reference(program, closed_symbol);
        changed = true;
    }
    Ok(changed)
}

fn bind_closed_operands(
    program: &mut TypedTrees,
    parameters: &[crate::source_state::data::TypeParameter],
    arguments: &[StaticMachineArgument],
    supplying_owner: SymbolHandle,
) -> Served<Option<Vec<Operand>>> {
    let mut operands = Vec::with_capacity(parameters.len());
    for (parameter, argument) in parameters.iter().zip(arguments) {
        match Operand::read_after(program, parameter, argument, supplying_owner, &operands) {
            Ok(operand) => {
                if operand.is_open(program) {
                    return Ok(None);
                }
                operands.push(operand);
            }
            Err(Stop::Rejected(message)) => return Err(Stop::Rejected(message)),
            Err(Stop::Defect(message)) => return Err(Stop::Defect(message)),
            Err(Stop::Unserved(_)) => return Ok(None),
        }
    }
    Ok(Some(operands))
}

pub(super) fn specialize_conformance(
    program: &mut TypedTrees,
    template_symbol: SymbolHandle,
    source_arguments: &[StaticMachineArgument],
    operands: &[Operand],
    supplying_owner: SymbolHandle,
    generated: &mut GeneratedMachines,
) -> Served<SymbolHandle> {
    generated.get_or_generate_conformance(template_symbol, operands, |definitions| {
        let template = program
            .conformance_by_symbol(template_symbol)
            .cloned()
            .ok_or(Stop::Defect("applied implementation lost its conformance"))?;
        let parameters = program.conformance_type_parameters(&template).to_vec();
        Operand::require_nominal_callbacks(program, &parameters, operands, supplying_owner)?;

        let template_name = program.symbols.name(template_symbol);
        let mut generated_name = String::with_capacity(template_name.len() + 32);
        generated_name.push_str(template_name);
        generated_name.push_str("$specialized$");
        for (index, operand) in operands.iter().enumerate() {
            if index > 0 {
                generated_name.push('$');
            }
            generated_name.push_str(&operand.spelled(program));
        }
        generated_name.push('$');
        use std::fmt::Write as _;
        let _ = write!(generated_name, "{}", program.symbols.symbols().len() + 1);
        let closed_symbol = program.symbols.insert_generated_root_from(
            template_symbol,
            SymbolKind::Conformance,
            &generated_name,
        );

        let substitutions = operands
            .iter()
            .filter_map(|operand| match operand.value {
                StaticMachineBindingValue::Type(reference)
                | StaticMachineBindingValue::Const(reference)
                    if reference.is_valid() =>
                {
                    Some((operand.parameter, reference))
                }
                _ => None,
            })
            .collect::<Vec<_>>();

        let type_start = program.type_reference_table.type_reference_count();
        let arguments = if template.arguments.is_empty() {
            HandleSpan::empty()
        } else {
            let template_args = program
                .type_reference_table
                .type_reference_handles(template.arguments)
                .to_vec();
            let mut closed_args = Vec::with_capacity(template_args.len());
            let mut has_const_expression = false;
            for arg in template_args {
                let substituted = program
                    .substitute_type_parameters(arg, template_symbol, &substitutions)
                    .map_err(unserved)?;
                let argument = match program.type_reference_table.type_reference(substituted) {
                    TypeReferenceNode::Generic {
                        base_symbol,
                        arguments,
                        lifetime_arguments,
                        ..
                    } if lifetime_arguments.is_empty()
                        && program.symbols.symbols().nodes().is_valid(*base_symbol)
                        && program.symbols.get(*base_symbol).kind
                            == SymbolKind::MathematicalDefinition =>
                    {
                        let symbol = super::mathematical_definitions::relation(
                            program,
                            *base_symbol,
                            *arguments,
                            definitions,
                        )?;
                        named_type_reference(program, symbol)
                    }
                    TypeReferenceNode::ConstExpression(_) => {
                        has_const_expression = true;
                        substituted
                    }
                    _ => substituted,
                };
                closed_args.push(argument);
            }
            substitute_widths(program, type_start, operands)?;
            if has_const_expression {
                for arg in &mut closed_args {
                    if let TypeReferenceNode::ConstExpression(expr) =
                        *program.type_reference_table.type_reference(*arg)
                    {
                        if let Some(literal) = substituted_const_int(program, expr, operands)? {
                            let static_arg = StaticMachineArgument {
                                const_literal: Some(literal),
                                ..Default::default()
                            };
                            *arg = program
                                .static_operand_type_reference(&static_arg)
                                .map_err(Stop::Defect)?;
                        } else if let Some(folded) =
                            substituted_const_aggregate(program, expr, operands)?
                        {
                            *arg = program
                                .type_reference_table
                                .insert(TypeReferenceNode::ConstExpression(folded));
                        }
                    }
                }
            }
            if program.type_reference_table.type_reference_count() > type_start {
                data_applications::prepare_from(program, type_start).map_err(Stop::Rejected)?;
            }
            program
                .type_reference_table
                .insert_type_reference_handles(closed_args)
        };

        let mut rows = template.rows;
        let mut copied_members: Vec<(SymbolHandle, SymbolHandle, SymbolHandle)> =
            Vec::with_capacity(rows.len());
        let mut captured_declarations = Vec::with_capacity(rows.len());
        for row in &mut rows {
            if !row.source.owns_realization() {
                continue;
            }
            let (machine, state) = if let Some(&(_, machine, state)) = copied_members
                .iter()
                .find(|&&(original, _, _)| original == row.realization_machine)
            {
                (machine, state)
            } else {
                let copied = copy_declarations(program, row.realization_machine, operands)?;
                program
                    .symbols
                    .record_declaration_owner(copied.machine, closed_symbol)
                    .map_err(Stop::Defect)?;
                for (source, state) in &copied.originals {
                    let normalized_template_identity = program
                        .machine_callable_identity_text(source)
                        .ok_or(unserved("captured declaration has no callable identity"))?;
                    let params = program
                        .machine_type_parameters(source)
                        .iter()
                        .map(|parameter| parameter.symbol)
                        .chain(source.conformance_bounds.iter().map(|bound| bound.binder))
                        .map(|parameter| {
                            Ok((parameter, copied_symbol(&copied.symbols, parameter)?))
                        })
                        .collect::<Served<Vec<_>>>()?;
                    captured_declarations.push(CapturedMachineDeclaration {
                        template: source.symbol,
                        instance: copied_symbol(&copied.symbols, source.symbol)?,
                        normalized_template_identity,
                        states: program.captured_machine_states.insert_many([
                            CapturedMachineState {
                                template: state.symbol,
                                instance: copied_symbol(&copied.symbols, state.symbol)?,
                            },
                        ]),
                        parameters: params,
                    });
                }
                copied_members.push((row.realization_machine, copied.machine, copied.state));
                (copied.machine, copied.state)
            };
            row.realization_machine = machine;
            row.realization_state = state;
        }

        let mut closed = Conformance {
            symbol: closed_symbol,
            is_public: template.is_public,
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            trait_name: template.trait_name,
            trait_symbol: template.trait_symbol,
            trait_lifetime_arguments: template.trait_lifetime_arguments,
            arguments,
            alias: None,
            rows,
            value_identity: ImplementationValueIdentity::default(),
        };
        closed.value_identity = program.implementation_value_identity(&closed);
        program.push_conformance(closed);
        crate::passes::conformance_headers::prepare_for_conformance(program, closed_symbol)
            .map_err(unserved)?;

        if !captured_declarations.is_empty() {
            let whole_argument = StaticMachineArgument {
                symbol: template_symbol,
                path: Box::from([Identifier::generated(program.symbols.name(template_symbol))]),
                application: Some(Box::new(StaticSymbolApplication {
                    member: arena::Handle::invalid(),
                    lifetime_arguments: Box::default(),
                    arguments: source_arguments.to_vec().into_boxed_slice(),
                })),
                ..Default::default()
            };
            // The caller supplies the implementation's parameters. Keep that frame
            // alongside the trait arguments so its members retain their selection.
            let references = source_arguments
                .iter()
                .map(|argument| program.static_operand_type_reference(argument))
                .collect::<Result<Vec<_>, _>>()
                .map_err(unserved)?;
            let template = program
                .conformance_by_symbol(template_symbol)
                .ok_or(Stop::Defect(
                    "applied implementation lost its source declaration",
                ))?;
            let closed = program
                .conformance_by_symbol(closed_symbol)
                .ok_or(Stop::Defect(
                    "applied implementation lost its closed declaration",
                ))?;
            let scope = AppliedTraitScope::from_conformance(program, closed)
                .and_then(|scope| {
                    scope.with_conformance_arguments(
                        program,
                        template,
                        TraitApplicationArguments {
                            lexical_owner: supplying_owner,
                            enclosing_data_applications: &[],
                            arguments: &references,
                            lifetimes: &[],
                        },
                    )
                })
                .ok_or(unserved(
                    "applied implementation lost its complete trait scope",
                ))?
                .environment()
                .retain(program)
                .map_err(unserved)?;
            let capture = program.prepare_conformance_argument_capture(
                template_symbol,
                supplying_owner,
                scope,
                &whole_argument,
            )?;
            let supplying_application = capture.callable_application;
            program
                .expression_table
                .set_static_machine_application_lifetimes(
                    supplying_application,
                    template_symbol,
                    &[],
                );
            program
                .captured_machine_applications
                .insert(CapturedMachineApplication {
                    declarations: captured_declarations,
                    supplying_application,
                    supplying_call: Default::default(),
                    conformance_application: capture,
                    closed_members: Vec::new(),
                });
        }

        Ok(closed_symbol)
    })
}

fn named_type_reference(program: &mut TypedTrees, symbol: SymbolHandle) -> TypeReferenceHandle {
    let name = Identifier::generated(program.symbols.name(symbol));
    program
        .type_reference_table
        .insert(TypeReferenceNode::Named { symbol, name })
}
