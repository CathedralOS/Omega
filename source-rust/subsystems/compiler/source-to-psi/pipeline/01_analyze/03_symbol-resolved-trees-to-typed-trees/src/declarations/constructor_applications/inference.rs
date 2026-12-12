//! Type-argument inference for constructors, arrays, references, and call results.

use diagnostics::Diagnostic;
use symbols::BuiltinTypeAtom;

use super::call_selection::same_closed_type;
use super::operand_types::unify;
use crate::source_state::TypedTrees;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::name::Identifier;
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};

pub(super) fn builtin(
    program: &mut TypedTrees,
    atom: BuiltinTypeAtom,
) -> Option<TypeReferenceHandle> {
    let symbol = program.symbols.builtin_atom_symbol(atom)?;
    if let Some(existing) = program
        .type_reference_table
        .find_named_type_reference(symbol)
    {
        return Some(existing);
    }
    let name = Identifier::generated(program.symbols.name(symbol));
    Some(
        program
            .type_reference_table
            .insert(TypeReferenceNode::Named { symbol, name }),
    )
}

/// Each written reference layer keeps the complete type of its operand.
pub(super) fn reference_formation_type(
    program: &mut TypedTrees,
    referee: TypeReferenceHandle,
    access: language_core::ReferenceAccess,
) -> TypeReferenceHandle {
    program
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee,
            access,
            lifetime: None,
        })
}

pub(super) fn infer_recording(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    active: &mut Vec<ExpressionHandle>,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    infer(program, value, active, Some(mutated))
}

pub(super) fn infer(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    active: &mut Vec<ExpressionHandle>,
    mut mutated: Option<&mut Vec<ExpressionHandle>>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    if !program.expression_table.expression_is_valid(value) {
        return Ok(None);
    }
    if let Some(projection) = program.package_projection(value) {
        return Ok(Some(projection.result_type));
    }
    let retained = program
        .expression_table
        .constructed_value_type_reference(value);
    if retained.is_valid() {
        return Ok(Some(retained));
    }
    if active.contains(&value) {
        return Err(Diagnostic::error(
            "constructor type inference encountered a cyclic expression",
        )
        .with_refusal_kind(diagnostics::TypingRefusalKind::ConstructorInferenceInvalid));
    }
    enum InferNode {
        StructLiteral {
            application_type: TypeReferenceHandle,
            type_symbol: symbols::SymbolHandle,
            fields: arena::HandleSpan<crate::source_state::expression::TableStructLiteralField>,
            case_symbol: Option<symbols::SymbolHandle>,
        },
        Member {
            receiver: ExpressionHandle,
            field_symbol: symbols::SymbolHandle,
        },
        Borrow {
            target: ExpressionHandle,
            access: language_core::ReferenceAccess,
        },
        ArrayLiteral,
        Integer(Option<numeric_literals::IntegerLanding>),
        Float(Option<numeric_literals::FloatFormat>),
        Boolean,
        Name(crate::source_state::expression::TableNamePath),
        Call {
            target_symbol: symbols::SymbolHandle,
            authored_machine_application:
                crate::source_state::static_applications::StaticMachineApplicationHandle,
        },
        Direct(TypeReferenceHandle),
        Unhandled,
    }
    let kind = match program.expression_table.expression(value) {
        ExpressionNode::StructLiteral(literal) => InferNode::StructLiteral {
            application_type: literal.application_type,
            type_symbol: literal.type_symbol,
            fields: literal.fields,
            case_symbol: literal.case_symbol,
        },
        ExpressionNode::Member(member) => InferNode::Member {
            receiver: member.receiver,
            field_symbol: member.selection.field_symbol(),
        },
        // The owner selects the range operator and its access in retain_borrow_type.
        ExpressionNode::Borrow(borrow)
            if program
                .expression_table
                .indexed_node(borrow.target)
                .is_some_and(|indexed| {
                    program.expression_table.range_node(indexed.index).is_some()
                }) =>
        {
            InferNode::Unhandled
        }
        ExpressionNode::Borrow(borrow) => InferNode::Borrow {
            target: borrow.target,
            access: borrow.access,
        },
        ExpressionNode::ArrayLiteral(_) => InferNode::ArrayLiteral,
        ExpressionNode::Integer(literal) => InferNode::Integer(literal.landing()),
        ExpressionNode::Float(literal) => InferNode::Float(literal.landing()),
        ExpressionNode::Boolean(_) => InferNode::Boolean,
        ExpressionNode::Name(path) => InferNode::Name(*path),
        ExpressionNode::Call(call) => InferNode::Call {
            target_symbol: call.target_symbol,
            authored_machine_application: call.authored_machine_application,
        },
        ExpressionNode::ZeroValue(reference) | ExpressionNode::TypeExpression(reference) => {
            InferNode::Direct(*reference)
        }
        _ => InferNode::Unhandled,
    };
    if matches!(kind, InferNode::Unhandled) {
        return Ok(None);
    }
    active.push(value);
    let result = match kind {
        InferNode::StructLiteral {
            application_type,
            type_symbol,
            fields: literal_fields,
            case_symbol,
        } => {
            if application_type.is_valid() {
                Some(application_type)
            } else if type_symbol.is_valid()
                && program.symbols.symbols().nodes().is_valid(type_symbol)
                && program.symbols.get(type_symbol).kind == symbols::SymbolKind::Data
                && let Some((data_symbol, data_name, has_lifetimes, parameters)) = program
                    .unique_data_definition_by_symbol(type_symbol)
                    .map(|data| {
                        let has_lifetimes = !data.lifetime_parameters.is_empty();
                        let type_parameters = program.data_type_parameters(data);
                        let parameters = if !has_lifetimes && !type_parameters.is_empty() {
                            Some(type_parameters.to_vec())
                        } else {
                            None
                        };
                        (
                            data.symbol,
                            data.name.clone(),
                            has_lifetimes,
                            (type_parameters.is_empty(), parameters),
                        )
                    })
            {
                let (is_non_generic, parameters) = parameters;
                // Lifetime-bearing data names its declaration here but not
                // its regions; `infer_operand_bindings_recording` keeps such
                // a bare name from becoming a generic argument.
                if is_non_generic {
                    Some(
                        program
                            .type_reference_table
                            .insert(TypeReferenceNode::Named {
                                symbol: data_symbol,
                                name: data_name,
                            }),
                    )
                } else if !has_lifetimes && let Some(parameters) = parameters {
                    let mut inferred = vec![None; parameters.len()];
                    let field_count = program.expression_table.struct_fields(literal_fields).len();
                    for index in 0..field_count {
                        let (field_symbol, field_value) = {
                            let field =
                                &program.expression_table.struct_fields(literal_fields)[index];
                            (field.field_symbol, field.value)
                        };
                        if let Some(declared) = crate::types::typing_queries::exact_declared_field(
                            program,
                            field_symbol,
                        )
                        .map(|field| field.type_reference)
                        {
                            infer_operand_bindings_recording(
                                program,
                                declared,
                                field_value,
                                &parameters,
                                &mut inferred,
                                active,
                                mutated.as_deref_mut(),
                            )?;
                        }
                    }
                    // Only the canonical locator vocabulary defines inactive
                    // coordinates to be zero. Ordinary generic data must have
                    // every argument determined by its payload or destination.
                    if inferred.iter().any(Option::is_none)
                        && matches!(
                            program.core_vocabulary(data_symbol),
                            Some(language_core::core_vocabulary::CoreVocabulary::ExternalBinding(
                                language_core::core_vocabulary::ExternalBindingVocabulary::ForeignBinding
                                | language_core::core_vocabulary::ExternalBindingVocabulary::DllImport
                                | language_core::core_vocabulary::ExternalBindingVocabulary::ForeignExport
                            ))
                        )
                    {
                        let used: Vec<_> = program
                            .unique_data_definition_by_symbol(type_symbol)
                            .into_iter()
                            .flat_map(|data| program.data_members(data).iter())
                            .filter_map(|member| match member {
                                crate::source_state::data::DataMember::Variant(case)
                                    if Some(case.symbol) == case_symbol =>
                                {
                                    Some(case)
                                }
                                _ => None,
                            })
                            .flat_map(|case| program.data_payload_fields(case))
                            .flat_map(|field| {
                                crate::source_state::references::collect_type_symbol_dependencies(
                                    program,
                                    field.type_reference,
                                )
                            })
                            .collect();
                        for (parameter, argument) in parameters.iter().zip(&mut inferred) {
                            if argument.is_none()
                                && !used.contains(&parameter.symbol)
                                && matches!(parameter.kind, TypeParameterKind::Const { .. })
                            {
                                *argument = Some(integer_argument(program, 0));
                            }
                        }
                    }
                    if let Some(arguments) = inferred.into_iter().collect::<Option<Vec<_>>>() {
                        let arguments = program
                            .type_reference_table
                            .insert_type_reference_handles(arguments);
                        Some(
                            program
                                .type_reference_table
                                .insert(TypeReferenceNode::Generic {
                                    base_symbol: data_symbol,
                                    base_name: data_name,
                                    arguments,
                                    lifetime_arguments: Vec::new(),
                                }),
                        )
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        }
        InferNode::Member {
            receiver,
            field_symbol,
        } => infer(program, receiver, active, mutated.as_deref_mut())?.and_then(|receiver| {
            let member_name = match program.expression_table.expression(value) {
                ExpressionNode::Member(member) => member.member.as_str(),
                _ => return None,
            };
            let field = crate::types::typing_queries::declared_field_type(
                program,
                receiver,
                member_name,
                field_symbol,
            )
            .ok()?;
            let owner = program.type_reference_table.peeled_type_reference(receiver);
            program.instantiate_data_member_type(field, owner).ok()
        }),
        InferNode::Borrow { target, access } => {
            infer(program, target, active, mutated.as_deref_mut())?
                .map(|referee| reference_formation_type(program, referee, access))
        }
        InferNode::ArrayLiteral => {
            infer_array(program, value, None, active, mutated.as_deref_mut())?
        }
        InferNode::Integer(landing) => landing.and_then(|landing| {
            let reference = builtin(
                program,
                crate::source_state::types::builtin_type_atom(landing.landed_type),
            )?;
            crate::types::type_reference::retain_arithmetic_result_type(
                &program.symbols,
                &mut program.tables.type_reference_table,
                reference,
                Some(landing.domain),
            );
            let TypeReferenceNode::Named { symbol, .. } =
                program.type_reference_table.type_reference(reference)
            else {
                return None;
            };
            program
                .type_reference_table
                .find_arithmetic_result_type_reference(*symbol, landing.domain)
        }),
        InferNode::Float(landing) => landing.and_then(|format| {
            builtin(
                program,
                crate::types::typing_queries::float_literal_atom(format),
            )
        }),
        InferNode::Boolean => builtin(program, BuiltinTypeAtom::Bool),
        InferNode::Name(path) => {
            if let Some(constant) = program.named_const_declaration(&path) {
                Some(constant.declared_type)
            } else {
                path.resolved_symbol().and_then(|binder| {
                    let owner = program.symbols.get(binder).parent;
                    if program.symbols.get(binder).kind == symbols::SymbolKind::TypeParameter {
                        return program.declaration_type_parameters(owner).iter().find_map(
                            |parameter| {
                                (parameter.symbol == binder)
                                    .then_some(&parameter.kind)
                                    .and_then(|kind| match kind {
                                        TypeParameterKind::Const { type_reference }
                                        | TypeParameterKind::Value { type_reference } => {
                                            Some(*type_reference)
                                        }
                                        _ => None,
                                    })
                            },
                        );
                    }
                    if !owner.is_valid() || !program.symbols.symbols().nodes().is_valid(owner) {
                        return None;
                    }
                    let state = match program.symbols.get(owner).kind {
                        symbols::SymbolKind::State => program.state_by_symbol(owner),
                        symbols::SymbolKind::Machine => program
                            .machine_by_symbol(owner)
                            .and_then(|machine| program.machine_states(machine).first()),
                        _ => None,
                    }?;
                    crate::types::typing_queries::declared_place_type(program, state, value).ok()
                })
            }
        }
        InferNode::Call {
            target_symbol,
            authored_machine_application,
        } => call_result(program, value, target_symbol, authored_machine_application)?,
        InferNode::Direct(reference) => Some(reference),
        InferNode::Unhandled => unreachable!("handled before pushing active"),
    };
    active.pop();
    if let Some(reference) = result
        && matches!(
            program.expression_table.expression(value),
            ExpressionNode::StructLiteral(_)
        )
    {
        if let ExpressionNode::StructLiteral(literal) =
            program.expression_table.expression_mut(value)
        {
            literal.application_type = reference;
        }
        program
            .expression_table
            .set_constructed_value_type_reference(value, reference);
        if let Some(mutated) = mutated {
            mutated.push(value);
        }
    }
    Ok(result)
}

// A candidate may ask for a literal's type, but it must not install that
// candidate's destination on the expression. Only ordinary landing after a
// unique choice may commit the receiving context.
pub(super) fn infer_at_destination(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    destination: TypeReferenceHandle,
    active: &mut Vec<ExpressionHandle>,
    mutated: Option<&mut Vec<ExpressionHandle>>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    if !program.expression_table.expression_is_valid(value) {
        return Ok(None);
    }
    if program
        .expression_table
        .constructed_value_type_reference(value)
        .is_valid()
    {
        return infer(program, value, active, mutated);
    }
    match program.expression_table.expression(value) {
        ExpressionNode::ArrayLiteral(_) => {
            if active.contains(&value) {
                return Err(Diagnostic::error(
                    "constructor type inference encountered a cyclic expression",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::ConstructorInferenceInvalid));
            }
            active.push(value);
            let result = infer_array(program, value, Some(destination), active, mutated);
            active.pop();
            result
        }
        _ => infer(program, value, active, mutated),
    }
}

pub(super) fn infer_array(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    destination: Option<TypeReferenceHandle>,
    active: &mut Vec<ExpressionHandle>,
    mut mutated: Option<&mut Vec<ExpressionHandle>>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    let receiving = destination.and_then(|destination| {
        crate::expressions::construction_destinations::array_literal_destination(
            program,
            value,
            destination,
        )
    });
    if destination.is_some() && receiving.is_none() {
        return Ok(None);
    }
    let ExpressionNode::ArrayLiteral(elements) = program.expression_table.expression(value) else {
        return Ok(None);
    };
    let elements_span = *elements;
    let elements_len = program
        .expression_table
        .expression_handles(elements_span)
        .len();
    let mut element_type = None;
    for index in 0..elements_len {
        let element = program.expression_table.expression_handles(elements_span)[index];
        let actual = if let Some((_, required)) = receiving {
            infer_at_destination(program, element, required, active, mutated.as_deref_mut())?
        } else {
            infer(program, element, active, mutated.as_deref_mut())?
        };
        let Some(actual) = actual else {
            return Ok(None);
        };
        if element_type.is_some_and(|previous| !same_closed_type(program, previous, actual)) {
            return Ok(None);
        }
        element_type = Some(actual);
    }
    let Some(element_type) = element_type.or_else(|| receiving.map(|(_, element)| element)) else {
        return Ok(None);
    };
    // A literal can form the received collection carrier; an existing array
    // or reference never reaches this path and keeps its written type.
    let node = if receiving.is_some_and(|(carrier, _)| {
        matches!(
            program.type_reference_table.type_reference(carrier),
            TypeReferenceNode::Slice { .. }
        )
    }) {
        TypeReferenceNode::Slice { element_type }
    } else {
        TypeReferenceNode::FixedArray {
            element_type,
            length: FixedArrayLength::Literal(elements_len),
        }
    };
    Ok(Some(program.type_reference_table.insert(node)))
}

pub(super) fn integer_argument(program: &mut TypedTrees, value: usize) -> TypeReferenceHandle {
    let literal = numeric_literals::IntegerLiteral::from_integer(value.into());
    let expression = program
        .expression_table
        .insert(ExpressionNode::Integer(literal));
    program
        .type_reference_table
        .insert(TypeReferenceNode::ConstExpression(expression))
}

/// A fixed-array field or parameter receives the literal's owned bytes.
/// Use their element type and exact width to infer the receiving declaration's
/// arguments. The same literal in an unconstrained expression is a shared view.
pub(super) fn infer_operand_bindings(
    program: &mut TypedTrees,
    formal: TypeReferenceHandle,
    value: ExpressionHandle,
    parameters: &[crate::source_state::data::TypeParameter],
    inferred: &mut [Option<TypeReferenceHandle>],
    active: &mut Vec<ExpressionHandle>,
) -> Result<(), Diagnostic> {
    infer_operand_bindings_recording(program, formal, value, parameters, inferred, active, None)
}

pub(super) fn infer_operand_bindings_recording(
    program: &mut TypedTrees,
    formal: TypeReferenceHandle,
    value: ExpressionHandle,
    parameters: &[crate::source_state::data::TypeParameter],
    inferred: &mut [Option<TypeReferenceHandle>],
    active: &mut Vec<ExpressionHandle>,
    mutated: Option<&mut Vec<ExpressionHandle>>,
) -> Result<(), Diagnostic> {
    if !program.expression_table.expression_is_valid(value)
        || !program.type_reference_table.contains_type_reference(formal)
    {
        return Ok(());
    }
    let carrier = program
        .type_reference_table
        .unconstrained_type_reference(formal);
    let actual = match (
        program.expression_table.expression(value),
        program.type_reference_table.type_reference(carrier),
    ) {
        (ExpressionNode::String(bytes), TypeReferenceNode::FixedArray { .. }) => {
            let length = FixedArrayLength::Literal(bytes.len());
            builtin(program, BuiltinTypeAtom::U8).map(|element_type| {
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::FixedArray {
                        element_type,
                        length,
                    })
            })
        }
        _ => infer(program, value, active, mutated)?,
    };
    if let Some(actual) = actual {
        bind_inferred_operand(program, formal, actual, parameters, inferred)?;
    }
    Ok(())
}

pub(super) fn bind_inferred_operand(
    program: &mut TypedTrees,
    formal: TypeReferenceHandle,
    actual: TypeReferenceHandle,
    parameters: &[crate::source_state::data::TypeParameter],
    inferred: &mut [Option<TypeReferenceHandle>],
) -> Result<(), Diagnostic> {
    // A bare name of lifetime-bearing data lacks its lifetime tuple, so it
    // cannot be a generic argument; the destination supplies that type.
    if !names_bare_lifetime_bearing_data(program, actual) {
        unify(program, formal, actual, parameters, inferred)?;
    }
    Ok(())
}

fn names_bare_lifetime_bearing_data(program: &TypedTrees, reference: TypeReferenceHandle) -> bool {
    let TypeReferenceNode::Named { symbol, .. } =
        program.type_reference_table.type_reference(reference)
    else {
        return false;
    };
    symbol.is_valid()
        && program.symbols.symbols().nodes().is_valid(*symbol)
        && program.symbols.get(*symbol).kind == symbols::SymbolKind::Data
        && program
            .unique_data_definition_by_symbol(*symbol)
            .is_some_and(|data| !data.lifetime_parameters.is_empty())
}

/// A call's result carries the same application as its declaration. Reading
/// that type does not claim the call satisfies its preconditions.
pub(super) fn call_result(
    program: &mut TypedTrees,
    expression: ExpressionHandle,
    target_symbol: symbols::SymbolHandle,
    authored_machine_application: crate::source_state::static_applications::StaticMachineApplicationHandle,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    if !target_symbol.is_valid() {
        return Ok(None);
    }
    let (result, params_meta) = {
        let (result, params) =
            if let Some((_, signature)) = program.trait_machine_signature(target_symbol) {
                if !signature.return_type.is_valid() {
                    return Ok(None);
                }
                let params = program.state_signature_type_parameters(signature);
                if params.is_empty() {
                    return Ok(Some(signature.return_type));
                }
                (signature.return_type, params)
            } else {
                let machine = if program.symbols.symbols().nodes().is_valid(target_symbol) {
                    match program.symbols.get(target_symbol).kind {
                        symbols::SymbolKind::Machine => program.machine_by_symbol(target_symbol),
                        symbols::SymbolKind::State => {
                            program.state_by_symbol(target_symbol).and_then(|state| {
                                program.machine_by_symbol(program.symbols.get(state.symbol).parent)
                            })
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let Some(machine) = machine else {
                    return Ok(None);
                };
                let Some(state) = program.machine_states(machine).first() else {
                    return Ok(None);
                };
                if !state.return_type.is_valid() {
                    return Ok(None);
                }
                let params = program.machine_type_parameters(machine);
                if params.is_empty() {
                    return Ok(Some(state.return_type));
                }
                (state.return_type, params)
            };
        let arguments_len = if authored_machine_application.is_valid() {
            program
                .expression_table
                .static_machine_application_arguments(authored_machine_application)
                .len()
        } else {
            let ExpressionNode::Call(call) = program.expression_table.expression(expression) else {
                return Ok(None);
            };
            call.machine_arguments.len()
        };
        if arguments_len != params.len() {
            return Ok(None);
        }
        let mut params_meta = Vec::with_capacity(params.len());
        for parameter in params.iter() {
            if !matches!(
                parameter.kind,
                TypeParameterKind::Type
                    | TypeParameterKind::Const { .. }
                    | TypeParameterKind::Value { .. }
            ) {
                return Ok(None);
            }
            params_meta.push((parameter.symbol, parameter.kind.is_const_or_value()));
        }
        (result, params_meta)
    };
    let mut substitutions = Vec::with_capacity(params_meta.len());
    for (index, (parameter_symbol, is_const_or_value)) in params_meta.into_iter().enumerate() {
        let argument = if authored_machine_application.is_valid() {
            program
                .expression_table
                .static_machine_application_arguments(authored_machine_application)[index]
                .clone()
        } else {
            let ExpressionNode::Call(call) = program.expression_table.expression(expression) else {
                return Ok(None);
            };
            call.machine_arguments[index].clone()
        };
        let Ok(reference) = program.static_operand_type_reference(&argument) else {
            return Ok(None);
        };
        if is_const_or_value
            && program
                .static_const_literal_from_type_reference(reference)
                .and_then(|literal| literal.value_u64())
                .and_then(|value| usize::try_from(value).ok())
                .is_none()
        {
            return Ok(None);
        }
        substitutions.push((parameter_symbol, reference));
    }
    program
        .tables
        .type_reference_table
        .instantiate(result, &substitutions, &program.tables.expression_table)
        .map(Some)
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::TypingRefusalKind::ConstructorInferenceInvalid)
        })
}
