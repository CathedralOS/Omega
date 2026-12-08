/*
    Mathematical `let`/`boundary let` declarations: name resolution inside
    their signature surfaces and transparent bodies.

    Every declaration contributes its binder/parameter children as the local
    scope. `Ordinary` mathematical type arms resolve through the shared type
    pass with the binders as local type parameters — so `u: core::Level` binds
    inside `A: core::Type<u>` — and a value binder named where applied data
    takes a value binds there too, so `Length` binds inside `Vector<Length,
    Total>`. `Application` argument expressions and
    `Definition` bodies share the proposition walk and the common callable
    declaration resolver. Each arrow binds its local symbol only inside its codomain.
*/

use crate::source_resolved::data::{TypeParameter, TypeParameterKind};
use crate::source_resolved::expression::{ExpressionNode, ExpressionTable};
use crate::source_resolved::mathematical::{MathematicalBody, MathematicalType};
use crate::source_resolved::types::{TypeReference, TypeReferenceArena};
use crate::source_symbols::SymbolTable;
use language_core::BuiltinFunction;
use symbols::FixedCoreDeclaration;

use crate::names::propositions::assign_expression_symbols;
use crate::source_resolved::mathematical::{
    MathematicalDefinition, MathematicalParameter, MathematicalTypeHandle,
};
use symbols::SymbolHandle;

/// The symbol table and its write-back use the same traversal so every
/// dependent arrow has its own declaration even when a binder name repeats.
pub(in crate::names) fn local_arrow_binders(
    definition: &MathematicalDefinition,
    parameters: &arena::RetainedArena<MathematicalParameter>,
    types: &arena::RetainedArena<MathematicalType>,
) -> Vec<MathematicalTypeHandle> {
    let mut pending = vec![definition.result];
    pending.extend(
        parameters
            .span_or_empty(definition.parameters)
            .iter()
            .map(|param| param.ty),
    );
    if let MathematicalBody::DependentArrow { binders, .. } = definition.body {
        pending.extend(
            parameters
                .span_or_empty(binders)
                .iter()
                .map(|param| param.ty),
        );
    }
    let mut result = Vec::new();
    collect_arrow_binders(pending, types, &mut result);
    result
}

pub(in crate::names) fn local_arrow_binders_in_type(
    root: MathematicalTypeHandle,
    types: &arena::RetainedArena<MathematicalType>,
) -> Vec<MathematicalTypeHandle> {
    let mut result = Vec::new();
    collect_arrow_binders(vec![root], types, &mut result);
    result
}

fn collect_arrow_binders(
    mut pending: Vec<MathematicalTypeHandle>,
    types: &arena::RetainedArena<MathematicalType>,
    result: &mut Vec<MathematicalTypeHandle>,
) {
    while let Some(handle) = pending.pop() {
        match types.get(handle) {
            MathematicalType::Arrow {
                binder,
                domain,
                codomain,
            } => {
                if binder.is_some() {
                    result.push(handle);
                }
                pending.extend([*codomain, *domain]);
            }
            MathematicalType::Application { callee, .. } => pending.push(*callee),
            MathematicalType::Ordinary(_) => {}
        }
    }
}
use crate::names::type_references::{
    assign_type_reference_symbol_with_locals_and_constraints, bind_binder_value_arguments,
};

/// The selected foundation sort puts its argument in the level grammar. The
/// same words outside that argument keep their ordinary declaration lookup.
pub(in crate::names) fn bind_sort_level(
    symbols: &SymbolTable,
    types: &TypeReferenceArena,
    expressions: &mut ExpressionTable,
    binders: &[TypeParameter],
    reference: &TypeReference,
) -> bool {
    let TypeReference::Generic(sort) = reference else {
        return false;
    };
    if !matches!(
        symbols.fixed_core_declaration_for_symbol(sort.base_symbol),
        Some(FixedCoreDeclaration::Type | FixedCoreDeclaration::Strict)
    ) {
        return false;
    }
    let [TypeReference::ConstExpression(argument)] = types.span_or_empty(sort.arguments) else {
        return false;
    };
    let mut pending = vec![argument.expression];
    while let Some(handle) = pending.pop() {
        match expressions.expression(handle) {
            ExpressionNode::Name(path) if !path.static_application.is_valid() => {
                let [name] = expressions.name_path_members(path.members) else {
                    continue;
                };
                let Some(binder) = binders
                    .iter()
                    .rev()
                    .find(|b| b.name.as_str() == name.as_str())
                else {
                    continue;
                };
                let symbol = binder.symbol;
                let members = path.member_symbols;
                expressions.set_name_path_member_symbol_at_offset(members, 0, symbol);
                if let ExpressionNode::Name(path) = expressions.expression_mut(handle) {
                    path.head_symbol = symbol;
                    path.symbol = symbol;
                }
            }
            ExpressionNode::Call(call)
                if !call.receiver.is_valid()
                    && call.target_is_static
                    && call.machine_arguments.is_empty()
                    && call.evidence_arguments.is_empty()
                    && call.operational_acknowledgement == Default::default() =>
            {
                let function = match call.target.as_str() {
                    "max" => BuiltinFunction::LevelMaximum,
                    "succ" => BuiltinFunction::LevelSuccessor,
                    _ => continue,
                };
                if call.callee.is_valid() {
                    let ExpressionNode::Name(path) = expressions.expression(call.callee) else {
                        continue;
                    };
                    if path.static_application.is_valid()
                        || expressions.name_path_members(path.members).len() != 1
                    {
                        continue;
                    }
                }
                pending.extend_from_slice(expressions.expression_handles(call.arguments));
                let symbol = symbols
                    .builtin_function_symbol(function)
                    .expect("the builtin catalog contains universe operations");
                if let ExpressionNode::Call(call) = expressions.expression_mut(handle) {
                    call.target_symbol = symbol;
                }
            }
            _ => {}
        }
    }
    true
}

pub(in crate::names) fn assign_mathematical_expression_symbols(
    program: &mut crate::source_resolved::SymbolResolvedTrees,
    symbols: &SymbolTable,
) {
    let data_type_parameters = &mut program.tables.declarations.data_type_parameters;
    let mathematical_parameters = &program.tables.declarations.mathematical_parameters;
    let mathematical_types = &mut program.tables.declarations.mathematical_types;
    let child_type_references = &mut program.tables.declarations.child_type_references;
    let type_constraints = &program.tables.types.constraints;
    let expressions = &mut program.tables.bodies.expressions;
    let definitions = &program.roots.mathematical_definitions;
    // The parameters of each data declaration that takes a value. A
    // definition's type that applies one names the definition's own value
    // binders where those parameters stand.
    let indexed_data = program
        .roots
        .data_definitions
        .iter()
        .filter_map(|data| {
            let parameters = data_type_parameters.span_or_empty(data.type_parameters);
            parameters
                .iter()
                .any(|parameter| {
                    matches!(
                        parameter.kind,
                        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
                    )
                })
                .then(|| (data.symbol, parameters.to_vec()))
        })
        .collect::<Vec<_>>();
    let declared = |symbol| {
        indexed_data
            .iter()
            .find(|(data, _)| *data == symbol)
            .map(|(_, parameters)| parameters.clone())
    };

    for definition in definitions {
        let mut local_type_parameters = Vec::with_capacity(definition.binders.len());
        for binder in data_type_parameters.span_mut_or_empty(definition.binders) {
            if let TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } = &mut binder.kind
            {
                assign_type_reference_symbol_with_locals_and_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &local_type_parameters,
                    type_reference,
                );
                bind_binder_value_arguments(
                    symbols,
                    expressions,
                    &declared,
                    child_type_references,
                    &local_type_parameters,
                    type_reference,
                );
            }
            local_type_parameters.push(binder.clone());
        }

        let mut resolve_type = |root, scope: &mut Vec<TypeParameter>| {
            enum Step {
                Type(MathematicalTypeHandle),
                Enter(crate::source_resolved::name::DiagnosticName, SymbolHandle),
                Leave,
            }
            let mut worklist = vec![Step::Type(root)];
            while let Some(step) = worklist.pop() {
                let handle = match step {
                    Step::Type(handle) => handle,
                    Step::Enter(name, symbol) => {
                        scope.push(TypeParameter {
                            name,
                            symbol,
                            kind: TypeParameterKind::Type,
                            bounds: Default::default(),
                        });
                        continue;
                    }
                    Step::Leave => {
                        scope.pop();
                        continue;
                    }
                };
                let mut node = mathematical_types.get(handle).clone();
                match &mut node {
                    MathematicalType::Ordinary(reference) => {
                        assign_type_reference_symbol_with_locals_and_constraints(
                            symbols,
                            child_type_references,
                            type_constraints,
                            scope,
                            reference,
                        );
                        match reference {
                            TypeReference::Named { symbol, name, .. } if !symbol.is_valid() => {
                                let resolved =
                                    crate::names::targets::resolve_free_call_target_symbol(
                                        symbols, name,
                                    );
                                if resolved.is_valid()
                                    && symbols.get(resolved).kind
                                        == symbols::SymbolKind::MathematicalDefinition
                                {
                                    *symbol = resolved;
                                }
                            }
                            TypeReference::Generic(generic) if !generic.base_symbol.is_valid() => {
                                let resolved =
                                    crate::names::targets::resolve_free_call_target_symbol(
                                        symbols,
                                        &generic.base_name,
                                    );
                                if resolved.is_valid()
                                    && symbols.get(resolved).kind
                                        == symbols::SymbolKind::MathematicalDefinition
                                {
                                    generic.base_symbol = resolved;
                                }
                            }
                            _ => {}
                        }
                        bind_binder_value_arguments(
                            symbols,
                            expressions,
                            &declared,
                            child_type_references,
                            scope,
                            reference,
                        );
                    }
                    MathematicalType::Arrow {
                        domain,
                        codomain,
                        binder,
                    } => {
                        if let Some((name, symbol)) = binder {
                            worklist.extend([
                                Step::Leave,
                                Step::Type(*codomain),
                                Step::Enter(name.clone(), *symbol),
                            ]);
                        } else {
                            worklist.push(Step::Type(*codomain));
                        }
                        worklist.push(Step::Type(*domain));
                    }
                    MathematicalType::Application { callee, arguments } => {
                        worklist.push(Step::Type(*callee));
                        for argument in expressions.expression_handles(*arguments).to_vec() {
                            assign_expression_symbols(
                                expressions,
                                child_type_references,
                                type_constraints,
                                symbols,
                                definition.symbol,
                                scope,
                                argument,
                            );
                        }
                    }
                }
                *mathematical_types.get_mut(handle) = node;
            }
        };
        let mut bind = |param: &MathematicalParameter, scope: &mut Vec<TypeParameter>| {
            resolve_type(param.ty, scope);
            scope.push(TypeParameter {
                name: param.name.clone(),
                symbol: param.symbol,
                kind: TypeParameterKind::Type,
                bounds: Default::default(),
            });
        };
        for parameter in mathematical_parameters.span_or_empty(definition.parameters) {
            bind(parameter, &mut local_type_parameters);
        }
        // A return type can mention every preceding formal but no body-local binder.
        let (arrow_binders, term) = match definition.body {
            MathematicalBody::Definition(term) => (arena::HandleSpan::empty(), Some(term)),
            MathematicalBody::DependentArrow { binders, body } => (binders, Some(body)),
            MathematicalBody::Assumption => (arena::HandleSpan::empty(), None),
        };
        let mut body_type_parameters = local_type_parameters.clone();
        for parameter in mathematical_parameters.span_or_empty(arrow_binders) {
            bind(parameter, &mut body_type_parameters);
        }
        resolve_type(definition.result, &mut local_type_parameters);
        let Some(term) = term else { continue };
        assign_expression_symbols(
            expressions,
            child_type_references,
            type_constraints,
            symbols,
            definition.symbol,
            &body_type_parameters,
            term,
        );
    }

    // Resolve mathematical evidence field types on ordinary data declarations
    // and trait schemas using the same binder-scoped type/expression walk.
    let data_members = &program.tables.declarations.data_members;
    let trait_machine_signatures = &program.tables.declarations.trait_machine_signatures;
    let trait_fields = &program.tables.declarations.trait_fields;
    let mut resolve_field_type = |owner_symbol: SymbolHandle,
                                  root: MathematicalTypeHandle,
                                  scope: &mut Vec<TypeParameter>| {
        enum Step {
            Type(MathematicalTypeHandle),
            Enter(crate::source_resolved::name::DiagnosticName, SymbolHandle),
            Leave,
        }
        let mut worklist = vec![Step::Type(root)];
        while let Some(step) = worklist.pop() {
            let handle = match step {
                Step::Type(handle) => handle,
                Step::Enter(name, symbol) => {
                    scope.push(TypeParameter {
                        name,
                        symbol,
                        kind: TypeParameterKind::Type,
                        bounds: Default::default(),
                    });
                    continue;
                }
                Step::Leave => {
                    scope.pop();
                    continue;
                }
            };
            let mut node = mathematical_types.get(handle).clone();
            match &mut node {
                MathematicalType::Ordinary(reference) => {
                    assign_type_reference_symbol_with_locals_and_constraints(
                        symbols,
                        child_type_references,
                        type_constraints,
                        scope,
                        reference,
                    );
                    match reference {
                        TypeReference::Named { symbol, name, .. } if !symbol.is_valid() => {
                            let resolved = crate::names::targets::resolve_free_call_target_symbol(
                                symbols, name,
                            );
                            if resolved.is_valid()
                                && symbols.get(resolved).kind
                                    == symbols::SymbolKind::MathematicalDefinition
                            {
                                *symbol = resolved;
                            }
                        }
                        TypeReference::Generic(generic) if !generic.base_symbol.is_valid() => {
                            let resolved = crate::names::targets::resolve_free_call_target_symbol(
                                symbols,
                                &generic.base_name,
                            );
                            if resolved.is_valid()
                                && symbols.get(resolved).kind
                                    == symbols::SymbolKind::MathematicalDefinition
                            {
                                generic.base_symbol = resolved;
                            }
                        }
                        _ => {}
                    }
                    bind_binder_value_arguments(
                        symbols,
                        expressions,
                        &declared,
                        child_type_references,
                        scope,
                        reference,
                    );
                }
                MathematicalType::Arrow {
                    domain,
                    codomain,
                    binder,
                } => {
                    if let Some((name, symbol)) = binder {
                        worklist.extend([
                            Step::Leave,
                            Step::Type(*codomain),
                            Step::Enter(name.clone(), *symbol),
                        ]);
                    } else {
                        worklist.push(Step::Type(*codomain));
                    }
                    worklist.push(Step::Type(*domain));
                }
                MathematicalType::Application { callee, arguments } => {
                    worklist.push(Step::Type(*callee));
                    for argument in expressions.expression_handles(*arguments).to_vec() {
                        assign_expression_symbols(
                            expressions,
                            child_type_references,
                            type_constraints,
                            symbols,
                            owner_symbol,
                            scope,
                            argument,
                        );
                    }
                }
            }
            *mathematical_types.get_mut(handle) = node;
        }
    };

    for data in &program.roots.data_definitions {
        let mut scope: Vec<TypeParameter> = data_type_parameters
            .span_or_empty(data.type_parameters)
            .to_vec();
        for member in data_members.span_or_empty(data.members) {
            if let crate::source_resolved::data::DataMember::Field(field) = member {
                if let Some(root) = field.mathematical_type {
                    resolve_field_type(data.symbol, root, &mut scope);
                }
                scope.push(TypeParameter {
                    name: field.name.clone(),
                    symbol: field.symbol,
                    kind: TypeParameterKind::Type,
                    bounds: Default::default(),
                });
            }
        }
    }

    for trait_definition in &program.roots.traits {
        if trait_definition.fields.is_empty() {
            continue;
        }
        let mut scope: Vec<TypeParameter> = data_type_parameters
            .span_or_empty(trait_definition.type_parameters)
            .to_vec();
        for machine in trait_machine_signatures.span_or_empty(trait_definition.machines) {
            scope.push(TypeParameter {
                name: machine.name.clone(),
                symbol: machine.symbol,
                kind: TypeParameterKind::Type,
                bounds: Default::default(),
            });
        }
        for field in trait_fields.span_or_empty(trait_definition.fields) {
            if let Some(root) = field.mathematical_type {
                resolve_field_type(trait_definition.symbol, root, &mut scope);
            }
            scope.push(TypeParameter {
                name: field.name.clone(),
                symbol: field.symbol,
                kind: TypeParameterKind::Type,
                bounds: Default::default(),
            });
        }
    }
}
