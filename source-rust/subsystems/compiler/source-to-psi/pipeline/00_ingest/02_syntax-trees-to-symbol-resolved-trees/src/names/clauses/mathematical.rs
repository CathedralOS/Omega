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
    let mut pending = Vec::new();
    let push_if_compound = |handle: MathematicalTypeHandle,
                            pending: &mut Vec<MathematicalTypeHandle>| {
        if !matches!(types.get(handle), MathematicalType::Ordinary(_)) {
            pending.push(handle);
        }
    };
    push_if_compound(definition.result, &mut pending);
    for param in parameters.span_or_empty(definition.parameters) {
        push_if_compound(param.ty, &mut pending);
    }
    if let MathematicalBody::DependentArrow { binders, .. } = definition.body {
        for param in parameters.span_or_empty(binders) {
            push_if_compound(param.ty, &mut pending);
        }
    }
    if pending.is_empty() {
        return Vec::new();
    }
    let mut result = Vec::new();
    collect_arrow_binders(pending, types, &mut result);
    result
}

pub(in crate::names) fn local_arrow_binders_in_type(
    root: MathematicalTypeHandle,
    types: &arena::RetainedArena<MathematicalType>,
) -> Vec<MathematicalTypeHandle> {
    if matches!(types.get(root), MathematicalType::Ordinary(_)) {
        return Vec::new();
    }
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
    let bind_level_name = |handle: crate::source_resolved::expression::ExpressionHandle,
                           expressions: &mut ExpressionTable| {
        let ExpressionNode::Name(path) = expressions.expression(handle) else {
            return;
        };
        if path.static_application.is_valid() {
            return;
        }
        let [name] = expressions.name_path_members(path.members) else {
            return;
        };
        let Some(binder) = binders
            .iter()
            .rev()
            .find(|b| b.name.as_str() == name.as_str())
        else {
            return;
        };
        let symbol = binder.symbol;
        let members = path.member_symbols;
        expressions.set_name_path_member_symbol_at_offset(members, 0, symbol);
        if let ExpressionNode::Name(path) = expressions.expression_mut(handle) {
            path.head_symbol = symbol;
            path.symbol = symbol;
        }
    };
    match expressions.expression(argument.expression) {
        ExpressionNode::Name(_) => {
            bind_level_name(argument.expression, expressions);
            return true;
        }
        ExpressionNode::Call(_) => {}
        _ => return true,
    }
    let mut pending = vec![argument.expression];
    while let Some(handle) = pending.pop() {
        match expressions.expression(handle) {
            ExpressionNode::Name(_) => bind_level_name(handle, expressions),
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
    roots_start: crate::lowering::lowerer::RootWatermarks,
) {
    let data_members = &program.tables.declarations.data_members;
    let trait_fields = &program.tables.declarations.trait_fields;
    let has_data_math_fields = program
        .roots
        .data_definitions
        .iter()
        .skip(roots_start.data_definitions)
        .any(|data| {
            data_members
                .span_or_empty(data.members)
                .iter()
                .any(|member| {
                    matches!(
                        member,
                        crate::source_resolved::data::DataMember::Field(field)
                            if field.mathematical_type.is_some()
                    )
                })
        });
    let has_trait_math_fields =
        program
            .roots
            .traits
            .iter()
            .skip(roots_start.traits)
            .any(|trait_definition| {
                trait_fields
                    .span_or_empty(trait_definition.fields)
                    .iter()
                    .any(|field| field.mathematical_type.is_some())
            });
    if roots_start.mathematical_definitions >= program.roots.mathematical_definitions.len()
        && !has_data_math_fields
        && !has_trait_math_fields
    {
        return;
    }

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
    let mut indexed_data_parameters: Vec<TypeParameter> = Vec::new();
    let mut indexed_data: Vec<(SymbolHandle, u32, u32)> = Vec::new();
    for data in &program.roots.data_definitions {
        let parameters = data_type_parameters.span_or_empty(data.type_parameters);
        if parameters.iter().any(|parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
            )
        }) {
            let start = indexed_data_parameters.len() as u32;
            indexed_data_parameters.extend_from_slice(parameters);
            let end = indexed_data_parameters.len() as u32;
            indexed_data.push((data.symbol, start, end));
        }
    }
    if indexed_data.len() > 1
        && !indexed_data.is_sorted_by_key(|(symbol, _, _)| symbol.arena_index())
    {
        indexed_data.sort_by_key(|(symbol, _, _)| symbol.arena_index());
    }
    let declared = |symbol: SymbolHandle| -> Option<&[TypeParameter]> {
        if indexed_data.is_empty() {
            return None;
        }
        let position = indexed_data
            .binary_search_by_key(&symbol.arena_index(), |(data, _, _)| data.arena_index())
            .ok()?;
        let (data, start, end) = indexed_data[position];
        (data == symbol).then(|| &indexed_data_parameters[start as usize..end as usize])
    };

    enum MathTypeStep {
        Type(MathematicalTypeHandle),
        Enter(crate::source_resolved::name::DiagnosticName, SymbolHandle),
        Leave,
    }
    let mut worklist: Vec<MathTypeStep> = Vec::new();
    let mut resolve_mathematical_type = |owner_symbol: SymbolHandle,
                                         root: MathematicalTypeHandle,
                                         scope: &mut Vec<TypeParameter>,
                                         expressions: &mut ExpressionTable,
                                         child_type_references: &mut TypeReferenceArena,
                                         mathematical_types: &mut arena::RetainedArena<
        MathematicalType,
    >| {
        worklist.clear();
        worklist.push(MathTypeStep::Type(root));
        while let Some(step) = worklist.pop() {
            let handle = match step {
                MathTypeStep::Type(handle) => handle,
                MathTypeStep::Enter(name, symbol) => {
                    scope.push(TypeParameter {
                        name,
                        symbol,
                        kind: TypeParameterKind::Type,
                        bounds: Default::default(),
                    });
                    continue;
                }
                MathTypeStep::Leave => {
                    scope.pop();
                    continue;
                }
            };
            match mathematical_types.get_mut(handle) {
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
                    let domain = *domain;
                    let codomain = *codomain;
                    if let Some((name, symbol)) = binder {
                        worklist.extend([
                            MathTypeStep::Leave,
                            MathTypeStep::Type(codomain),
                            MathTypeStep::Enter(name.clone(), *symbol),
                        ]);
                    } else {
                        worklist.push(MathTypeStep::Type(codomain));
                    }
                    worklist.push(MathTypeStep::Type(domain));
                }
                MathematicalType::Application { callee, arguments } => {
                    let callee = *callee;
                    let arguments = *arguments;
                    worklist.push(MathTypeStep::Type(callee));
                    for index in 0..arguments.len() {
                        let argument = expressions.expression_handles(arguments)[index];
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
        }
    };

    let mut local_type_parameters = Vec::new();
    for definition in definitions
        .iter()
        .skip(roots_start.mathematical_definitions)
    {
        local_type_parameters.clear();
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

        for parameter in mathematical_parameters.span_or_empty(definition.parameters) {
            resolve_mathematical_type(
                definition.symbol,
                parameter.ty,
                &mut local_type_parameters,
                expressions,
                child_type_references,
                mathematical_types,
            );
            local_type_parameters.push(TypeParameter {
                name: parameter.name.clone(),
                symbol: parameter.symbol,
                kind: TypeParameterKind::Type,
                bounds: Default::default(),
            });
        }
        // A return type can mention every preceding formal but no body-local binder.
        // Resolve it before appending `arrow_binders` in place so the body reuses
        // `local_type_parameters` without cloning the scope vector.
        resolve_mathematical_type(
            definition.symbol,
            definition.result,
            &mut local_type_parameters,
            expressions,
            child_type_references,
            mathematical_types,
        );
        let (arrow_binders, term) = match definition.body {
            MathematicalBody::Definition(term) => (arena::HandleSpan::empty(), Some(term)),
            MathematicalBody::DependentArrow { binders, body } => (binders, Some(body)),
            MathematicalBody::Assumption => (arena::HandleSpan::empty(), None),
        };
        let Some(term) = term else { continue };
        if !arrow_binders.is_empty() {
            for parameter in mathematical_parameters.span_or_empty(arrow_binders) {
                resolve_mathematical_type(
                    definition.symbol,
                    parameter.ty,
                    &mut local_type_parameters,
                    expressions,
                    child_type_references,
                    mathematical_types,
                );
                local_type_parameters.push(TypeParameter {
                    name: parameter.name.clone(),
                    symbol: parameter.symbol,
                    kind: TypeParameterKind::Type,
                    bounds: Default::default(),
                });
            }
        }
        assign_expression_symbols(
            expressions,
            child_type_references,
            type_constraints,
            symbols,
            definition.symbol,
            &local_type_parameters,
            term,
        );
    }

    // Resolve mathematical evidence field types on ordinary data declarations
    // and trait schemas using the same binder-scoped type/expression walk.
    let mut scope = local_type_parameters;
    if has_data_math_fields {
        for data in program
            .roots
            .data_definitions
            .iter()
            .skip(roots_start.data_definitions)
        {
            let members = data_members.span_or_empty(data.members);
            let Some(last_math_member) = members.iter().rposition(|member| {
                matches!(
                    member,
                    crate::source_resolved::data::DataMember::Field(field)
                        if field.mathematical_type.is_some()
                )
            }) else {
                continue;
            };
            scope.clear();
            scope.extend(
                data_type_parameters
                    .span_or_empty(data.type_parameters)
                    .iter()
                    .cloned(),
            );
            for (index, member) in members[..=last_math_member].iter().enumerate() {
                if let crate::source_resolved::data::DataMember::Field(field) = member {
                    if let Some(root) = field.mathematical_type {
                        resolve_mathematical_type(
                            data.symbol,
                            root,
                            &mut scope,
                            expressions,
                            child_type_references,
                            mathematical_types,
                        );
                    }
                    if index < last_math_member {
                        scope.push(TypeParameter {
                            name: field.name.clone(),
                            symbol: field.symbol,
                            kind: TypeParameterKind::Type,
                            bounds: Default::default(),
                        });
                    }
                }
            }
        }
    }

    if has_trait_math_fields {
        let trait_machine_signatures = &program.tables.declarations.trait_machine_signatures;
        for trait_definition in program.roots.traits.iter().skip(roots_start.traits) {
            let fields = trait_fields.span_or_empty(trait_definition.fields);
            let Some(last_math_field) = fields
                .iter()
                .rposition(|field| field.mathematical_type.is_some())
            else {
                continue;
            };
            scope.clear();
            scope.extend(
                data_type_parameters
                    .span_or_empty(trait_definition.type_parameters)
                    .iter()
                    .cloned(),
            );
            for machine in trait_machine_signatures.span_or_empty(trait_definition.machines) {
                scope.push(TypeParameter {
                    name: machine.name.clone(),
                    symbol: machine.symbol,
                    kind: TypeParameterKind::Type,
                    bounds: Default::default(),
                });
            }
            for (index, field) in fields[..=last_math_field].iter().enumerate() {
                if let Some(root) = field.mathematical_type {
                    resolve_mathematical_type(
                        trait_definition.symbol,
                        root,
                        &mut scope,
                        expressions,
                        child_type_references,
                        mathematical_types,
                    );
                }
                if index < last_math_field {
                    scope.push(TypeParameter {
                        name: field.name.clone(),
                        symbol: field.symbol,
                        kind: TypeParameterKind::Type,
                        bounds: Default::default(),
                    });
                }
            }
        }
    }
}
