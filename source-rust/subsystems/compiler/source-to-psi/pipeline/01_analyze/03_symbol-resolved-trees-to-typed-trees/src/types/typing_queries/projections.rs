use super::*;

/// Read a storage destination's declared type so its literal can retain the
/// same applied constructor. Bounds, case selection, access and establishment
/// remain obligations of the consuming lowered operation.
pub(crate) fn declared_place_type(
    program: &TypedTrees,
    state: &crate::source_state::state::State,
    target: ExpressionHandle,
) -> Result<TypeReferenceHandle, Diagnostic> {
    declared_projection_type(program, target, |path| {
        if path.reserved_result_of.is_valid() {
            return Err(crate::unavailable_judgment(
                "reserved result is not storage",
            ));
        }
        let binder = path
            .resolved_symbol()
            .ok_or_else(|| crate::unavailable_judgment("assignment storage binder"))?;
        program
            .declared_binding_type_by_symbol(state, binder)
            .ok_or_else(|| crate::unavailable_judgment("unique assignment storage declaration"))
    })
}

/// A value parameter has the carrier declared by its enclosing
/// telescope. A sibling declaration's parameter cannot type this operand.
pub(super) fn generic_value_type(
    program: &TypedTrees,
    mut scope: SymbolHandle,
    binder: SymbolHandle,
) -> Option<TypeReferenceHandle> {
    use crate::source_state::data::TypeParameterKind;

    let nodes = program.symbols.symbols().nodes();
    if !nodes.is_valid(binder) || program.symbols.get(binder).kind != SymbolKind::TypeParameter {
        return None;
    }
    for _ in 0..nodes.len() {
        if !nodes.is_valid(scope) {
            break;
        }
        let parameters = program.declaration_type_parameters(scope);
        let mut matches = parameters
            .iter()
            .filter(|parameter| parameter.symbol == binder);
        if let Some(parameter) = matches.next() {
            let (TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }) = parameter.kind
            else {
                return None;
            };
            return (matches.next().is_none()
                && program
                    .type_reference_table
                    .contains_type_reference(type_reference))
            .then_some(type_reference);
        }
        scope = program.declaration_scope_parent(scope);
    }
    None
}

/// Read the declared type of a binder (generic const/value parameter, ordinary
/// parameter, dependent-arrow binder, or arrow type binder) in a mathematical
/// definition.
fn mathematical_definition_value_type(
    program: &TypedTrees,
    definition: &crate::source_state::mathematical::MathematicalDefinition,
    binder: SymbolHandle,
) -> Option<TypeReferenceHandle> {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::mathematical::{MathematicalBody, MathematicalType};

    if let Some(parameter) = program
        .data_type_parameters
        .span_or_empty(definition.binders)
        .iter()
        .find(|parameter| parameter.symbol == binder)
    {
        let (TypeParameterKind::Const { type_reference }
        | TypeParameterKind::Value { type_reference }) = parameter.kind
        else {
            return None;
        };
        return Some(type_reference);
    }
    let ordinary_type = |handle| {
        program
            .mathematical_types
            .is_valid(handle)
            .then(|| match program.mathematical_type(handle) {
                MathematicalType::Ordinary(reference) => Some(*reference),
                _ => None,
            })
            .flatten()
    };
    if let Some(parameter) = program
        .mathematical_parameters(definition.parameters)
        .iter()
        .find(|parameter| parameter.symbol == binder)
    {
        return ordinary_type(parameter.ty);
    }
    if let MathematicalBody::DependentArrow { binders, .. } = definition.body
        && let Some(parameter) = program
            .mathematical_parameters(binders)
            .iter()
            .find(|parameter| parameter.symbol == binder)
    {
        return ordinary_type(parameter.ty);
    }
    let mut pending = Vec::new();
    pending.push(definition.result);
    for parameter in program.mathematical_parameters(definition.parameters) {
        pending.push(parameter.ty);
    }
    if let MathematicalBody::DependentArrow { binders, .. } = definition.body {
        for parameter in program.mathematical_parameters(binders) {
            pending.push(parameter.ty);
        }
    }
    let limit = program.mathematical_types.len();
    let mut steps = 0usize;
    while let Some(handle) = pending.pop() {
        if steps >= limit {
            break;
        }
        steps += 1;
        if !program.mathematical_types.is_valid(handle) {
            continue;
        }
        match program.mathematical_type(handle) {
            MathematicalType::Arrow {
                binder: arrow_binder,
                domain,
                codomain,
            } => {
                if *arrow_binder == Some(binder) {
                    return ordinary_type(*domain);
                }
                pending.push(*codomain);
                pending.push(*domain);
            }
            MathematicalType::Application { callee, .. } => pending.push(*callee),
            MathematicalType::Ordinary(_) => {}
        }
    }
    generic_value_type(program, definition.symbol, binder)
}

/// Read the declared type of a value in its exact callable context. A
/// contract's reserved result is a value of its declared return type, never
/// writable storage or a name resolved again by spelling.
pub(crate) fn declared_callable_value_type(
    program: &TypedTrees,
    owner: SymbolHandle,
    target: ExpressionHandle,
) -> Result<TypeReferenceHandle, Diagnostic> {
    if !program.symbols.symbols().nodes().is_valid(owner) {
        return Err(crate::unavailable_judgment("contract value owner"));
    }
    // Entry observation preserves the operand's complete declared type. This
    // is a value query, not a writable-place query or admission of an `old`
    // subject: the lowered reader still checks its input identity and phase.
    let table = &program.expression_table;
    if !table.expression_is_valid(target) {
        return Err(crate::unavailable_judgment("declared value expression"));
    }
    // A suffixed literal fixes its own carrier. Reading a receiving type here
    // could re-land it in a different carrier or silently drop its policy.
    let literal = match table.expression(target) {
        ExpressionNode::Integer(literal) => literal.landing().map(|landing| {
            (
                crate::source_state::types::builtin_type_atom(landing.landed_type),
                landing.domain,
            )
        }),
        ExpressionNode::Float(literal) => literal
            .landing()
            .map(|format| (float_literal_atom(format), ArithmeticDomain::Exact)),
        ExpressionNode::Boolean(_) => Some((BuiltinTypeAtom::Bool, ArithmeticDomain::Exact)),
        ExpressionNode::Call(call) if call.callback_result_relation.is_valid() => {
            Some((BuiltinTypeAtom::Bool, ArithmeticDomain::Exact))
        }
        _ => None,
    };
    if let Some((atom, policy)) = literal {
        let symbol = program
            .symbols
            .builtin_atom_symbol(atom)
            .ok_or_else(|| crate::unavailable_judgment("literal's retained carrier"))?;
        return program
            .type_reference_table
            .find_arithmetic_result_type_reference(symbol, policy)
            .ok_or_else(|| crate::unavailable_judgment("literal's retained qualified type"));
    }
    let mut target = target;
    for _ in 0..table.expression_count() {
        if !table.expression_is_valid(target) {
            break;
        }
        let crate::source_state::expression::ExpressionNode::Call(call) = table.expression(target)
        else {
            break;
        };
        if call.receiver.is_valid()
            || !call.machine_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
            || !program
                .symbols
                .symbols()
                .nodes()
                .is_valid(call.target_symbol)
            || program
                .symbols
                .builtin_function_for_symbol(call.target_symbol)
                != Some(symbols::BuiltinFunction::ContentOld)
        {
            break;
        }
        let [argument] = table.expression_handles(call.arguments) else {
            return Err(crate::unavailable_judgment("old input declared type arity"));
        };
        target = *argument;
    }
    if table.expression_is_valid(target)
        && let ExpressionNode::Name(path) = table.expression(target)
        && let Some(constant) = program.named_const_declaration(path)
    {
        return program
            .type_reference_table
            .contains_type_reference(constant.declared_type)
            .then_some(constant.declared_type)
            .ok_or_else(|| crate::unavailable_judgment("constant's declared type"));
    }
    let owner_kind = program.symbols.get(owner).kind;
    let (states, state, signature) = match owner_kind {
        SymbolKind::Machine => {
            let states = program
                .machine_by_symbol(owner)
                .map(|machine| program.machine_states(machine));
            let signature = if states.is_none() {
                program
                    .trait_machine_signature(owner)
                    .map(|(_, signature)| signature)
            } else {
                None
            };
            (states, None, signature)
        }
        SymbolKind::State => {
            let state = program.state_by_symbol(owner);
            let signature = if state.is_none() {
                program
                    .trait_machine_signature(owner)
                    .map(|(_, signature)| signature)
            } else {
                None
            };
            (None, state, signature)
        }
        // A structural callable alias's own clauses, and the copy a proof binder
        // retains, name the formals of that signature, as a trait machine's
        // clauses name its own. Only an owner that is no machine, state or trait
        // machine reads them, so a declaration keeps its own formals.
        SymbolKind::CallableContract => (
            None,
            None,
            program
                .runtime_callable_contracts
                .iter()
                .map(|(_, contract)| &contract.signature)
                .find(|signature| signature.symbol == owner),
        ),
        SymbolKind::TypeParameter => (None, None, program.proof_parameter_contract(owner)),
        SymbolKind::Data | SymbolKind::MathematicalDefinition => (None, None, None),
        _ => (
            None,
            None,
            program
                .trait_machine_signature(owner)
                .map(|(_, signature)| signature),
        ),
    };
    if states.is_none() && state.is_none() && signature.is_none() {
        if owner_kind == SymbolKind::MathematicalDefinition {
            let Some(definition) = program.mathematical_definition_by_symbol(owner) else {
                return Err(crate::unavailable_judgment("contract callable declaration"));
            };
            return declared_projection_type(program, target, |path| {
                if path.static_application.is_valid() || path.reserved_result_of.is_valid() {
                    return Err(crate::unavailable_judgment("mathematical clause value"));
                }
                let binder = path
                    .resolved_symbol()
                    .ok_or_else(|| crate::unavailable_judgment("contract value binder"))?;
                if !program.symbols.symbols().nodes().is_valid(binder) {
                    return Err(crate::unavailable_judgment("contract value binder"));
                }
                let reference = mathematical_definition_value_type(program, definition, binder)
                    .ok_or_else(|| crate::unavailable_judgment("contract value declaration"))?;
                program
                    .type_reference_table
                    .contains_type_reference(reference)
                    .then_some(reference)
                    .ok_or_else(|| crate::unavailable_judgment("contract value declared type"))
            });
        }
        // A data declaration's own `requires` names its fields bare
        // (`requires (root as -Handle) != 0`), each a value of the type the
        // declaration gives it.
        if owner_kind != SymbolKind::Data {
            return Err(crate::unavailable_judgment("contract callable declaration"));
        }
        let Some(definition) = program.unique_data_definition_by_symbol(owner) else {
            return Err(crate::unavailable_judgment("contract callable declaration"));
        };
        return declared_projection_type(program, target, |path| {
            if path.static_application.is_valid() || path.reserved_result_of.is_valid() {
                return Err(crate::unavailable_judgment("data clause value"));
            }
            if let Some(reference) = path
                .resolved_symbol()
                .and_then(|binder| generic_value_type(program, owner, binder))
            {
                return Ok(reference);
            }
            let field = path
                .resolved_symbol()
                .and_then(|binder| program.data_field(definition, binder))
                .ok_or_else(|| crate::unavailable_judgment("data clause field"))?;
            program
                .type_reference_table
                .contains_type_reference(field.type_reference)
                .then_some(field.type_reference)
                .ok_or_else(|| crate::unavailable_judgment("data clause field declared type"))
        });
    }
    declared_projection_type(program, target, |path| {
        if path.static_application.is_valid() {
            return Err(crate::unavailable_judgment("applied contract value"));
        }
        let reference = if path.reserved_result_of.is_valid() {
            if path.resolved_symbol().is_some()
                || program
                    .expression_table
                    .name_path_members(path.members)
                    .len()
                    != 1
                || program
                    .expression_table
                    .name_path_member_symbols(path.member_symbols)
                    .iter()
                    .any(|symbol| symbol.is_valid())
            {
                return Err(crate::unavailable_judgment("reserved result identity"));
            }
            let result_owner = path.reserved_result_of;
            let mut results = states
                .into_iter()
                .flatten()
                .chain(state)
                .filter(|state| state.symbol == result_owner)
                .map(|state| state.return_type)
                .chain(
                    signature
                        .filter(|signature| signature.symbol == result_owner)
                        .map(|signature| signature.return_type),
                );
            let reference = results
                .next()
                .ok_or_else(|| crate::unavailable_judgment("result of another callable"))?;
            if results.next().is_some() {
                return Err(crate::unavailable_judgment(
                    "ambiguous contract result owner",
                ));
            }
            reference
        } else {
            let binder = path
                .resolved_symbol()
                .ok_or_else(|| crate::unavailable_judgment("contract value binder"))?;
            if !program.symbols.symbols().nodes().is_valid(binder) {
                return Err(crate::unavailable_judgment("contract value binder"));
            }
            let mut declarations = states
                .into_iter()
                .flatten()
                .chain(state)
                .filter_map(|state| program.declared_binding_type_by_symbol(state, binder))
                .chain(generic_value_type(program, owner, binder))
                .chain(signature.into_iter().flat_map(|signature| {
                    program
                        .state_signature_parameters(signature)
                        .iter()
                        .filter(move |parameter| parameter.symbol == binder)
                        .map(|parameter| parameter.type_reference)
                }));
            let reference = declarations
                .next()
                .ok_or_else(|| crate::unavailable_judgment("contract value declaration"))?;
            if declarations.next().is_some() {
                return Err(crate::unavailable_judgment(
                    "ambiguous contract value declaration",
                ));
            }
            reference
        };
        program
            .type_reference_table
            .contains_type_reference(reference)
            .then_some(reference)
            .ok_or_else(|| crate::unavailable_judgment("contract value declared type"))
    })
}

pub(super) fn declared_projection_type(
    program: &TypedTrees,
    target: ExpressionHandle,
    mut root_type: impl FnMut(&TableNamePath) -> Result<TypeReferenceHandle, Diagnostic>,
) -> Result<TypeReferenceHandle, Diagnostic> {
    const INLINE_SPINE_CAPACITY: usize = 4;
    if let Some(projection) = program.package_projection(target) {
        return Ok(projection.result_type);
    }
    let table = &program.expression_table;
    let mut inline_spine = [ExpressionHandle::invalid(); INLINE_SPINE_CAPACITY];
    let mut inline_len = 0usize;
    let mut overflow_spine = Vec::new();
    let mut cursor = target;
    // Scratch grows only with this expression spine. The arena's existing
    // count bounds malformed cycles without allocating a whole-arena bitmap.
    for _ in 0..table.expression_count() {
        if !table.expression_is_valid(cursor) {
            break;
        }
        match table.expression(cursor) {
            ExpressionNode::Name(path) => {
                let names = table.name_path_members(path.members);
                let selected = table.name_path_member_symbols(path.member_symbols);
                if names.is_empty() || (!selected.is_empty() && selected.len() != names.len()) {
                    return Err(crate::unavailable_judgment(
                        "assignment storage path roster",
                    ));
                }
                if let Some(binder) = path.resolved_symbol()
                    && selected
                        .first()
                        .is_some_and(|symbol| symbol.is_valid() && *symbol != binder)
                {
                    return Err(crate::unavailable_judgment(
                        "assignment storage binder identity",
                    ));
                }
                let mut reference = root_type(path)?;
                for (position, name) in names.iter().enumerate().skip(1) {
                    reference = declared_field_type(
                        program,
                        reference,
                        name.as_str(),
                        selected.get(position).copied().unwrap_or_default(),
                    )?;
                }
                let spine_iter = overflow_spine
                    .into_iter()
                    .rev()
                    .chain(inline_spine[..inline_len].iter().copied().rev());
                for expression in spine_iter {
                    reference = match table.expression(expression) {
                        ExpressionNode::Unary(unary)
                            if unary.operator == UnaryOperator::Dereference =>
                        {
                            let base = program
                                .type_reference_table
                                .unconstrained_type_reference(reference);
                            let TypeReferenceNode::Reference { referee, .. } =
                                program.type_reference_table.type_reference(base)
                            else {
                                return Err(crate::unavailable_judgment(
                                    "dereference of non-reference storage",
                                ));
                            };
                            *referee
                        }
                        ExpressionNode::Member(member) => declared_field_type(
                            program,
                            reference,
                            member.member.as_str(),
                            member.selection.field_symbol(),
                        )?,
                        ExpressionNode::Indexed(indexed)
                            if table.range_node(indexed.index).is_none() =>
                        {
                            collection_element_type(program, reference)?
                        }
                        _ => {
                            return Err(crate::unavailable_judgment("assignment storage selector"));
                        }
                    };
                    if !program
                        .type_reference_table
                        .contains_type_reference(reference)
                    {
                        return Err(crate::unavailable_judgment(
                            "assignment selected type occurrence",
                        ));
                    }
                }
                return Ok(reference);
            }
            ExpressionNode::Member(member) => {
                if inline_len < INLINE_SPINE_CAPACITY {
                    inline_spine[inline_len] = cursor;
                    inline_len += 1;
                } else {
                    overflow_spine.push(cursor);
                }
                cursor = member.receiver;
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
                if inline_len < INLINE_SPINE_CAPACITY {
                    inline_spine[inline_len] = cursor;
                    inline_len += 1;
                } else {
                    overflow_spine.push(cursor);
                }
                cursor = unary.operand;
            }
            ExpressionNode::Indexed(index) => {
                if inline_len < INLINE_SPINE_CAPACITY {
                    inline_spine[inline_len] = cursor;
                    inline_len += 1;
                } else {
                    overflow_spine.push(cursor);
                }
                cursor = index.collection;
            }
            _ => break,
        }
    }
    Err(crate::unavailable_judgment("assignment storage expression"))
}

pub(crate) fn declared_projection_field<'program>(
    program: &'program TypedTrees,
    reference: TypeReferenceHandle,
    name: &str,
    selected: SymbolHandle,
) -> Result<&'program DataField, Diagnostic> {
    let carrier = program
        .type_reference_table
        .peeled_type_reference(reference);
    let data = projected_field_owner(program, carrier)
        .ok_or_else(|| crate::unavailable_judgment("assignment field application"))?;
    let payload = if selected == SymbolHandle::invalid() {
        None
    } else {
        if !program.is_record_field_declaration(selected) {
            return Err(crate::unavailable_judgment("assignment field identity"));
        }
        let parent = program.symbols.get(selected).parent;
        if program.symbols.get(parent).kind == SymbolKind::Variant {
            let case = program
                .data_constructor_case(carrier, data.symbol, parent)
                .ok_or_else(|| crate::unavailable_judgment("assignment field identity"))?;
            Some(program.data_payload_fields(case))
        } else if program.symbols.get(data.symbol).kind == SymbolKind::Trait
            && program.symbols.get(selected).kind == SymbolKind::State
        {
            let actual = program
                .data_constructor_field(carrier, data.symbol, selected)
                .ok_or_else(|| crate::unavailable_judgment("assignment field identity"))?;
            return Ok(actual);
        } else {
            program
                .data_constructor_definition(carrier, parent)
                .ok_or_else(|| crate::unavailable_judgment("assignment field identity"))?;
            None
        }
    };
    // A case payload uses its exact selected namespace. Reading that
    // declaration supplies its type, not a fact that the case is active.
    let field = if let Some(payload_fields) = payload {
        let mut fields = payload_fields
            .iter()
            .filter(|field| field.name.as_str() == name);
        let field = fields
            .next()
            .ok_or_else(|| crate::unavailable_judgment("assignment field declaration"))?;
        if fields.next().is_some() {
            return Err(crate::unavailable_judgment("assignment field identity"));
        }
        field
    } else {
        let mut fields = program
            .data_members(data)
            .iter()
            .filter_map(crate::source_state::data::DataMember::as_field)
            .filter(|field| field.name.as_str() == name);
        let field = fields
            .next()
            .ok_or_else(|| crate::unavailable_judgment("assignment field declaration"))?;
        if fields.next().is_some() {
            return Err(crate::unavailable_judgment("assignment field identity"));
        }
        field
    };
    if selected != SymbolHandle::invalid() {
        let actual = program
            .data_constructor_field(carrier, data.symbol, selected)
            .ok_or_else(|| crate::unavailable_judgment("assignment field identity"))?;
        if actual.symbol != field.symbol {
            return Err(crate::unavailable_judgment("assignment field identity"));
        }
    }
    Ok(field)
}

pub(crate) fn declared_field_type(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    name: &str,
    selected: SymbolHandle,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let field = declared_projection_field(program, reference, name, selected)?;
    collection_field_type(program, reference, field.symbol)
}
