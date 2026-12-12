use super::*;

pub(crate) fn float_literal_atom(format: FloatFormat) -> BuiltinTypeAtom {
    match format {
        FloatFormat::F32 => BuiltinTypeAtom::F32,
        FloatFormat::F64 => BuiltinTypeAtom::F64,
    }
}

pub(crate) fn exact_declared_field(
    program: &TypedTrees,
    symbol: SymbolHandle,
) -> Option<&DataField> {
    program.unique_declared_field_by_symbol(symbol)
}

/// The parameters a call of `target` passes its arguments to, or `None` when
/// typing does not select them: a machine with no state, or a name that no
/// state, signature or operator answers alone. The caller records that on the
/// declaration holding the call rather than refusing the program.
pub(crate) fn call_target_parameters(
    program: &TypedTrees,
    target: SymbolHandle,
) -> Result<Option<arena::RootRows<'_, StateParameter>>, Diagnostic> {
    if !program.symbols.symbols().nodes().is_valid(target) {
        return Ok(None);
    }
    if let Some(application) = program.closed_requirement_application(target) {
        return Ok(Some(
            program.state_signature_parameters(application.signature),
        ));
    }
    match program.symbols.get(target).kind {
        SymbolKind::State => {
            if let Some(state) = program.state_by_symbol(target) {
                return Ok(Some(program.state_parameters(state)));
            }
        }
        SymbolKind::Machine => {
            if let Some(machine) = program.machine_by_symbol(target) {
                return Ok(program
                    .machine_states(machine)
                    .first()
                    .map(|state| program.state_parameters(state)));
            }
        }
        SymbolKind::MachineParameter => {
            if let Some((_, signature)) = program.machine_parameter_signature(target) {
                return Ok(Some(program.state_signature_parameters(signature)));
            }
        }
        SymbolKind::TypeParameter => {
            if let Some((_, signature)) = program.machine_parameter_signature(target) {
                return Ok(Some(program.state_signature_parameters(signature)));
            }
            if let Some(contract) = program.proof_parameter_contract(target) {
                return Ok(Some(program.state_signature_parameters(contract)));
            }
        }
        _ => {}
    }
    if let Some(operator) = program.operator_definition_by_symbol(target) {
        return Ok(Some(program.operator_parameters(operator)));
    }
    if program.trait_signature_position(target).is_some() {
        let mut signatures = program
            .traits()
            .iter()
            .flat_map(|declaration| program.trait_machine_signatures(declaration))
            .filter(|signature| signature.symbol == target);
        if let Some(signature) = signatures.next()
            && signatures.next().is_none()
        {
            return Ok(Some(program.state_signature_parameters(signature)));
        }
    }
    if let Some(signature) = program
        .evidence_requirement_declaration(target)
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
        })?
    {
        return Ok(Some(program.state_signature_parameters(signature)));
    }
    Ok(None)
}

pub(crate) fn selected_construction_field_type(
    program: &TypedTrees,
    expression: ExpressionHandle,
    literal: &TableStructLiteral,
    symbol: SymbolHandle,
) -> Result<TypeReferenceHandle, Diagnostic> {
    if let Some(package) = &literal.package {
        return package
            .fields
            .iter()
            .find(|f| f.symbol == symbol)
            .map(|f| f.ty)
            .ok_or_else(|| crate::unavailable_judgment("package constructor field type"));
    }
    let table = &program.expression_table;
    let application = [
        table.construction_required_type_reference(expression),
        table.constructed_value_type_reference(expression),
        literal.application_type,
    ]
    .into_iter()
    .find(|reference| reference.is_valid());
    if let Some(application) = application {
        if let Some(field) =
            program.data_constructor_field(application, literal.type_symbol, symbol)
        {
            let parent = program.symbols.get(field.symbol).parent;
            if program.symbols.get(parent).kind == SymbolKind::Variant {
                let case = literal.case_symbol.and_then(|case| {
                    program.data_constructor_case(application, literal.type_symbol, case)
                });
                if case.is_none_or(|case| case.symbol != parent) {
                    return Err(crate::unavailable_judgment(
                        "selected constructor case field type",
                    ));
                }
            }
            return Ok(field.type_reference);
        }
        return Err(crate::unavailable_judgment(
            "selected constructor field type",
        ));
    }
    let definition = program
        .unique_data_definition_by_symbol(literal.type_symbol)
        .ok_or_else(|| crate::unavailable_judgment("constructor declaration types"))?;
    if !program.data_type_parameters(definition).is_empty() || definition.generic_instance.is_some()
    {
        return Err(crate::unavailable_judgment(
            "applied constructor field type",
        ));
    }
    let field = exact_declared_field(program, symbol)
        .ok_or_else(|| crate::unavailable_judgment("constructor field type"))?;
    let parent = program.symbols.get(symbol).parent;
    let owner = if program.symbols.get(parent).kind == SymbolKind::Variant {
        if literal.case_symbol != Some(parent) {
            return Err(crate::unavailable_judgment("constructor case identity"));
        }
        program.symbols.get(parent).parent
    } else {
        parent
    };
    if owner != literal.type_symbol {
        return Err(crate::unavailable_judgment("constructor field owner"));
    }
    Ok(field.type_reference)
}

pub(crate) fn collection_element_type(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let reference = program
        .type_reference_table
        .peeled_type_reference(reference);
    match program.type_reference_table.type_reference(reference) {
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => Ok(*element_type),
        _ => Err(crate::unavailable_judgment(
            "collection element type projection",
        )),
    }
}

// Selecting a field's type needs its applied declaration. The field owner
// may still be generic in the caller's binders, whose substitutions remain
// in its declared types. Concrete storage layout is checked separately.
pub(super) fn projected_field_owner(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Option<&crate::source_state::data::DataDefinition> {
    program.closed_data_field_definition(reference).or_else(|| {
        let symbol = program.type_reference_table.type_head_symbol(reference)?;
        program.data_constructor_definition(reference, symbol)
    })
}

pub(crate) fn collection_field_type(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    symbol: SymbolHandle,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let reference = program
        .type_reference_table
        .peeled_type_reference(reference);
    let definition = projected_field_owner(program, reference)
        .ok_or_else(|| crate::unavailable_judgment("applied collection field type"))?;
    let field = program
        .data_constructor_field(reference, definition.symbol, symbol)
        .ok_or_else(|| crate::unavailable_judgment("collection field owner/type"))?;
    Ok(field.type_reference)
}

// A selected builtin length has a plain count type; it is not a data field.
// Read only the retained member role and existing canonical type. This supplies
// no bounds, access or storage authority, and never resolves diagnostic spelling.
pub(crate) fn selected_member_value_type(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    selection: MemberSelection,
) -> Option<TypeReferenceHandle> {
    if !program
        .type_reference_table
        .contains_type_reference(reference)
    {
        return None;
    }
    match selection {
        MemberSelection::Field(symbol) => collection_field_type(program, reference, symbol).ok(),
        MemberSelection::CollectionMeasure(CollectionMeasure::Length) => {
            let receiver = program
                .type_reference_table
                .peeled_type_reference(reference);
            if !matches!(
                program.type_reference_table.type_reference(receiver),
                TypeReferenceNode::Slice { .. } | TypeReferenceNode::FixedArray { .. }
            ) {
                return None;
            }
            let symbol = program.symbols.builtin_atom_symbol(BuiltinTypeAtom::U64)?;
            program
                .type_reference_table
                .find_arithmetic_result_type_reference(symbol, ArithmeticDomain::Exact)
        }
        MemberSelection::Unresolved
        | MemberSelection::CollectionMeasure(CollectionMeasure::Capacity) => None,
    }
}
