//! Decode and inspect typed constant declarations and arguments.
use crate::*;
pub fn canonical_const_declaration_value(
    program: &TypedTrees,
    symbol: symbols::SymbolHandle,
) -> Option<application_identity::const_value::CanonicalConstValue> {
    use application_identity::const_value::CanonicalConstValue;
    use application_identity::const_value::DecodedCanonicalConstValue;
    let declaration = program.const_declaration_by_symbol(symbol)?;
    let encoding = declaration.evaluated_value.as_ref()?.encoding()?;
    let decoded = CanonicalConstValue::new("", encoding, "").decode_encoding()?;
    let carrier = match decoded {
        DecodedCanonicalConstValue::Integer { integer_type, .. } => integer_type.name(),
        DecodedCanonicalConstValue::Boolean(_) => "bool".to_owned(),
        DecodedCanonicalConstValue::Array { .. }
        | DecodedCanonicalConstValue::Record { .. }
        | DecodedCanonicalConstValue::Variant { .. }
        | DecodedCanonicalConstValue::Float { .. }
        | DecodedCanonicalConstValue::StaticCallable { .. } => {
            program.normalized_type_identity_text(declaration.declared_type)
        }
    };
    Some(CanonicalConstValue::new(
        carrier,
        encoding,
        program.symbols.name(symbol),
    ))
}

/// Read a represented static value without evaluating source or proving its
/// carrier obligations. Anonymous integer landing remains the caller's work.
pub fn canonical_const_argument_value(
    program: &TypedTrees,
    reference: types::TypeReferenceHandle,
) -> Option<application_identity::const_value::CanonicalConstValue> {
    use application_identity::const_value::CanonicalConstValue;
    use application_identity::const_value::boolean_literal_spelling;
    if !program
        .type_reference_table
        .contains_type_reference(reference)
    {
        return None;
    }
    let named = |symbol| {
        if !program.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        if let Some((owner, case)) = program.variant_owner(symbol) {
            let carrier = program
                .type_reference_table
                .find_named_type_reference(owner.symbol)?;
            program.canonical_case_argument(carrier, owner, case).ok()
        } else {
            canonical_const_declaration_value(program, symbol)
        }
    };
    let value =
        match program.type_reference_table.type_reference(reference) {
            types::TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => named(*symbol)?,
            types::TypeReferenceNode::Named { name, .. } => {
                CanonicalConstValue::from_atom(name.as_str()).or_else(|| {
                    boolean_literal_spelling(name.as_str()).map(CanonicalConstValue::boolean)
                })?
            }
            types::TypeReferenceNode::ConstExpression(expression)
                if program.expression_table.expression_is_valid(*expression) =>
            {
                match program.expression_table.expression(*expression) {
                expression::ExpressionNode::Boolean(value) => CanonicalConstValue::boolean(*value),
                expression::ExpressionNode::Integer(literal) => CanonicalConstValue::from_decoded(
                    &application_identity::const_value::DecodedCanonicalConstValue::Integer {
                        integer_type: literal.landing()?.landed_type,
                        value: literal.value_bignum()?,
                    },
                    literal.to_string(),
                )?,
                expression::ExpressionNode::Name(path) => named(path.symbol)?,
                expression::ExpressionNode::StructLiteral(_)
                | expression::ExpressionNode::ArrayLiteral(_)
                | expression::ExpressionNode::Cast(_)
                    if program
                        .expression_table
                        .materialization_source(*expression)
                        .is_valid() =>
                {
                    let decoded = decode_materialized_const_expression(program, *expression)?;
                    let display = decoded_const_display(&decoded);
                    let carrier = program
                        .expression_table
                        .constructed_value_type_reference(*expression);
                    if carrier.is_valid()
                        && program.type_reference_table.contains_type_reference(carrier)
                    {
                        CanonicalConstValue::from_decoded_in_type(
                            program.normalized_type_identity_text(carrier),
                            &decoded,
                            display,
                        )?
                    } else {
                        CanonicalConstValue::from_decoded(&decoded, display)?
                    }
                }
                _ => return None,
            }
            }
            _ => return None,
        };
    value.decode_encoding()?;
    Some(value)
}

/// Decode a settled const expression that was materialized after ordinary
/// checked evaluation. Unsettled syntax never reaches this function.
fn decode_materialized_const_expression(
    program: &TypedTrees,
    expression: expression::ExpressionHandle,
) -> Option<application_identity::const_value::DecodedCanonicalConstValue> {
    use application_identity::const_value::DecodedCanonicalConstValue;
    use language_core::cast_form::{CastEntryKind, CastForm};

    if !program.expression_table.expression_is_valid(expression) {
        return None;
    }
    match program.expression_table.expression(expression) {
        expression::ExpressionNode::Cast(cast)
            if matches!(
                cast.form,
                CastForm::Entry(entry) if entry.kind == CastEntryKind::Add
            ) =>
        {
            decode_materialized_const_expression(program, cast.value)
        }
        expression::ExpressionNode::Boolean(value) => {
            Some(DecodedCanonicalConstValue::Boolean(*value))
        }
        expression::ExpressionNode::Integer(literal) => Some(DecodedCanonicalConstValue::Integer {
            integer_type: literal.landing()?.landed_type,
            value: literal.value_bignum()?,
        }),
        expression::ExpressionNode::StructLiteral(literal) => {
            let mut fields = Vec::new();
            for field in program.expression_table.struct_fields(literal.fields) {
                fields.push((
                    field.name.as_str().to_owned(),
                    decode_materialized_const_expression(program, field.value)?,
                ));
            }
            if let Some(case_name) = &literal.case_name {
                Some(DecodedCanonicalConstValue::Variant {
                    type_name: literal.type_name.as_str().to_owned(),
                    case_name: case_name.as_str().to_owned(),
                    fields,
                })
            } else {
                Some(DecodedCanonicalConstValue::Record {
                    type_name: literal.type_name.as_str().to_owned(),
                    fields,
                })
            }
        }
        expression::ExpressionNode::ArrayLiteral(elements) => {
            let handles = program.expression_table.expression_handles(*elements);
            let mut values = Vec::with_capacity(handles.len());
            for element in handles {
                values.push(decode_materialized_const_expression(program, *element)?);
            }
            let carrier = program
                .expression_table
                .constructed_value_type_reference(expression);
            let type_name = if carrier.is_valid()
                && program
                    .type_reference_table
                    .contains_type_reference(carrier)
            {
                program.display_type_reference(carrier)
            } else {
                let element_type = match values.first()? {
                    DecodedCanonicalConstValue::Integer { integer_type, .. } => integer_type.name(),
                    DecodedCanonicalConstValue::Boolean(_) => "bool".to_owned(),
                    DecodedCanonicalConstValue::Array { type_name, .. }
                    | DecodedCanonicalConstValue::Record { type_name, .. }
                    | DecodedCanonicalConstValue::Variant { type_name, .. } => type_name.clone(),
                    _ => return None,
                };
                format!("[{element_type}; {}]", values.len())
            };
            Some(DecodedCanonicalConstValue::Array { type_name, values })
        }
        _ => None,
    }
}

fn decoded_const_display(
    value: &application_identity::const_value::DecodedCanonicalConstValue,
) -> String {
    use application_identity::const_value::DecodedCanonicalConstValue;
    match value {
        DecodedCanonicalConstValue::Integer { value, .. } => value.to_string(),
        DecodedCanonicalConstValue::Boolean(value) => value.to_string(),
        DecodedCanonicalConstValue::Float { format, bits } => match format {
            numeric_literals::FloatFormat::F32 => format!("{:?}f32", f32::from_bits(*bits as u32)),
            numeric_literals::FloatFormat::F64 => format!("{:?}f64", f64::from_bits(*bits)),
        },
        DecodedCanonicalConstValue::Array { values, .. } => format!(
            "[{}]",
            values
                .iter()
                .map(decoded_const_display)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        DecodedCanonicalConstValue::Record { type_name, fields } => format!(
            "{type_name} {{ {} }}",
            fields
                .iter()
                .map(|(name, value)| format!("{name}: {}", decoded_const_display(value)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        DecodedCanonicalConstValue::Variant {
            type_name,
            case_name,
            fields,
        } if fields.is_empty() => format!("{type_name}::{case_name}"),
        DecodedCanonicalConstValue::Variant {
            type_name,
            case_name,
            fields,
        } => format!(
            "{type_name}::{case_name} {{ {} }}",
            fields
                .iter()
                .map(|(name, value)| format!("{name}: {}", decoded_const_display(value)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        DecodedCanonicalConstValue::StaticCallable { declaration, .. } => declaration.clone(),
    }
}

impl TypedTrees {
    /// Record indices and machine arguments use the same typed case value.
    /// Only a nullary, unconstrained case needs no constructor evidence.
    pub(crate) fn canonical_case_argument(
        &self,
        carrier: types::TypeReferenceHandle,
        owner: &data::DataDefinition,
        case: &data::DataVariant,
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        use application_identity::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};
        if self.type_reference_node(carrier).as_named_symbol() != Some(owner.symbol)
            || !canonical_const_carrier_is_supported(self, carrier)
            || !owner.type_parameters.is_empty()
        {
            return Err("a static case has another or uninstantiated carrier");
        }
        if !case.payload.is_empty()
            || !case.requires_facts.is_empty()
            || !owner.requires_facts.is_empty()
        {
            return Err(
                "a static case with fields or requirements needs a checked constructor value",
            );
        }
        let name = owner.name.as_str();
        let case_name = case.name.as_str();
        CanonicalConstValue::from_decoded_in_type(
            self.normalized_type_identity_text(carrier),
            &DecodedCanonicalConstValue::Variant {
                type_name: name.to_owned(),
                case_name: case_name.to_owned(),
                fields: Vec::new(),
            },
            format!("{name}::{case_name}"),
        )
        .ok_or("a static case has no canonical value")
    }
}

/// Whether this closed carrier has the copyable, address-free structural
/// shape represented by canonical index values. This proves no value predicate.
pub fn canonical_const_carrier_is_supported(
    program: &TypedTrees,
    reference: types::TypeReferenceHandle,
) -> bool {
    use data::DataMember;
    use types::TypeReferenceNode;
    let mut pending = vec![(reference, false)];
    let mut active = Vec::new();
    while let Some((reference, exiting)) = pending.pop() {
        if exiting {
            active.pop();
            continue;
        }
        if !program
            .type_reference_table
            .contains_type_reference(reference)
            || active.contains(&reference)
        {
            return false;
        }
        let node = program.type_reference_table.type_reference(reference);
        if let TypeReferenceNode::Constrained { base_type, .. } = node {
            if program.constant_domain_qualifications(reference).is_none() {
                return false;
            }
            pending.push((*base_type, false));
            continue;
        }
        if let TypeReferenceNode::Named { symbol, .. } = node
            && program.symbols.symbols().nodes().is_valid(*symbol)
            && matches!(
                program.symbols.builtin_type_atom(*symbol),
                Some(symbols::BuiltinTypeAtom::Integer(_) | symbols::BuiltinTypeAtom::Bool)
            )
        {
            continue;
        }
        active.push(reference);
        pending.push((reference, true));
        if let TypeReferenceNode::FixedArray { element_type, .. } = node
            && program.closed_fixed_array_length(reference).is_some()
        {
            pending.push((*element_type, false));
            continue;
        }
        if !matches!(
            node,
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. }
        ) {
            return false;
        }
        let Some(data) = program.closed_data_definition(reference) else {
            return false;
        };
        if !data.lifetime_parameters.is_empty()
            || data.supply_mode != language_core::DataSupplyMode::CheckedShape
            || data.cleanup_selection.is_some()
            || data.quotient.is_some()
            || program.stored_value_multiplicity(reference)
                != language_core::Multiplicity::Unrestricted
        {
            return false;
        }
        for member in program.data_members(data) {
            match member {
                DataMember::Field(field) => pending.push((field.type_reference, false)),
                DataMember::Variant(variant) => pending.extend(
                    program
                        .data_payload_fields(variant)
                        .iter()
                        .map(|field| (field.type_reference, false)),
                ),
            }
        }
    }
    true
}

pub fn integer_const_declaration_extent(
    program: &TypedTrees,
    symbol: symbols::SymbolHandle,
) -> Option<usize> {
    let application_identity::const_value::DecodedCanonicalConstValue::Integer { value, .. } =
        canonical_const_declaration_value(program, symbol)?.decode_encoding()?
    else {
        return None;
    };
    usize::try_from(value).ok()
}

pub fn static_const_argument_spelling(
    program: &TypedTrees,
    argument: &expression::StaticMachineArgument,
) -> Option<String> {
    match static_const_argument_value(program, argument)? {
        StaticConstArgumentValue::Integer(value) => Some(value.to_string()),
        StaticConstArgumentValue::Literal(literal) => Some(literal.to_string()),
        StaticConstArgumentValue::Canonical(value) => canonical_static_const_spelling(value),
    }
}

pub(crate) enum StaticConstArgumentValue<'argument> {
    Integer(i128),
    Literal(&'argument numeric_literals::IntegerLiteral),
    Canonical(application_identity::const_value::CanonicalConstValue),
}

pub(crate) fn static_const_argument_value<'argument>(
    program: &TypedTrees,
    argument: &'argument expression::StaticMachineArgument,
) -> Option<StaticConstArgumentValue<'argument>> {
    use application_identity::const_value::CanonicalConstValue;
    use application_identity::const_value::boolean_literal_spelling;

    if argument.application.is_some() || argument.evidence_projection.is_some() {
        return None;
    }
    if argument.type_reference.is_valid() {
        if !program.contains_type_reference(argument.type_reference)
            || argument.symbol.is_valid()
            || !argument.path.is_empty()
            || argument.const_literal.is_some()
            || argument.authored_machine_application.is_valid()
        {
            return None;
        }
        if matches!(
            program.type_reference_node(argument.type_reference),
            types::TypeReferenceNode::ConstExpression(_)
        ) {
            return canonical_const_argument_value(program, argument.type_reference)
                .map(StaticConstArgumentValue::Canonical);
        }
        return None;
    }
    if let Some(literal) = &argument.const_literal {
        return Some(
            literal
                .value_i64()
                .map(i128::from)
                .or_else(|| literal.value_u64().map(i128::from))
                .or_else(|| literal.decimal_value_i128())
                .map_or(
                    StaticConstArgumentValue::Literal(literal),
                    StaticConstArgumentValue::Integer,
                ),
        );
    }
    if argument.symbol.is_valid() {
        let value = canonical_const_declaration_value(program, argument.symbol)?;
        return Some(StaticConstArgumentValue::Canonical(value));
    }
    let [name] = argument.path.as_ref() else {
        return None;
    };
    if let Some(value) = boolean_literal_spelling(name.as_str()) {
        return Some(StaticConstArgumentValue::Canonical(
            CanonicalConstValue::boolean(value),
        ));
    }
    CanonicalConstValue::from_atom(name.as_str()).map(StaticConstArgumentValue::Canonical)
}

pub(crate) fn canonical_static_const_spelling(
    value: application_identity::const_value::CanonicalConstValue,
) -> Option<String> {
    use application_identity::const_value::CanonicalConstValue;
    use application_identity::const_value::DecodedCanonicalConstValue;
    Some(match value.decode_encoding()? {
        DecodedCanonicalConstValue::Integer { value, .. } => value.to_string(),
        DecodedCanonicalConstValue::Boolean(value) => CanonicalConstValue::boolean(value).atom(),
        _ => value.atom(),
    })
}
