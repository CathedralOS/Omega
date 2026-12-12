//! Supply each call operand as a typed source expression. Borrowed host
//! storage and issued values enter through parameters of the generated caller.

use crate::compile_time_invocations::BuildTimeValue;
use crate::source_state::TypedTrees;
use crate::source_state::data::{DataField, DataMember};
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, TableStructLiteral, TableStructLiteralField,
};
use crate::source_state::signature::StateParameter;
use crate::source_state::state::State;
use crate::source_state::statement::StatementNode;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::{SymbolHandle, SymbolKind};
use typed_trees::data_applications;

pub(super) struct MaterializedArguments {
    pub(super) schema_type: Option<TypeReferenceHandle>,
    pub(super) expressions: Vec<ExpressionHandle>,
    pub(super) input_values: Vec<BuildTimeValue>,
}

pub(super) fn materialize(
    probe: &mut TypedTrees,
    state: &mut State,
    parameters: &[StateParameter],
    arguments: &[BuildTimeValue],
    input_types: &[TypeReferenceHandle],
    layout_schema: bool,
    shared_schema: bool,
) -> Result<MaterializedArguments, String> {
    let mut expressions = Vec::with_capacity(arguments.len());
    let mut input_values = Vec::new();
    let mut schema_type = None;
    for (position, ((parameter, argument), destination)) in parameters
        .iter()
        .zip(arguments)
        .zip(input_types.iter().copied())
        .enumerate()
    {
        let mut carrier = destination;
        while let TypeReferenceNode::Constrained { base_type, .. } =
            probe.type_reference_table.type_reference(carrier)
        {
            carrier = *base_type;
        }
        let reference = match probe.type_reference_table.type_reference(carrier) {
            TypeReferenceNode::Reference {
                referee, access, ..
            } => Some((*referee, *access)),
            _ => None,
        };
        let sequence_input = matches!(reference, Some((referee, _))
                    if matches!(probe.type_reference_table.type_reference(referee), TypeReferenceNode::Slice { .. }));
        let owned_schema = shared_schema && layout_schema && position == 0 && reference.is_none();
        let value = if owned_schema {
            validate_input_declarations(probe, destination, argument)?;
            let value = canonical_input_value(probe, destination, argument)?;
            schema_type = Some(destination);
            Ok(bind_input(
                probe,
                state,
                &mut input_values,
                destination,
                value,
            ))
        } else if sequence_input {
            // A host view supplies its real backing as an entry input. A local
            // array literal would instead borrow storage owned by this caller.
            materialize_input(probe, state, &mut input_values, destination, argument)
        } else {
            materialize_argument(
                probe,
                state,
                &mut input_values,
                reference.map_or(destination, |(referee, _)| referee),
                argument,
                layout_schema,
            )
        }
        .map_err(|reason| format!("constant argument `{}`: {reason}", parameter.name))?;
        let actual = if sequence_input {
            value
        } else if let Some((referee, access)) = reference {
            let name = format!("@argument-{position}");
            let symbol = probe
                .symbols
                .append_generated_children_from(
                    state.symbol,
                    [(state.symbol, SymbolKind::Local, name.as_str())],
                )
                .start();
            let name = crate::source_state::name::Identifier::generated(&name);
            probe.statement_table.push_statement(
                &mut state.statement_nodes,
                StatementNode::LocalData(crate::source_state::statement::TableLocalData {
                    symbol,
                    name: name.clone(),
                    type_reference: referee,
                    initial_value: value,
                    is_mutable: access.is_exclusive(),
                    ..Default::default()
                }),
            );
            let path = name_path(probe, symbol, name);
            let target = probe.expression_table.insert(ExpressionNode::Name(path));
            probe.expression_table.insert(ExpressionNode::Borrow(
                crate::source_state::expression::TableBorrowExpression { target, access },
            ))
        } else {
            value
        };
        // Retain the checked argument's actual type on its existing expression
        // row, so receipt consumers need not reconstruct the public signature.
        probe
            .expression_table
            .set_constructed_value_type_reference(actual, destination);
        expressions.push(actual);
    }
    Ok(MaterializedArguments {
        schema_type,
        expressions,
        input_values,
    })
}

// Authored inputs may name the declared member; returned values retain its
// stable schema identity. Both select only within the actual formal roster.
#[inline]
fn selects_member(spelling: &str, identity: Option<u64>, name: &str) -> bool {
    if let Some(ordinal) = spelling
        .strip_prefix('#')
        .and_then(|digits| digits.parse::<u64>().ok())
    {
        identity == Some(ordinal)
    } else {
        spelling == name
    }
}

fn ensure_closed_data_application(
    program: &mut TypedTrees,
    destination: TypeReferenceHandle,
) -> Result<(), String> {
    // A formal or member type can be a data application no preparation has
    // viewed yet, such as a parameter's `Shelf<u64>` or a member type copied
    // for its enclosing lifetimes. Form its view the way typing forms one for
    // its own references; an application that stays open is still refused.
    if matches!(
        program.type_reference_table.type_reference(destination),
        TypeReferenceNode::Generic { .. }
    ) && program.data_application_definition(destination).is_none()
    {
        data_applications::prepare(program, destination)?;
    }
    Ok(())
}

fn field_argument<'value>(
    field: &DataField,
    supplied: &'value [(String, BuildTimeValue)],
) -> Result<&'value BuildTimeValue, String> {
    if field.relevance.is_erased() {
        return Err("invocation values cannot manufacture erased evidence".into());
    }
    let field_name = field.name.as_str();
    let mut matching = supplied
        .iter()
        .filter(|(name, _)| selects_member(name, field.identity, field_name));
    let (_, value) = matching
        .next()
        .ok_or("invocation value is missing a declared field")?;
    if matching.next().is_some() {
        return Err("invocation value repeats a declared field".into());
    }
    Ok(value)
}

/// Match every declared field against `supplied`, using an O(F) positional fast
/// path when supplied fields are already in declaration order and falling back
/// to full lookup/duplicate validation otherwise.
fn for_each_matched_field<'a, 'value, I>(
    declared: impl Fn() -> I,
    supplied: &'value [(String, BuildTimeValue)],
    mut on_field: impl FnMut(&'a DataField, &'value BuildTimeValue) -> Result<(), String>,
) -> Result<(), String>
where
    I: Iterator<Item = &'a DataField>,
{
    let mut positional_ok = true;
    let mut count = 0usize;
    for (field, (name, _)) in declared().zip(supplied.iter()) {
        count += 1;
        if field.relevance.is_erased() || !selects_member(name, field.identity, field.name.as_str())
        {
            positional_ok = false;
            break;
        }
    }
    if positional_ok && count == supplied.len() {
        for (field, (_, value)) in declared().zip(supplied.iter()) {
            on_field(field, value)?;
        }
        return Ok(());
    }
    for field in declared() {
        on_field(field, field_argument(field, supplied)?)?;
    }
    Ok(())
}

struct MaterializeField<'value> {
    name: crate::source_state::name::Identifier,
    symbol: SymbolHandle,
    type_reference: TypeReferenceHandle,
    value: &'value BuildTimeValue,
}

struct PreparedDataArgument<'value> {
    type_name: crate::source_state::name::Identifier,
    type_symbol: SymbolHandle,
    case_name: Option<crate::source_state::name::Identifier>,
    case_symbol: Option<SymbolHandle>,
    fields: Vec<MaterializeField<'value>>,
}

// Host contents lose source names after lowering. Select their exact nominal
// declaration before that boundary, using the same roster as source literals.
fn prepare_data_argument<'value>(
    program: &mut TypedTrees,
    destination: TypeReferenceHandle,
    value: &'value BuildTimeValue,
) -> Result<PreparedDataArgument<'value>, String> {
    ensure_closed_data_application(program, destination)?;
    let (type_name, type_symbol, has_lifetimes, case_name, case_symbol, mut fields) = {
        let definition = program
            .closed_data_definition(destination)
            .ok_or("invocation value has no exact closed data application")?;
        let type_name = definition.name.clone();
        let type_symbol = definition.symbol;
        let has_lifetimes = !definition.lifetime_parameters.is_empty();
        let (case_name, case_symbol, fields) = match value {
            BuildTimeValue::Struct {
                type_name: supplied_name,
                fields: supplied,
            } => {
                if supplied_name != definition.name.as_str()
                    && *supplied_name != program.normalized_type_identity_text(destination)
                {
                    return Err("invocation record names another declaration".into());
                }
                let members = program.data_members(definition);
                let declared_len = members
                    .iter()
                    .filter(|member| matches!(member, DataMember::Field(_)))
                    .count();
                if declared_len != supplied.len() {
                    return Err("invocation value differs from its complete field roster".into());
                }
                let mut matched = Vec::with_capacity(declared_len);
                for_each_matched_field(
                    || members.iter().filter_map(DataMember::as_field),
                    supplied.as_slice(),
                    |field, value| {
                        matched.push(MaterializeField {
                            name: field.name.clone(),
                            symbol: field.symbol,
                            type_reference: field.type_reference,
                            value,
                        });
                        Ok(())
                    },
                )?;
                (None, None, matched)
            }
            BuildTimeValue::Case { variant, payload } => {
                let mut cases = program
                    .data_members(definition)
                    .iter()
                    .filter_map(DataMember::as_variant)
                    .filter(|case| selects_member(variant, case.identity, case.name.as_str()));
                let selected = cases.next().ok_or_else(|| {
                    format!(
                        "invocation case `{variant}` is not declared by formal `{}`",
                        program.normalized_type_identity_text(destination),
                    )
                })?;
                if cases.next().is_some() {
                    return Err("invocation case is ambiguous".into());
                }
                let declared = program.data_payload_fields(selected);
                if declared.len() != payload.len() {
                    return Err("invocation value differs from its complete field roster".into());
                }
                let mut matched = Vec::with_capacity(declared.len());
                for_each_matched_field(
                    || declared.iter(),
                    payload.as_slice(),
                    |field, value| {
                        matched.push(MaterializeField {
                            name: field.name.clone(),
                            symbol: field.symbol,
                            type_reference: field.type_reference,
                            value,
                        });
                        Ok(())
                    },
                )?;
                (Some(selected.name.clone()), Some(selected.symbol), matched)
            }
            _ => return Err("invocation data requires a complete record or case value".into()),
        };
        (
            type_name,
            type_symbol,
            has_lifetimes,
            case_name,
            case_symbol,
            fields,
        )
    };
    if has_lifetimes {
        // Validation and source construction inspect the same actual member
        // application. Template lifetime names cannot replace its supplying tuple.
        for field in &mut fields {
            field.type_reference =
                program.instantiate_data_member_type(field.type_reference, destination)?;
        }
    }
    Ok(PreparedDataArgument {
        type_name,
        type_symbol,
        case_name,
        case_symbol,
        fields,
    })
}

#[derive(Clone, Copy)]
enum ArgumentTypeShape {
    Constrained(TypeReferenceHandle),
    Reference(TypeReferenceHandle),
    Slice(TypeReferenceHandle),
    FixedArray(TypeReferenceHandle),
    Named(SymbolHandle),
    Generic,
    Other,
}

fn argument_type_shape(typed: &TypedTrees, reference: TypeReferenceHandle) -> ArgumentTypeShape {
    match typed.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Constrained { base_type, .. } => {
            ArgumentTypeShape::Constrained(*base_type)
        }
        TypeReferenceNode::Reference { referee, .. } => ArgumentTypeShape::Reference(*referee),
        TypeReferenceNode::Slice { element_type } => ArgumentTypeShape::Slice(*element_type),
        TypeReferenceNode::FixedArray { element_type, .. } => {
            ArgumentTypeShape::FixedArray(*element_type)
        }
        TypeReferenceNode::Named { symbol, .. } => ArgumentTypeShape::Named(*symbol),
        TypeReferenceNode::Generic { .. } => ArgumentTypeShape::Generic,
        _ => ArgumentTypeShape::Other,
    }
}

fn format_decimal_u64(mut value: u64, buf: &mut [u8; 20]) -> &str {
    if value == 0 {
        buf[19] = b'0';
        return std::str::from_utf8(&buf[19..]).expect("ASCII digits");
    }
    let mut pos = 20;
    while value > 0 {
        pos -= 1;
        buf[pos] = b'0' + (value % 10) as u8;
        value /= 10;
    }
    std::str::from_utf8(&buf[pos..]).expect("ASCII digits")
}

fn validate_input_declarations(
    program: &mut TypedTrees,
    destination: TypeReferenceHandle,
    value: &BuildTimeValue,
) -> Result<(), String> {
    if !program
        .type_reference_table
        .contains_type_reference(destination)
    {
        return Err("invocation value has no retained formal type".into());
    }
    match argument_type_shape(program, destination) {
        ArgumentTypeShape::Constrained(base_type) => {
            validate_input_declarations(program, base_type, value)
        }
        ArgumentTypeShape::Reference(referee) => {
            if program.is_borrowed_byte_slice(destination) {
                if !matches!(value, BuildTimeValue::Text(_)) {
                    return Err("a byte view requires actual immutable bytes".into());
                }
                Ok(())
            } else {
                validate_input_declarations(program, referee, value)
            }
        }
        ArgumentTypeShape::Slice(element_type) | ArgumentTypeShape::FixedArray(element_type) => {
            let BuildTimeValue::Array(elements) = value else {
                return Err("a typed sequence requires its complete actual elements".into());
            };
            for run in elements.chunk_by(|left, right| left == right) {
                validate_input_declarations(program, element_type, &run[0])?;
            }
            Ok(())
        }
        ArgumentTypeShape::Named(symbol) if program.symbols.builtin_type_atom(symbol).is_some() => {
            Ok(())
        }
        ArgumentTypeShape::Named(_) | ArgumentTypeShape::Generic => {
            ensure_closed_data_application(program, destination)?;
            let (has_lifetimes, mut field_checks): (
                bool,
                Vec<(TypeReferenceHandle, &BuildTimeValue)>,
            ) = {
                let definition = program
                    .closed_data_definition(destination)
                    .ok_or("invocation value has no exact closed data application")?;
                let has_lifetimes = !definition.lifetime_parameters.is_empty();
                match value {
                    BuildTimeValue::Struct { type_name, fields } => {
                        if type_name != definition.name.as_str()
                            && *type_name != program.normalized_type_identity_text(destination)
                        {
                            return Err("invocation record names another declaration".into());
                        }
                        let members = program.data_members(definition);
                        let declared_len = members
                            .iter()
                            .filter(|member| matches!(member, DataMember::Field(_)))
                            .count();
                        if declared_len != fields.len() {
                            return Err(
                                "invocation value differs from its complete field roster".into()
                            );
                        }
                        let mut checks = Vec::with_capacity(declared_len);
                        for_each_matched_field(
                            || members.iter().filter_map(DataMember::as_field),
                            fields.as_slice(),
                            |field, field_value| {
                                checks.push((field.type_reference, field_value));
                                Ok(())
                            },
                        )?;
                        (has_lifetimes, checks)
                    }
                    BuildTimeValue::Case { variant, payload } => {
                        let mut cases = program
                            .data_members(definition)
                            .iter()
                            .filter_map(DataMember::as_variant)
                            .filter(|case| {
                                selects_member(variant, case.identity, case.name.as_str())
                            });
                        let selected = cases.next().ok_or_else(|| {
                            format!(
                                "invocation case `{variant}` is not declared by formal `{}`",
                                program.normalized_type_identity_text(destination),
                            )
                        })?;
                        if cases.next().is_some() {
                            return Err("invocation case is ambiguous".into());
                        }
                        let declared = program.data_payload_fields(selected);
                        if declared.len() != payload.len() {
                            return Err(
                                "invocation value differs from its complete field roster".into()
                            );
                        }
                        let mut checks = Vec::with_capacity(declared.len());
                        for_each_matched_field(
                            || declared.iter(),
                            payload.as_slice(),
                            |field, field_value| {
                                checks.push((field.type_reference, field_value));
                                Ok(())
                            },
                        )?;
                        (has_lifetimes, checks)
                    }
                    _ => {
                        return Err(
                            "invocation data requires a complete record or case value".into()
                        );
                    }
                }
            };
            if has_lifetimes {
                for (field_type, _) in &mut field_checks {
                    *field_type = program.instantiate_data_member_type(*field_type, destination)?;
                }
            }
            for (field_type, field_value) in field_checks {
                validate_input_declarations(program, field_type, field_value)?;
            }
            Ok(())
        }
        ArgumentTypeShape::Other => {
            Err("invocation input has no supported closed declaration".into())
        }
    }
}

pub(super) fn canonical_input_value(
    program: &TypedTrees,
    destination: TypeReferenceHandle,
    value: &BuildTimeValue,
) -> Result<BuildTimeValue, String> {
    match argument_type_shape(program, destination) {
        ArgumentTypeShape::Constrained(base_type) => {
            canonical_input_value(program, base_type, value)
        }
        ArgumentTypeShape::FixedArray(element_type) => {
            let BuildTimeValue::Array(data) = value else {
                return Err("expected fixed array".into());
            };
            if Some(data.len()) != program.closed_fixed_array_length(destination) {
                return Err("array extent mismatch".into());
            }
            let mut elements = Vec::with_capacity(data.len());
            for run in data.chunk_by(|left, right| left == right) {
                let item = canonical_input_value(program, element_type, &run[0])?;
                for _ in 1..run.len() {
                    elements.push(item.clone());
                }
                elements.push(item);
            }
            Ok(BuildTimeValue::Array(elements))
        }
        ArgumentTypeShape::Named(symbol) if program.symbols.builtin_type_atom(symbol).is_some() => {
            Ok(value.clone())
        }
        _ => {
            let definition = program
                .closed_data_definition(destination)
                .ok_or("invocation value has no exact closed data application")?;
            match value {
                BuildTimeValue::Struct { type_name, fields } => {
                    if type_name != definition.name.as_str()
                        && *type_name != program.normalized_type_identity_text(destination)
                    {
                        return Err("invocation record names another declaration".into());
                    }
                    let members = program.data_members(definition);
                    let declared_len = members
                        .iter()
                        .filter(|member| matches!(member, DataMember::Field(_)))
                        .count();
                    if declared_len != fields.len() {
                        return Err(
                            "invocation value differs from its complete field roster".into()
                        );
                    }
                    let mut canonical = Vec::with_capacity(declared_len);
                    for_each_matched_field(
                        || members.iter().filter_map(DataMember::as_field),
                        fields,
                        |field, field_value| {
                            canonical.push((
                                field.path_identity(),
                                canonical_input_value(program, field.type_reference, field_value)?,
                            ));
                            Ok(())
                        },
                    )?;
                    Ok(BuildTimeValue::Struct {
                        type_name: definition.name.as_str().to_owned(),
                        fields: canonical,
                    })
                }
                BuildTimeValue::Case { variant, payload } => {
                    let mut cases = program
                        .data_members(definition)
                        .iter()
                        .filter_map(DataMember::as_variant)
                        .filter(|case| selects_member(variant, case.identity, case.name.as_str()));
                    let selected = cases.next().ok_or_else(|| {
                        format!(
                            "invocation case `{variant}` is not declared by formal `{}`",
                            program.normalized_type_identity_text(destination),
                        )
                    })?;
                    if cases.next().is_some() {
                        return Err("invocation case is ambiguous".into());
                    }
                    let declared = program.data_payload_fields(selected);
                    if declared.len() != payload.len() {
                        return Err(
                            "invocation value differs from its complete field roster".into()
                        );
                    }
                    let mut canonical = Vec::with_capacity(declared.len());
                    for_each_matched_field(
                        || declared.iter(),
                        payload,
                        |field, field_value| {
                            canonical.push((
                                field.path_identity(),
                                canonical_input_value(program, field.type_reference, field_value)?,
                            ));
                            Ok(())
                        },
                    )?;
                    Ok(BuildTimeValue::Case {
                        variant: selected.path_identity(),
                        payload: canonical,
                    })
                }
                _ => Err("invocation value differs from its declared data type".into()),
            }
        }
    }
}

fn materialize_input(
    program: &mut TypedTrees,
    state: &mut State,
    input_values: &mut Vec<BuildTimeValue>,
    destination: TypeReferenceHandle,
    value: &BuildTimeValue,
) -> Result<ExpressionHandle, String> {
    validate_input_declarations(program, destination, value)?;
    Ok(bind_input(
        program,
        state,
        input_values,
        destination,
        value.clone(),
    ))
}

fn bind_input(
    program: &mut TypedTrees,
    state: &mut State,
    input_values: &mut Vec<BuildTimeValue>,
    destination: TypeReferenceHandle,
    value: BuildTimeValue,
) -> ExpressionHandle {
    let name = format!("@input-{}", input_values.len());
    let symbol = program
        .symbols
        .append_generated_children_from(
            state.symbol,
            [(state.symbol, SymbolKind::Parameter, name.as_str())],
        )
        .start();
    let name = crate::source_state::name::Identifier::generated(&name);
    program.push_state_parameter(
        state,
        crate::source_state::signature::StateParameter {
            symbol,
            name: name.clone(),
            type_reference: destination,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        },
    );
    input_values.push(value);
    let path = name_path(program, symbol, name);
    program.expression_table.insert(ExpressionNode::Name(path))
}

/// Closed literal contents need no borrowed backing or issued host input.
fn is_owned_literal(value: &BuildTimeValue) -> bool {
    match value {
        BuildTimeValue::Int(_) | BuildTimeValue::Bool(_) => true,
        BuildTimeValue::Struct { fields, .. }
        | BuildTimeValue::Case {
            payload: fields, ..
        } => fields.iter().all(|(_, field)| is_owned_literal(field)),
        BuildTimeValue::Array(elements) => elements.iter().all(is_owned_literal),
        _ => false,
    }
}

/// Share the checked constructor of equal aggregate elements. Each call
/// produces a fresh owned value, including when its declaration is affine.
fn fixed_array_elements(
    program: &mut TypedTrees,
    state: &mut State,
    input_values: &mut Vec<BuildTimeValue>,
    element_type: TypeReferenceHandle,
    values: &[BuildTimeValue],
) -> Result<Vec<ExpressionHandle>, String> {
    let mut elements = Vec::with_capacity(values.len());
    for run in values.chunk_by(|left, right| left == right) {
        let value = &run[0];
        if run.len() > 1
            && matches!(
                value,
                BuildTimeValue::Struct { .. } | BuildTimeValue::Array(_)
            )
            && is_owned_literal(value)
        {
            let constructor = super::super::typed_invocation::TypedInvocationDeclaration::new(
                program,
                state.symbol,
                "@array-element",
            );
            let mut body = constructor.define(program, element_type, Vec::new());
            let entry =
                super::typed_call::declaration_call(body.state.symbol, body.state.name.clone());
            let initial_value = materialize_argument(
                program,
                &mut body.state,
                input_values,
                element_type,
                value,
                true,
            )?;
            body.return_expression(program, initial_value)?;
            for _ in 1..run.len() {
                elements.push(
                    program
                        .expression_table
                        .insert(ExpressionNode::Call(Box::new(entry.clone()))),
                );
            }
            elements.push(
                program
                    .expression_table
                    .insert(ExpressionNode::Call(Box::new(entry))),
            );
        } else {
            for value in run {
                elements.push(materialize_argument(
                    program,
                    state,
                    input_values,
                    element_type,
                    value,
                    true,
                )?);
            }
        }
    }
    Ok(elements)
}

fn materialize_argument(
    program: &mut TypedTrees,
    state: &mut State,
    input_values: &mut Vec<BuildTimeValue>,
    destination: TypeReferenceHandle,
    value: &BuildTimeValue,
    layout_schema: bool,
) -> Result<ExpressionHandle, String> {
    use crate::source_state::types::PrimitiveType;
    use numeric_literals::{IntegerLiteral, IntegerRadix};
    if !program
        .type_reference_table
        .contains_type_reference(destination)
    {
        return Err("invocation value has no retained formal type".into());
    }
    if matches!(value, BuildTimeValue::LayoutTarget(_)) {
        let reference = match program.type_reference_table.type_reference(destination) {
            TypeReferenceNode::Reference {
                referee, access, ..
            } => Some((*referee, *access)),
            _ => None,
        };
        let value_type = reference.map_or(destination, |(referee, _)| referee);
        let symbol = program
            .closed_data_definition(value_type)
            .map_or_else(SymbolHandle::invalid, |data| data.symbol);
        if !program.core_layout_declaration(
            symbol,
            language_core::sealed_intrinsics::SealedIntrinsic::LayoutTargetData,
        ) || program
            .type_reference_table
            .unconstrained_type_reference(value_type)
            != value_type
        {
            return Err(
                "issued layout context requires its exact unqualified core declaration".into(),
            );
        }
        // Opaque contents are supplied at execution, never constructed in
        // source. The same recursive argument walk handles a whole parameter
        // and a context stored in a field, case or array element.
        let name = format!("@context-{}", input_values.len());
        let name_text = crate::source_state::name::Identifier::generated(&name);
        let symbol = program
            .symbols
            .append_generated_children_from(
                state.symbol,
                [(state.symbol, SymbolKind::Parameter, name.as_str())],
            )
            .start();
        program.push_state_parameter(
            state,
            crate::source_state::signature::StateParameter {
                symbol,
                name: name_text.clone(),
                type_reference: value_type,
                is_const: false,
                is_mutable: reference.is_some_and(|(_, access)| access.is_exclusive()),
                relevance: language_core::BindingRelevance::Relevant,
            },
        );
        let path = name_path(program, symbol, name_text);
        let actual = program.expression_table.insert(ExpressionNode::Name(path));
        input_values.push(value.clone());
        return Ok(if let Some((_, access)) = reference {
            program.expression_table.insert(ExpressionNode::Borrow(
                crate::source_state::expression::TableBorrowExpression {
                    target: actual,
                    access,
                },
            ))
        } else {
            actual
        });
    }
    let node = match argument_type_shape(program, destination) {
        ArgumentTypeShape::Constrained(base_type) => {
            return materialize_argument(
                program,
                state,
                input_values,
                base_type,
                value,
                layout_schema,
            );
        }
        ArgumentTypeShape::Reference(referee)
            if matches!(
                program.type_reference_table.type_reference(referee),
                TypeReferenceNode::Slice { .. }
            ) =>
        {
            // A nested view has the same real host backing as a whole input.
            // A literal here would instead lend this generated caller's local
            // storage and lose the declared enclosing lifetime application.
            return materialize_input(program, state, input_values, destination, value);
        }
        ArgumentTypeShape::Slice(element_type) => {
            let BuildTimeValue::Array(elements) = value else {
                return Err("a typed sequence requires its complete actual elements".into());
            };
            let elements = elements
                .iter()
                .map(|value| {
                    materialize_argument(
                        program,
                        state,
                        input_values,
                        element_type,
                        value,
                        layout_schema,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            ExpressionNode::ArrayLiteral(
                program.expression_table.insert_expression_handles(elements),
            )
        }
        ArgumentTypeShape::FixedArray(element_type) => {
            let BuildTimeValue::Array(elements) = value else {
                return Err("expected an array value".into());
            };
            let length = program
                .closed_fixed_array_length(destination)
                .ok_or("array type has no evaluated extent")?;
            if elements.len() != length {
                return Err("array argument differs from its declared extent".into());
            }
            let elements = if layout_schema {
                fixed_array_elements(program, state, input_values, element_type, elements)?
            } else {
                elements
                    .iter()
                    .map(|value| {
                        materialize_argument(
                            program,
                            state,
                            input_values,
                            element_type,
                            value,
                            false,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?
            };
            ExpressionNode::ArrayLiteral(
                program.expression_table.insert_expression_handles(elements),
            )
        }
        ArgumentTypeShape::Named(symbol) => {
            if let Some(atom) = program.symbols.builtin_type_atom(symbol) {
                let primitive = match atom {
                    symbols::BuiltinTypeAtom::Bool => Some(PrimitiveType::Bool),
                    atom => PrimitiveType::from_builtin_atom(atom),
                }
                .ok_or("invocation primitive has no supported value representation")?;
                match (primitive, value) {
                    (PrimitiveType::Bool, BuildTimeValue::Bool(value)) => {
                        ExpressionNode::Boolean(*value)
                    }
                    (primitive, BuildTimeValue::Int(value))
                        if primitive.accepts_integer_literal() =>
                    {
                        let mut digit_buf = [0u8; 20];
                        let magnitude = if primitive.is_signed_integer() {
                            value.unsigned_abs()
                        } else {
                            *value as u64
                        };
                        let digits = format_decimal_u64(magnitude, &mut digit_buf);
                        ExpressionNode::Integer(
                            IntegerLiteral::from_parts(
                                primitive.is_signed_integer() && *value < 0,
                                IntegerRadix::Decimal,
                                digits,
                            )
                            .map_err(str::to_owned)?,
                        )
                    }
                    _ => {
                        return Err(
                            "invocation value differs from the exact primitive formal".into()
                        );
                    }
                }
            } else {
                materialize_data_argument(
                    program,
                    state,
                    input_values,
                    destination,
                    value,
                    layout_schema,
                )?
            }
        }
        ArgumentTypeShape::Generic => materialize_data_argument(
            program,
            state,
            input_values,
            destination,
            value,
            layout_schema,
        )?,
        ArgumentTypeShape::Reference(_) | ArgumentTypeShape::Other => {
            return Err("invocation argument has no supported closed source construction".into());
        }
    };
    Ok(program.expression_table.insert(node))
}

fn materialize_data_argument(
    program: &mut TypedTrees,
    state: &mut State,
    input_values: &mut Vec<BuildTimeValue>,
    destination: TypeReferenceHandle,
    value: &BuildTimeValue,
    layout_schema: bool,
) -> Result<ExpressionNode, String> {
    let data = prepare_data_argument(program, destination, value)?;
    let mut fields = Vec::with_capacity(data.fields.len());
    for field in data.fields {
        fields.push(TableStructLiteralField {
            name: field.name,
            field_symbol: field.symbol,
            value: materialize_argument(
                program,
                state,
                input_values,
                field.type_reference,
                field.value,
                layout_schema,
            )?,
        });
    }
    Ok(ExpressionNode::StructLiteral(TableStructLiteral {
        package: None,
        zero_omitted_fields: false,
        application_type: destination,
        type_name: data.type_name,
        type_symbol: data.type_symbol,
        case_name: data.case_name,
        case_symbol: data.case_symbol,
        fields: program.expression_table.insert_struct_fields(fields),
    }))
}

pub(super) fn name_path(
    probe: &mut TypedTrees,
    symbol: SymbolHandle,
    name: crate::source_state::name::Identifier,
) -> crate::source_state::expression::TableNamePath {
    let mut members = arena::HandleSpan::empty();
    probe
        .expression_table
        .push_name_path_member(&mut members, name);
    let mut member_symbols = arena::HandleSpan::empty();
    probe
        .expression_table
        .push_name_path_member_symbol(&mut member_symbols, symbol);
    crate::source_state::expression::TableNamePath::new(members, member_symbols, symbol, symbol)
}
