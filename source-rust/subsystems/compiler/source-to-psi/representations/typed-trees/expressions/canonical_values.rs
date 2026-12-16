use crate::source_state::TypedTrees;
use crate::source_state::data::{DataDefinition, DataField, DataVariant};
use crate::source_state::expression::{
    ExpressionNode, TableCastExpression, TableStructLiteral, TableStructLiteralField,
};
use crate::source_state::types::{
    DomainConstraint, DomainConstraintSubject, PrimitiveType, TypeConstraintNode,
    TypeReferenceHandle, TypeReferenceNode,
};
use application_identity::const_value::DecodedCanonicalConstValue;
use language_core::cast_form::{CastEntry, CastEntryKind, CastForm};
use numeric_literals::{FloatFormat, FloatLiteral, IntegerLanding, IntegerLiteral};

/// Returns the base type and declared domains (innermost first) on `carrier`.
///
/// Constant snapshots store values and types without domain proofs, so
/// materialization re-adds each domain via `as +D` for ordinary predicate and
/// issuer checks (domains.md). Restricted-issuance domains are refused earlier
/// (constants.md). Arithmetic policies stay on the base type; other constraints
/// yield `None`.
pub(crate) fn declared_domain_qualifications(
    program: &TypedTrees,
    carrier: TypeReferenceHandle,
) -> Option<(TypeReferenceHandle, Vec<&DomainConstraint>)> {
    let mut base = carrier;
    let mut outermost_first = Vec::new();
    while base.is_valid() {
        let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = program.type_reference_node(base)
        else {
            break;
        };
        let constraints = program.type_reference_table.constraints(*constraints);
        if constraints
            .iter()
            .all(|constraint| matches!(constraint, TypeConstraintNode::ArithmeticDomain(_)))
        {
            break;
        }
        for constraint in constraints.iter().rev() {
            let TypeConstraintNode::Domain(domain) = constraint else {
                return None;
            };
            if domain.subject != DomainConstraintSubject::Declared || !domain.symbol.is_valid() {
                return None;
            }
            outermost_first.push(domain);
        }
        base = *base_type;
    }
    outermost_first.reverse();
    Some((base, outermost_first))
}

pub(crate) fn materialize_with_plan(
    program: &mut TypedTrees,
    declared_type: TypeReferenceHandle,
    value: &DecodedCanonicalConstValue,
) -> Option<(
    ExpressionNode,
    Option<crate::source_state::expression::ResolvedDomainCast>,
)> {
    let (base, domains) = declared_domain_qualifications(program, declared_type)?;
    if domains.is_empty() {
        return Some((
            materialize_carrier(program, base, declared_type, value)?,
            None,
        ));
    }
    let domains = domains.into_iter().cloned().collect::<Vec<_>>();
    let mut node = materialize_carrier(program, base, declared_type, value)?;
    let mut input_type = base;
    let mut operand_handle = crate::source_state::expression::ExpressionHandle::invalid();
    let mut added_domains = Vec::with_capacity(domains.len());
    let mut resolved_plan = None;
    for (position, domain) in domains.iter().enumerate() {
        // Wrap one domain per cast: `target_type` is the input type and `result_type`
        // accumulates all domains added so far.
        let result_type = if position + 1 == domains.len() {
            declared_type
        } else {
            let constraints = program.type_reference_table.insert_constraints(
                domains[..=position]
                    .iter()
                    .cloned()
                    .map(TypeConstraintNode::Domain),
            );
            program
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: base,
                    constraints,
                })
        };
        let child = program.expression_table.insert(node);
        if position == 0 {
            operand_handle = child;
        }
        added_domains.push(crate::source_state::expression::ResolvedDomainEntry {
            symbol: domain.symbol,
            semantic_id: domain.semantic_id,
            arguments: arena::HandleSpan::empty(),
            entry: crate::source_state::expression::ExpressionHandle::invalid(),
        });
        if position + 1 == domains.len() {
            resolved_plan = Some(crate::source_state::expression::ResolvedDomainCast {
                operand: operand_handle,
                input_type: base,
                result_type,
                slice_element: false,
                added_domains: std::mem::take(&mut added_domains),
                removed_domains: Vec::new(),
                entry_handles: Vec::new(),
                adds_trapping_policy: false,
            });
        }
        node = ExpressionNode::Cast(TableCastExpression {
            value: child,
            target_type: input_type,
            operand_type: Default::default(),
            recast_storage_type: Default::default(),
            result_type,
            target_label: arena::HandleSpan::empty(),
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
            semantic_domain: arena::HandleSpan::empty(),
            semantic_domain_arguments: arena::HandleSpan::empty(),
            semantic_domain_symbol: domain.symbol,
            semantic_domain_id: domain.semantic_id,
            form: added(position == 0),
        });
        input_type = result_type;
    }
    Some((node, resolved_plan))
}

pub(crate) fn materialize_expression(
    program: &mut TypedTrees,
    declared_type: TypeReferenceHandle,
    value: &DecodedCanonicalConstValue,
) -> Option<crate::source_state::expression::ExpressionHandle> {
    let (node, plan) = materialize_with_plan(program, declared_type, value)?;
    let handle = program.expression_table.insert(node);
    if let Some(plan) = plan {
        program
            .expression_table
            .set_resolved_domain_cast(handle, plan);
    }
    Some(handle)
}

fn added(first: bool) -> CastForm {
    CastForm::Entry(CastEntry {
        kind: CastEntryKind::Add,
        first,
        after_carrier: false,
        slice_element: false,
    })
}

impl TypedTrees {
    /// Resolves a canonical static-callable identity to its unique source machine.
    pub fn resolve_static_callable_machine(
        &self,
        declaration: &str,
    ) -> Option<symbols::SymbolHandle> {
        let sources = self.symbols.toolchain_source_identities().ok()?;
        let mut selected = self
            .machines()
            .iter()
            .filter(|machine| declaration.contains(self.symbols.name(machine.symbol)))
            .filter_map(|machine| {
                let argument = crate::source_state::expression::StaticMachineArgument {
                    symbol: machine.symbol,
                    ..Default::default()
                };
                matches!(
                    self.canonical_callable_selection_value(
                        &argument,
                        crate::source_state::static_applications::StaticMachineApplicationHandle::invalid(),
                        None,
                        sources,
                    )
                    .ok()?,
                    DecodedCanonicalConstValue::StaticCallable {
                        declaration: found,
                        application: None,
                        requirement: None,
                    } if found == declaration
                )
                .then_some(machine.symbol)
            });
        let (Some(machine), None) = (selected.next(), selected.next()) else {
            return None;
        };
        Some(machine)
    }
}

/// Materializes a named machine selection under `declared_type` so lowering
/// checks its callable refinement.
fn materialize_static_callable(
    program: &TypedTrees,
    declared_type: TypeReferenceHandle,
    declaration: &str,
    requirement_identity: Option<&str>,
) -> Option<ExpressionNode> {
    let machine_symbol = program.resolve_static_callable_machine(declaration)?;
    let (conformance, requirement) = match requirement_identity {
        Some(expected_identity) => {
            let unwrapped = program.unwrapped_type_reference(declared_type)?;
            let TypeReferenceNode::Callable { contract } = program.type_reference_node(unwrapped)
            else {
                return None;
            };
            let expected = program
                .runtime_callable_contract(*contract)
                .signature
                .symbol;
            if let Some((owner, signature)) = program.trait_machine_signature(expected) {
                if program.trait_requirement_callable_identity_text(owner, signature)
                    != expected_identity
                {
                    return None;
                }
                let conformance = program
                    .owned_conformance_realization(machine_symbol)
                    .filter(|(_, row)| row.requirement == expected)
                    .map_or(symbols::SymbolHandle::invalid(), |(origin, _)| {
                        origin.symbol
                    });
                (conformance, expected)
            } else if let Some((origin, row)) =
                program.owned_conformance_realization(machine_symbol)
                && (program
                    .trait_machine_signature(row.requirement)
                    .is_some_and(|(owner, signature)| {
                        program.trait_requirement_callable_identity_text(owner, signature)
                            == expected_identity
                    })
                    || program
                        .runtime_callable_index_identity(
                            *contract,
                            crate::source_state::type_identity::IndexIdentityArgument::Subject(
                                row.requirement,
                            ),
                            &[],
                        )
                        .is_ok_and(|identity| identity == expected_identity))
            {
                (origin.symbol, row.requirement)
            } else {
                return None;
            }
        }
        None => (
            symbols::SymbolHandle::invalid(),
            symbols::SymbolHandle::invalid(),
        ),
    };
    Some(ExpressionNode::MachineValue(Box::new(
        crate::source_state::callable_values::MachineValue {
            type_reference: declared_type,
            selected: crate::source_state::expression::StaticMachineArgument {
                symbol: machine_symbol,
                ..Default::default()
            },
            application:
                crate::source_state::static_applications::StaticMachineApplicationHandle::invalid(),
            conformance,
            requirement,
            requirement_binding: None,
        },
    )))
}

fn materialize_carrier(
    program: &mut TypedTrees,
    carrier: TypeReferenceHandle,
    snapshot_type: TypeReferenceHandle,
    value: &DecodedCanonicalConstValue,
) -> Option<ExpressionNode> {
    match value {
        DecodedCanonicalConstValue::StaticCallable {
            declaration,
            application: None,
            requirement,
        } => materialize_static_callable(program, carrier, declaration, requirement.as_deref()),
        DecodedCanonicalConstValue::StaticCallable { .. } => None,
        DecodedCanonicalConstValue::Float { format, bits } => {
            (float_format(program, carrier)? == *format).then_some(())?;
            Some(ExpressionNode::Float(FloatLiteral::from_bits(
                *format, *bits,
            )?))
        }
        DecodedCanonicalConstValue::Integer {
            integer_type,
            value,
        } => {
            let primitive = program.primitive_type_reference(carrier)?;
            if Some(*integer_type) != primitive.landed_landing() {
                return None;
            }
            let literal = IntegerLiteral::from_integer(value.clone());
            integer_value(program, carrier, literal)
        }
        DecodedCanonicalConstValue::Boolean(value) => (program.primitive_type_reference(carrier)
            == Some(PrimitiveType::Bool))
        .then_some(ExpressionNode::Boolean(*value)),
        DecodedCanonicalConstValue::Array { type_name, values } => {
            // Snapshots record the qualified array display name while elements build on the base.
            if *type_name != program.display_type_reference(snapshot_type) {
                return None;
            }
            let carrier = program.unwrapped_type_reference(carrier)?;
            let TypeReferenceNode::FixedArray { element_type, .. } =
                *program.type_reference_node(carrier)
            else {
                return None;
            };
            let length = program.closed_fixed_array_length(carrier)?;
            if length != values.len() {
                return None;
            }
            let mut elements = Vec::with_capacity(length);
            for value in values {
                let element = materialize_expression(program, element_type, value)?;
                elements.push(element);
            }
            Some(ExpressionNode::ArrayLiteral(
                program.expression_table.insert_expression_handles(elements),
            ))
        }
        DecodedCanonicalConstValue::Record { type_name, fields } => {
            record(program, carrier, type_name, None, fields)
        }
        DecodedCanonicalConstValue::Variant {
            type_name,
            case_name,
            fields,
        } => record(program, carrier, type_name, Some(case_name), fields),
    }
}

fn aggregate_declaration<'a>(
    program: &'a TypedTrees,
    carrier: TypeReferenceHandle,
    type_name: &str,
) -> Option<&'a DataDefinition> {
    let carrier = program.unwrapped_type_reference(carrier)?;
    // LayoutStorage holds its semantic record's fields; apply the literal at the storage type.
    if let Some(storage) = program.layout_storage_arguments(carrier) {
        let declaration = program.closed_data_definition(storage.semantic_type)?;
        return (declaration.symbol.is_valid() && declaration.name.as_str() == type_name)
            .then_some(declaration);
    }
    if let Some(declaration) = program.closed_data_definition(carrier) {
        return (declaration.symbol.is_valid() && declaration.name.as_str() == type_name)
            .then_some(declaration);
    }
    let symbol = program.type_reference_node(carrier).as_named_symbol()?;
    let declaration = program.data_definition_by_symbol(symbol)?;
    (symbol.is_valid() && declaration.name.as_str() == type_name).then_some(declaration)
}

/// Returns the applied storage or generic type so record literals construct
/// the applied type rather than the bare template.
fn literal_application(
    program: &TypedTrees,
    carrier: TypeReferenceHandle,
) -> Option<TypeReferenceHandle> {
    let underlying = program.unwrapped_type_reference(carrier)?;
    if program.layout_storage_arguments(underlying).is_some()
        || matches!(
            program.type_reference_node(underlying),
            TypeReferenceNode::Generic { .. }
        )
    {
        return Some(underlying);
    }
    None
}

fn named_case<'a>(
    program: &'a TypedTrees,
    declaration: &'a DataDefinition,
    name: &str,
) -> Option<&'a DataVariant> {
    let mut matching = program
        .data_members(declaration)
        .iter()
        .filter_map(|member| member.as_variant())
        .filter(|case| case.name.as_str() == name);
    let (Some(case), None) = (matching.next(), matching.next()) else {
        return None;
    };
    case.symbol.is_valid().then_some(case)
}

fn record(
    program: &mut TypedTrees,
    declared_type: TypeReferenceHandle,
    type_name: &str,
    case_name: Option<&str>,
    fields: &[(String, DecodedCanonicalConstValue)],
) -> Option<ExpressionNode> {
    let definition = aggregate_declaration(program, declared_type, type_name)?;
    let mut literal = TableStructLiteral {
        type_name: definition.name.clone(),
        type_symbol: definition.symbol,
        ..TableStructLiteral::default()
    };
    if let Some(application) = literal_application(program, declared_type) {
        literal.application_type = application;
    }
    let declared_fields = if let Some(case_name) = case_name {
        let variant = named_case(program, definition, case_name)?;
        literal.case_name = Some(variant.name.clone());
        literal.case_symbol = Some(variant.symbol);
        program.data_payload_fields(variant).to_vec()
    } else {
        program
            .data_members(definition)
            .iter()
            .map(|member| {
                let field = member.as_field()?;
                Some(field.clone())
            })
            .collect::<Option<Vec<_>>>()?
    };
    if declared_fields.len() != fields.len() {
        return None;
    }
    let mut materialized = Vec::with_capacity(fields.len());
    for (declared, (name, value)) in declared_fields.iter().zip(fields) {
        if declared.name.as_str() != name || !declared.symbol.is_valid() {
            return None;
        }
        let value = materialize_expression(program, declared.type_reference, value)?;
        materialized.push(TableStructLiteralField {
            name: declared.name.clone(),
            field_symbol: declared.symbol,
            value,
        });
    }
    literal.fields = program.expression_table.insert_struct_fields(materialized);
    Some(ExpressionNode::StructLiteral(literal))
}

fn float_format(program: &TypedTrees, carrier: TypeReferenceHandle) -> Option<FloatFormat> {
    match program.primitive_type_reference(carrier)? {
        PrimitiveType::F32 => Some(FloatFormat::F32),
        PrimitiveType::F64 => Some(FloatFormat::F64),
        _ => None,
    }
}

fn integer_value(
    program: &TypedTrees,
    declared_type: TypeReferenceHandle,
    literal: IntegerLiteral,
) -> Option<ExpressionNode> {
    let primitive = program.primitive_type_reference(declared_type)?;
    let landed_type = primitive.landed_landing()?;
    Some(ExpressionNode::Integer(
        literal.with_landing(IntegerLanding {
            landed_type,
            domain: program
                .type_reference_table
                .arithmetic_domain(declared_type),
        }),
    ))
}

fn matches_materialized(
    program: &TypedTrees,
    declared_type: TypeReferenceHandle,
    mut expression: crate::source_state::expression::ExpressionHandle,
    value: &DecodedCanonicalConstValue,
) -> bool {
    let Some((carrier, domains)) = declared_domain_qualifications(program, declared_type) else {
        return false;
    };
    for (position, domain) in domains.iter().enumerate().rev() {
        if !program.expression_table.expression_is_valid(expression) {
            return false;
        }
        let ExpressionNode::Cast(cast) = program.expression_table.expression(expression) else {
            return false;
        };
        if cast.form != added(position == 0)
            || cast.semantic_domain_symbol != domain.symbol
            || cast.semantic_domain_id != domain.semantic_id
            || (position + 1 == domains.len() && cast.result_type != declared_type)
        {
            return false;
        }
        expression = cast.value;
    }
    if !program.expression_table.expression_is_valid(expression) {
        return false;
    }
    match (program.expression_table.expression(expression), value) {
        (
            ExpressionNode::MachineValue(actual),
            expected @ DecodedCanonicalConstValue::StaticCallable { .. },
        ) => {
            let Ok(sources) = program.symbols.toolchain_source_identities() else {
                return false;
            };
            program.normalized_type_identity(actual.type_reference)
                == program.normalized_type_identity(carrier)
                && program
                    .canonical_static_callable_value(actual, sources)
                    .as_ref()
                    == Ok(expected)
        }
        (ExpressionNode::Boolean(actual), DecodedCanonicalConstValue::Boolean(expected)) => {
            actual == expected
        }
        (ExpressionNode::Float(actual), DecodedCanonicalConstValue::Float { format, bits }) => {
            float_format(program, carrier) == Some(*format)
                && actual.landing() == Some(*format)
                && *bits
                    == match format {
                        FloatFormat::F32 => u64::from(actual.f32_bits()),
                        FloatFormat::F64 => actual.value_f64().to_bits(),
                    }
        }
        (
            ExpressionNode::Integer(actual),
            DecodedCanonicalConstValue::Integer {
                integer_type,
                value,
            },
        ) => {
            actual.landing()
                == Some(IntegerLanding {
                    landed_type: *integer_type,
                    domain: program.type_reference_table.arithmetic_domain(carrier),
                })
                && actual.value_bignum().as_ref() == Some(value)
        }
        (
            ExpressionNode::ArrayLiteral(actual),
            DecodedCanonicalConstValue::Array { type_name, values },
        ) => {
            let Some(underlying) = program.unwrapped_type_reference(carrier) else {
                return false;
            };
            let TypeReferenceNode::FixedArray { element_type, .. } =
                program.type_reference_node(underlying)
            else {
                return false;
            };
            let expressions = program.expression_table.expression_handles(*actual);
            *type_name == program.display_type_reference(declared_type)
                && program.closed_fixed_array_length(underlying) == Some(values.len())
                && expressions.len() == values.len()
                && expressions.iter().zip(values).all(|(expression, value)| {
                    matches_materialized(program, *element_type, *expression, value)
                })
        }
        (ExpressionNode::StructLiteral(actual), value) => {
            if let expected @ DecodedCanonicalConstValue::StaticCallable { .. } = value
                && program
                    .finite_family_tables
                    .record_fields(actual.type_symbol)
                    .is_some()
            {
                let Ok(sources) = program.symbols.toolchain_source_identities() else {
                    return false;
                };
                let literal_fields = program.expression_table.struct_fields(actual.fields);
                if literal_fields.is_empty() {
                    return false;
                }
                let mut template_symbol: Option<symbols::SymbolHandle> = None;
                for field in literal_fields {
                    let ExpressionNode::MachineValue(row) =
                        program.expression_table.expression(field.value)
                    else {
                        return false;
                    };
                    let Some(machine) = program
                        .machine_by_symbol(row.selected.symbol)
                        .or_else(|| program.machine_holding_state(row.selected.symbol))
                    else {
                        return false;
                    };
                    let Some(template) = program
                        .machine_instantiation(machine.symbol)
                        .ok()
                        .flatten()
                        .map(|inst| inst.template())
                    else {
                        return false;
                    };
                    match template_symbol {
                        None => template_symbol = Some(template),
                        Some(existing) if existing == template => {}
                        Some(_) => return false,
                    }
                }
                let Some(template) = template_symbol else {
                    return false;
                };
                let first_row = match program.expression_table.expression(literal_fields[0].value) {
                    ExpressionNode::MachineValue(row) => row,
                    _ => return false,
                };
                let synthetic = crate::source_state::callable_values::MachineValue {
                    selected: crate::source_state::expression::StaticMachineArgument {
                        symbol: template,
                        ..Default::default()
                    },
                    application: crate::source_state::static_applications::StaticMachineApplicationHandle::invalid(),
                    ..(**first_row).clone()
                };
                return program
                    .canonical_static_callable_value(&synthetic, sources)
                    .as_ref()
                    == Ok(expected);
            }
            let (type_name, case_name, fields) = match value {
                DecodedCanonicalConstValue::Record { type_name, fields } => {
                    (type_name, None, fields)
                }
                DecodedCanonicalConstValue::Variant {
                    type_name,
                    case_name,
                    fields,
                } => (type_name, Some(case_name.as_str()), fields),
                _ => return false,
            };
            let Some(declaration) = aggregate_declaration(program, carrier, type_name) else {
                return false;
            };
            if actual.type_symbol != declaration.symbol
                || literal_application(program, carrier)
                    .is_some_and(|application| actual.application_type != application)
            {
                return false;
            }
            let expressions = program.expression_table.struct_fields(actual.fields);
            if let Some(case_name) = case_name {
                let Some(case) = named_case(program, declaration, case_name) else {
                    return false;
                };
                actual.case_symbol == Some(case.symbol)
                    && actual.case_name.as_ref() == Some(&case.name)
                    && matches_fields(
                        program,
                        program.data_payload_fields(case).iter().map(Some),
                        expressions,
                        fields,
                    )
            } else {
                actual.case_symbol.is_none()
                    && actual.case_name.is_none()
                    && matches_fields(
                        program,
                        program
                            .data_members(declaration)
                            .iter()
                            .map(|member| member.as_field()),
                        expressions,
                        fields,
                    )
            }
        }
        _ => false,
    }
}

fn matches_fields<'a>(
    program: &TypedTrees,
    declared: impl ExactSizeIterator<Item = Option<&'a DataField>>,
    expressions: &[TableStructLiteralField],
    fields: &[(String, DecodedCanonicalConstValue)],
) -> bool {
    declared.len() == fields.len()
        && expressions.len() == fields.len()
        && declared
            .zip(expressions)
            .zip(fields)
            .all(|((field, expression), (name, value))| {
                field.is_some_and(|field| {
                    field.symbol == expression.field_symbol
                        && field.name == expression.name
                        && field.name.as_str() == name
                        && matches_materialized(
                            program,
                            field.type_reference,
                            expression.value,
                            value,
                        )
                })
            })
}

impl TypedTrees {
    pub fn canonical_const_materialization_matches(
        &self,
        carrier: TypeReferenceHandle,
        expression: crate::source_state::expression::ExpressionHandle,
        value: &DecodedCanonicalConstValue,
    ) -> bool {
        matches_materialized(self, carrier, expression, value)
    }

    /// Returns the declared domains on a constant type, innermost first
    /// (`declared_domain_qualifications`).
    pub fn constant_domain_qualifications(
        &self,
        carrier: TypeReferenceHandle,
    ) -> Option<Vec<&DomainConstraint>> {
        declared_domain_qualifications(self, carrier).map(|(_, domains)| domains)
    }

    #[cfg(test)]
    pub fn materialize_canonical_const_value(
        &mut self,
        carrier: TypeReferenceHandle,
        value: &DecodedCanonicalConstValue,
    ) -> Option<ExpressionNode> {
        materialize_with_plan(self, carrier, value).map(|(node, _)| node)
    }

    pub fn materialize_canonical_const_value_with_plan(
        &mut self,
        carrier: TypeReferenceHandle,
        value: &DecodedCanonicalConstValue,
    ) -> Option<(
        ExpressionNode,
        Option<crate::source_state::expression::ResolvedDomainCast>,
    )> {
        materialize_with_plan(self, carrier, value)
    }

    pub fn materialize_canonical_const_expression(
        &mut self,
        carrier: TypeReferenceHandle,
        value: &DecodedCanonicalConstValue,
    ) -> Option<crate::source_state::expression::ExpressionHandle> {
        materialize_expression(self, carrier, value)
    }
}
