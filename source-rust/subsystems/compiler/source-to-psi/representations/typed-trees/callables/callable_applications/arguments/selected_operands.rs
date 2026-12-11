use super::super::CallableApplication;
use crate::source_state::{TypedTrees, expression, types};

impl TypedTrees {
    /// Resolve the retained declaration operand before a description uses
    /// it. Bare generic heads share the parser's type-expression form;
    /// their resolved declaration and complete arguments decide the role.
    pub fn declaration_operand_from_expression(
        &self,
        expression: expression::ExpressionHandle,
    ) -> Result<expression::StaticMachineArgument, &'static str> {
        use expression::{ExpressionNode, StaticMachineArgument};
        if !self.expression_table.expression_is_valid(expression) {
            return Err("declaration operand lost its retained expression");
        }
        match self.expression_table.expression(expression) {
            ExpressionNode::Name(path) if path.static_application.is_valid() => self
                .expression_table
                .static_member(path.static_application)
                .cloned()
                .ok_or("declaration operand lost its selected application"),
            ExpressionNode::Name(path) => Ok(StaticMachineArgument {
                symbol: path.symbol,
                ..StaticMachineArgument::default()
            }),
            ExpressionNode::TypeExpression(reference) => {
                let mut selected = self.static_operand_from_type_reference(*reference)?;
                if !self.symbols.symbols().nodes().is_valid(selected.symbol)
                    || !matches!(
                        self.symbols.get(selected.symbol).kind,
                        symbols::SymbolKind::Machine | symbols::SymbolKind::State
                    )
                {
                    return Err("an applied declaration operand requires a machine or requirement");
                }
                // Keep the original supplying scope so the existing region
                // owner can authenticate this exact selected application.
                selected.type_reference = *reference;
                Ok(selected)
            }
            _ => Err("a declaration operand requires an uninvoked path, not a value or call"),
        }
    }

    pub fn static_operand_region_supplier(
        &self,
        selected: &expression::StaticMachineArgument,
        lexical_owner: symbols::SymbolHandle,
    ) -> Result<symbols::SymbolHandle, &'static str> {
        self.static_operand_region_supplier_with_records(selected, lexical_owner, None)
    }

    pub fn static_operand_region_supplier_with_records(
        &self,
        selected: &expression::StaticMachineArgument,
        lexical_owner: symbols::SymbolHandle,
        operation_records: Option<&crate::source_state::type_identity::OperationRecordTable>,
    ) -> Result<symbols::SymbolHandle, &'static str> {
        use crate::source_state::type_identity::{
            IndexIdentityArgument, OperationRecordTable, applied_index_identity_with_records,
        };

        let reference = selected.type_reference;
        if !reference.is_valid() {
            return Ok(lexical_owner);
        }
        if !self.contains_type_reference(reference) {
            return Err("static operand lost its retained source type");
        }
        let supplier = self.type_reference_table.operand_lifetime_owner(reference);
        if !supplier.is_valid() {
            if !self
                .type_reference_table
                .operand_lifetimes(reference)
                .is_empty()
                || !matches!(
                    self.type_reference_table.operand_origin(reference),
                    types::TypeOperandOrigin::Lexical
                )
            {
                return Err("captured static operand lost its supplying region owner");
            }
            return Ok(lexical_owner);
        }

        // A copied call can use lifetimes from the declaration that supplied
        // its selected implementation. Check that the retained selection
        // still matches before resolving those lifetimes there.
        let local_records;
        let records = match operation_records {
            Some(records) => records,
            None => {
                local_records = OperationRecordTable::new();
                &local_records
            }
        };
        let mut explicit = selected.clone();
        explicit.type_reference = Default::default();
        let retained = applied_index_identity_with_records(
            self,
            IndexIdentityArgument::StaticArgument(selected),
            supplier,
            &[],
            Some(records),
        );
        let supplied = applied_index_identity_with_records(
            self,
            IndexIdentityArgument::StaticArgument(&explicit),
            supplier,
            &[],
            Some(records),
        );
        if retained.is_none() || retained != supplied {
            return Err("static operand changed its retained selected application");
        }
        Ok(supplier)
    }

    /// Both callable and type-alias applications use the same type-reference
    /// arena for type and value arguments. A type binder cannot accept a
    /// value, including when substitution would erase the argument.
    pub fn type_argument_names_value(&self, reference: types::TypeReferenceHandle) -> bool {
        use crate::source_state::data::TypeParameterKind;
        use symbols::SymbolKind;
        let symbol = match self.type_reference_table.type_reference(reference) {
            types::TypeReferenceNode::ConstExpression(_) => return true,
            types::TypeReferenceNode::Named { symbol, .. } => *symbol,
            _ => return false,
        };
        if !self.symbols.symbols().nodes().is_valid(symbol) {
            return self
                .static_const_literal_from_type_reference(reference)
                .is_some();
        }
        match self.symbols.get(symbol).kind {
            SymbolKind::TypeParameter => {
                self.data_type_parameter_by_symbol(symbol)
                    .is_some_and(|parameter| match parameter.kind {
                        TypeParameterKind::Const { .. } => true,
                        TypeParameterKind::Value { type_reference } => {
                            self.mathematical_sort_argument(type_reference).is_none()
                        }
                        _ => false,
                    })
            }
            SymbolKind::Const
            | SymbolKind::Parameter
            | SymbolKind::Local
            | SymbolKind::Machine
            | SymbolKind::MachineParameter
            | SymbolKind::ConformanceParameter => true,
            _ => false,
        }
    }

    pub fn static_operand_from_type_reference(
        &self,
        reference: types::TypeReferenceHandle,
    ) -> Result<expression::StaticMachineArgument, &'static str> {
        use expression::{ExpressionNode, StaticMachineArgument, StaticSymbolApplication};
        use types::TypeReferenceNode;

        if !reference.is_valid() || !self.type_reference_table.contains_type_reference(reference) {
            return Err("static operand has no retained type payload");
        }
        if self
            .type_reference_table
            .type_alias_applications(reference)
            .next()
            .is_some()
        {
            return Ok(StaticMachineArgument {
                type_reference: reference,
                ..StaticMachineArgument::default()
            });
        }
        if let Some(literal) = self.static_const_literal_from_type_reference(reference) {
            return Ok(StaticMachineArgument {
                const_literal: Some(literal),
                ..StaticMachineArgument::default()
            });
        }
        match self.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, name } => Ok(StaticMachineArgument {
                symbol: *symbol,
                path: Box::from([name.clone()]),
                ..StaticMachineArgument::default()
            }),
            TypeReferenceNode::Generic { base_symbol, .. }
                if !self.symbols.symbols().nodes().is_valid(*base_symbol) =>
            {
                Err("static operand lost its selected declaration")
            }
            TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                lifetime_arguments,
                arguments,
            } if self.symbols.get(*base_symbol).kind != symbols::SymbolKind::Data => {
                let arguments = self
                    .type_reference_handles(*arguments)
                    .iter()
                    .map(|argument| -> Result<StaticMachineArgument, &'static str> {
                        let mut operand = self.static_operand_from_type_reference(*argument)?;
                        // The application still owns this exact payload;
                        // conversion must not discard a child reference.
                        operand.type_reference = *argument;
                        Ok(operand)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(StaticMachineArgument {
                    symbol: *base_symbol,
                    path: Box::from([base_name.clone()]),
                    application: Some(Box::new(StaticSymbolApplication {
                        member: arena::Handle::invalid(),
                        lifetime_arguments: lifetime_arguments.clone().into_boxed_slice(),
                        arguments: arguments.into_boxed_slice(),
                    })),
                    ..StaticMachineArgument::default()
                })
            }
            TypeReferenceNode::ConstExpression(value) => {
                match self.expression_table.expression(*value) {
                    ExpressionNode::Name(path) => Ok(StaticMachineArgument {
                        symbol: path.resolved_symbol().unwrap_or_default(),
                        path: self
                            .expression_table
                            .name_path_members(path.members)
                            .to_vec()
                            .into_boxed_slice(),
                        ..StaticMachineArgument::default()
                    }),
                    ExpressionNode::MachineValue(bound) if bound.requirement_binding.is_some() => {
                        let mut unwrapped = bound.selected.clone();
                        unwrapped.requirement_binding = bound.requirement_binding.clone();
                        if !unwrapped.authored_machine_application.is_valid() {
                            unwrapped.authored_machine_application = bound.application;
                        }
                        Ok(unwrapped)
                    }
                    _ => Ok(StaticMachineArgument {
                        type_reference: reference,
                        ..StaticMachineArgument::default()
                    }),
                }
            }
            _ => Ok(StaticMachineArgument {
                type_reference: reference,
                ..StaticMachineArgument::default()
            }),
        }
    }

    /// A closed const expression still awaiting its admitted value. A literal
    /// already supplies the canonical argument of its declared carrier.
    pub fn unevaluated_const_argument(
        &self,
        reference: types::TypeReferenceHandle,
    ) -> Option<expression::ExpressionHandle> {
        let types = &self.type_reference_table;
        if !types.contains_type_reference(reference) {
            return None;
        }
        let types::TypeReferenceNode::ConstExpression(expression) =
            *types.type_reference(reference)
        else {
            return None;
        };
        if matches!(
            self.expression_table.expression(expression),
            expression::ExpressionNode::Integer(_) | expression::ExpressionNode::Boolean(_)
        ) || self
            .expression_table
            .materialization_source(expression)
            .is_valid()
            || !crate::source_state::domain::index_argument_is_closed(self, reference)
        {
            return None;
        }
        Some(expression)
    }

    pub fn static_const_literal_from_type_reference(
        &self,
        reference: types::TypeReferenceHandle,
    ) -> Option<numeric_literals::IntegerLiteral> {
        self.type_reference_table
            .type_reference(reference)
            .integer_literal(&self.expression_table)
    }

    pub fn static_operand_type_reference(
        &mut self,
        selected: &expression::StaticMachineArgument,
    ) -> Result<types::TypeReferenceHandle, &'static str> {
        CallableApplication::selected_argument_reference(self, selected)
    }

    pub fn static_operand_type_reference_in_scope(
        &mut self,
        selected: &expression::StaticMachineArgument,
        owner: symbols::SymbolHandle,
    ) -> Result<types::TypeReferenceHandle, &'static str> {
        if !owner.is_valid() {
            return Err("static operand lost its supplying declaration");
        }
        let start = self.type_reference_table.type_reference_count() + 1;
        let supplied = CallableApplication::selected_argument_reference(self, selected)?;
        let copied = self.apply_callable_type(supplied, &[], &[], owner)?;
        let references = self
            .type_reference_table
            .type_reference_rows_from(start)
            .map(|(handle, _)| handle)
            .collect::<Vec<_>>();
        for reference in references {
            if !self
                .type_reference_table
                .operand_lifetime_owner(reference)
                .is_valid()
            {
                self.type_reference_table
                    .retain_operand_lifetime_owner(reference, owner)?;
            }
        }
        Ok(copied)
    }
}

impl CallableApplication {
    pub(crate) fn selected_value_expression(
        program: &mut TypedTrees,
        reference: types::TypeReferenceHandle,
        carrier: types::TypeReferenceHandle,
        lexical_owner: symbols::SymbolHandle,
    ) -> Result<expression::ExpressionHandle, &'static str> {
        if let Some(literal) = program.static_const_literal_from_type_reference(reference) {
            let has_domains = program
                .constant_domain_qualifications(carrier)
                .is_some_and(|domains| !domains.is_empty());
            if has_domains {
                let landed_type = literal
                    .landing()
                    .map(|landing| landing.landed_type)
                    .or_else(|| {
                        program
                            .primitive_type_reference(carrier)
                            .and_then(|primitive| primitive.computational_integer())
                    })
                    .ok_or("qualified scalar integer has no carrier")?;
                let value = literal
                    .value_bignum()
                    .ok_or("qualified scalar integer has no value")?;
                let decoded =
                    application_identity::const_value::DecodedCanonicalConstValue::Integer {
                        integer_type: landed_type,
                        value,
                    };
                return program
                    .materialize_canonical_const_expression(carrier, &decoded)
                    .ok_or("qualified scalar integer could not be materialized in its carrier");
            }
            // Substituting an anonymous argument for a const binder keeps
            // arithmetic on that value in the binder's declared type.
            let literal = if literal.landing().is_none()
                && program.contains_type_reference(carrier)
                && let Some(landed_type) = program
                    .primitive_type_reference(carrier)
                    .and_then(|primitive| primitive.computational_integer())
            {
                if !literal
                    .value_bignum()
                    .is_some_and(|value| landed_type.admits(&value))
                {
                    return Err("a static integer is outside its declared carrier");
                }
                literal.with_landing(numeric_literals::IntegerLanding {
                    landed_type,
                    domain: program.type_reference_table.arithmetic_domain(carrier),
                })
            } else {
                literal
            };
            return Ok(program
                .expression_table
                .insert(expression::ExpressionNode::Integer(literal)));
        }
        enum ValueReferenceAction {
            ConstExpression(expression::ExpressionHandle),
            NamedInvalid,
            NamedValid {
                symbol: symbols::SymbolHandle,
                name: crate::source_state::name::Identifier,
            },
            GenericConformance {
                base_symbol: symbols::SymbolHandle,
                base_name: crate::source_state::name::Identifier,
            },
        }
        let action = match program.type_reference_node(reference) {
            types::TypeReferenceNode::ConstExpression(value) => {
                ValueReferenceAction::ConstExpression(*value)
            }
            types::TypeReferenceNode::Named { symbol, .. } if !symbol.is_valid() => {
                ValueReferenceAction::NamedInvalid
            }
            types::TypeReferenceNode::Named { symbol, name } => ValueReferenceAction::NamedValid {
                symbol: *symbol,
                name: name.clone(),
            },
            types::TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                ..
            } if base_symbol.is_valid()
                && program.conformance_by_symbol(*base_symbol).is_some() =>
            {
                ValueReferenceAction::GenericConformance {
                    base_symbol: *base_symbol,
                    base_name: base_name.clone(),
                }
            }
            _ => {
                return Err(
                    "nominal callable expression application needs an expression-valued argument",
                );
            }
        };
        match action {
            ValueReferenceAction::ConstExpression(value) => {
                if let expression::ExpressionNode::Boolean(flag) =
                    program.expression_table.expression(value)
                    && program
                        .constant_domain_qualifications(carrier)
                        .is_some_and(|domains| !domains.is_empty())
                {
                    let decoded =
                        application_identity::const_value::DecodedCanonicalConstValue::Boolean(
                            *flag,
                        );
                    return program
                        .materialize_canonical_const_expression(carrier, &decoded)
                        .ok_or("qualified scalar bool could not be materialized in its carrier");
                }
                Ok(program.expression_table.insert_copy(value))
            }
            ValueReferenceAction::NamedInvalid => {
                let value = crate::source_state::canonical_const_argument_value(program, reference)
                    .ok_or("callable expression argument has no represented canonical value")?;
                let decoded = value
                    .decode_encoding()
                    .ok_or("callable canonical value is malformed")?;
                if let application_identity::const_value::DecodedCanonicalConstValue::Boolean(
                    value,
                ) = decoded
                {
                    return Ok(program
                        .expression_table
                        .insert(expression::ExpressionNode::Boolean(value)));
                }
                if !carrier.is_valid()
                    || program.normalized_type_identity_text(carrier) != value.type_name
                {
                    return Err("callable canonical value lost its exact declared carrier");
                }
                program
                    .materialize_canonical_const_expression(carrier, &decoded)
                    .ok_or("callable canonical value does not match its declared schema")
            }
            ValueReferenceAction::NamedValid { symbol, name } => {
                if let Some(declaration) = program.const_declaration_by_symbol(symbol) {
                    if declaration.evaluated_value.is_some()
                        && declaration.materialized_initializer.is_valid()
                    {
                        let initializer = declaration.materialized_initializer;
                        return Ok(program.expression_table.insert_copy(initializer));
                    }
                } else if program.variant_owner(symbol).is_some() {
                    let argument = expression::StaticMachineArgument {
                        symbol,
                        ..Default::default()
                    };
                    let value = program.canonical_aggregate_argument(carrier, &argument)?;
                    let decoded = value
                        .decode_encoding()
                        .ok_or("a static case lost its canonical value")?;
                    return program
                        .materialize_canonical_const_expression(carrier, &decoded)
                        .ok_or("a static case cannot be constructed at the selected carrier");
                } else if let Some(record) = program.conformance_by_symbol(symbol) {
                    if !record.lifetime_parameters.is_empty()
                        || !program.conformance_type_parameters(record).is_empty()
                    {
                        return Err("callable record value needs its complete closed application");
                    }
                    if !program
                        .type_reference_table
                        .contains_type_reference(carrier)
                        || !matches!(
                            program.type_reference_node(carrier),
                            types::TypeReferenceNode::Named { .. }
                                | types::TypeReferenceNode::Generic { .. }
                        )
                    {
                        return Err("callable record value lost its exact declared carrier");
                    }
                    let required =
                            crate::source_state::trait_definition::AppliedTraitScope::from_type_reference(
                                program,
                                carrier,
                                lexical_owner,
                            )
                            .ok_or("callable record value lost its exact declared carrier")?;
                    let actual =
                        crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                            program, record,
                        )
                        .ok_or("callable record value lost its complete schema application")?;
                    if actual
                        .matched_schema_scope(program, &required, true)
                        .is_none()
                    {
                        return Err("callable record value has another declared schema");
                    }
                    // Keep the exact named value. Member refinement and
                    // ordinary value-use checks still own its obligations.
                } else if program
                    .trait_definition_by_symbol(symbol)
                    .is_some_and(|declaration| declaration.is_boundary)
                {
                    if !program
                        .type_reference_table
                        .contains_type_reference(carrier)
                        || !matches!(
                            program.type_reference_node(carrier),
                            types::TypeReferenceNode::Named { .. }
                                | types::TypeReferenceNode::Generic { .. }
                        )
                    {
                        return Err("callable record value lost its exact declared carrier");
                    }
                    let required =
                        crate::source_state::trait_definition::AppliedTraitScope::from_type_reference(
                            program,
                            carrier,
                            lexical_owner,
                        )
                        .ok_or("callable record value lost its exact declared carrier")?;
                    if program
                        .boundary_slot_view_scope(symbol, &required, true)
                        .map_err(|_| "callable record value has another declared schema")?
                        .is_none()
                    {
                        return Err("callable record value has another declared schema");
                    }
                } else if !program
                    .data_type_parameter_by_symbol(symbol)
                    .is_some_and(|parameter| parameter.kind.is_const_or_value())
                {
                    return Err(
                        "callable expression argument does not name a const or value declaration",
                    );
                }
                Ok(program.expression_table.insert_name_path(
                    &expression::NamePath::resolved_from_iter([name], symbol, symbol),
                ))
            }
            ValueReferenceAction::GenericConformance {
                base_symbol,
                base_name,
            } => {
                if !program
                    .type_reference_table
                    .contains_type_reference(carrier)
                    || !matches!(
                        program.type_reference_node(carrier),
                        types::TypeReferenceNode::Named { .. }
                            | types::TypeReferenceNode::Generic { .. }
                    )
                {
                    return Err("callable record value lost its exact declared carrier");
                }
                let required =
                    crate::source_state::trait_definition::AppliedTraitScope::from_type_reference(
                        program,
                        carrier,
                        lexical_owner,
                    )
                    .ok_or("callable record value lost its exact declared carrier")?;
                let actual =
                    crate::source_state::trait_definition::AppliedTraitScope::from_conformance_type_reference(
                        program,
                        reference,
                        lexical_owner,
                    )
                    .ok_or("callable record value lost its complete schema application")?;
                if actual
                    .matched_schema_scope(program, &required, true)
                    .is_none()
                {
                    return Err("callable record value has another declared schema");
                }
                Ok(program.expression_table.insert_name_path(
                    &expression::NamePath::resolved_from_iter(
                        [base_name],
                        base_symbol,
                        base_symbol,
                    ),
                ))
            }
        }
    }

    pub(crate) fn selected_argument_reference(
        program: &mut TypedTrees,
        selected: &expression::StaticMachineArgument,
    ) -> Result<types::TypeReferenceHandle, &'static str> {
        if selected
            .application
            .as_ref()
            .is_some_and(|application| application.member.is_valid())
        {
            return Err(
                "qualified static member must resolve in its exact applied owner before type materialization",
            );
        }
        if selected.type_reference.is_valid() {
            return Ok(selected.type_reference);
        }
        if let Some(binding) = &selected.requirement_binding {
            let expression =
                program
                    .expression_table
                    .insert(expression::ExpressionNode::MachineValue(Box::new(
                        crate::source_state::callable_values::MachineValue {
                            type_reference: types::TypeReferenceHandle::invalid(),
                            selected: selected.clone(),
                            application: selected.authored_machine_application,
                            conformance: symbols::SymbolHandle::invalid(),
                            requirement: binding.requirement_symbol,
                            requirement_binding: Some(binding.clone()),
                        },
                    )));
            return Ok(program
                .type_reference_table
                .insert(types::TypeReferenceNode::ConstExpression(expression)));
        }
        if let Some(literal) = &selected.const_literal {
            let expression = program
                .expression_table
                .insert(expression::ExpressionNode::Integer(literal.clone()));
            return Ok(program
                .type_reference_table
                .insert(types::TypeReferenceNode::ConstExpression(expression)));
        }
        if !(selected.symbol.is_valid() && program.named_record_selection(selected.symbol).is_ok())
            && let Some(spelling) =
                crate::source_state::static_const_argument_spelling(program, selected)
            && let Some(value) =
                application_identity::const_value::CanonicalConstValue::from_atom(&spelling)
        {
            let node = match value
                .decode_encoding()
                .ok_or("applied callable canonical value is malformed")?
            {
                application_identity::const_value::DecodedCanonicalConstValue::Boolean(value) => {
                    let value = program
                        .expression_table
                        .insert(expression::ExpressionNode::Boolean(value));
                    types::TypeReferenceNode::ConstExpression(value)
                }
                _ => types::TypeReferenceNode::Named {
                    symbol: symbols::SymbolHandle::invalid(),
                    name: crate::source_state::name::Identifier::generated(value.atom()),
                },
            };
            return Ok(program.type_reference_table.insert(node));
        }
        if !selected.symbol.is_valid() || selected.evidence_projection.is_some() {
            return Err("applied callable has an unrepresented static type operand");
        }
        let Some(name_ref) = selected.path.last() else {
            return Err("applied callable lost its selected operand's diagnostic name");
        };
        let node = if let Some(application) = &selected.application {
            if let Some(sign) = program.symbols.integer_family(selected.symbol) {
                let [width] = application.arguments.as_ref() else {
                    return Err("an indexed integer type requires one width");
                };
                if !application.lifetime_arguments.is_empty() {
                    return Err("an indexed integer type takes no lifetime arguments");
                }
                if let Some(reference) = program.closed_integer_family_reference(sign, width)? {
                    return Ok(reference);
                }
            }
            let arguments = application
                .arguments
                .iter()
                .map(|argument| Self::selected_argument_reference(program, argument))
                .collect::<Result<Vec<_>, _>>()?;
            types::TypeReferenceNode::Generic {
                base_symbol: selected.symbol,
                base_name: name_ref.clone(),
                lifetime_arguments: application.lifetime_arguments.to_vec(),
                arguments: program
                    .type_reference_table
                    .insert_type_reference_handles(arguments),
            }
        } else {
            types::TypeReferenceNode::Named {
                symbol: selected.symbol,
                name: name_ref.clone(),
            }
        };
        Ok(program.type_reference_table.insert(node))
    }
}

#[cfg(test)]
mod tests;
