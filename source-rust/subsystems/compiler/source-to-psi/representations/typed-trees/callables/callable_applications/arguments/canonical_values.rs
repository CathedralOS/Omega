impl crate::source_state::TypedTrees {
    /// Lands a static scalar in its parameter's type before describing or
    /// specializing an application, reading values only from the canonical codec.
    pub fn prepare_callable_scalar_argument(
        &self,
        primitive: crate::source_state::types::PrimitiveType,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> Result<crate::source_state::expression::ExpressionNode, &'static str> {
        self.prepare_callable_scalar_argument_in(primitive, None, argument)
    }

    /// Like [`Self::prepare_callable_scalar_argument`], preserving domain
    /// qualifications so named constants match and bare literals cannot bypass checks.
    pub fn prepare_callable_scalar_argument_for_carrier(
        &self,
        carrier: crate::source_state::types::TypeReferenceHandle,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> Result<crate::source_state::expression::ExpressionNode, &'static str> {
        let primitive = self
            .primitive_type_reference(carrier)
            .ok_or("a static scalar binder has no primitive carrier")?;
        self.prepare_callable_scalar_argument_in(primitive, Some(carrier), argument)
    }

    fn prepare_callable_scalar_argument_in(
        &self,
        primitive: crate::source_state::types::PrimitiveType,
        expected_carrier: Option<crate::source_state::types::TypeReferenceHandle>,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> Result<crate::source_state::expression::ExpressionNode, &'static str> {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::types::PrimitiveType;
        use application_identity::const_value::CanonicalConstValue;
        use application_identity::const_value::DecodedCanonicalConstValue;
        use numeric_literals::{IntegerLanding, IntegerLiteral};

        if argument.application.is_some() || argument.evidence_projection.is_some() {
            return Err("a static scalar requires a closed value operand");
        }
        let has_declared_domains = expected_carrier.is_some_and(|carrier| {
            self.constant_domain_qualifications(carrier)
                .is_some_and(|domains| !domains.is_empty())
        });
        if has_declared_domains && argument.const_literal.is_some() {
            return Err("a literal cannot enter a domain-qualified const parameter without a cast");
        }
        if let Some(literal) = &argument.const_literal
            && (argument.symbol.is_valid()
                || !argument.path.is_empty()
                || (argument.type_reference.is_valid()
                    && self
                        .static_const_literal_from_type_reference(argument.type_reference)
                        .as_ref()
                        != Some(literal)))
        {
            return Err("a scalar literal cannot also select another operand");
        }
        if has_declared_domains
            && !argument.symbol.is_valid()
            && argument.type_reference.is_valid()
            && let crate::source_state::types::TypeReferenceNode::ConstExpression(expr) =
                self.type_reference_node(argument.type_reference)
            && !self
                .expression_table
                .materialization_source(*expr)
                .is_valid()
        {
            return Err("a literal cannot enter a domain-qualified const parameter without a cast");
        }
        let owned_literal;
        let literal = if let Some(literal) = &argument.const_literal {
            Some(literal)
        } else if argument.type_reference.is_valid() {
            owned_literal = self.static_const_literal_from_type_reference(argument.type_reference);
            owned_literal.as_ref()
        } else {
            None
        };
        if let Some(literal) = literal {
            let landed_type = primitive
                .computational_integer()
                .ok_or("an integer argument requires an integer carrier")?;
            let landing = IntegerLanding {
                landed_type,
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
            };
            if literal.landing().is_some_and(|stated| stated != landing)
                || !literal
                    .value_bignum()
                    .is_some_and(|value| landed_type.admits(&value))
            {
                return Err("a static integer is outside its declared carrier");
            }
            return Ok(ExpressionNode::Integer(
                literal.clone().with_landing(landing),
            ));
        }
        if primitive == PrimitiveType::Bool
            && !has_declared_domains
            && let Some(value) = argument.closed_boolean()
        {
            return Ok(ExpressionNode::Boolean(value));
        }
        let canonical = if argument.symbol.is_valid() {
            if let Some(declaration) = self.const_declaration_by_symbol(argument.symbol) {
                let carrier_matches = match expected_carrier {
                    Some(carrier) => {
                        declaration.declared_type == carrier
                            || self.normalized_type_identity(declaration.declared_type)
                                == self.normalized_type_identity(carrier)
                    }
                    None => {
                        matches!(
                            self.type_reference_node(declaration.declared_type),
                            crate::source_state::types::TypeReferenceNode::Named { .. }
                        ) && self.primitive_type_reference(declaration.declared_type)
                            == Some(primitive)
                    }
                };
                if !carrier_matches {
                    return Err("a named constant does not have its binder's carrier");
                }
            }
            crate::source_state::canonical_const_declaration_value(self, argument.symbol)
        } else if argument.type_reference.is_valid() {
            match self.type_reference_node(argument.type_reference) {
                crate::source_state::types::TypeReferenceNode::Named { symbol, name }
                    if !symbol.is_valid() =>
                {
                    CanonicalConstValue::from_atom(name.as_str())
                }
                crate::source_state::types::TypeReferenceNode::ConstExpression(value) => {
                    if let ExpressionNode::Boolean(value) = self.expression_table.expression(*value)
                    {
                        if primitive == PrimitiveType::Bool {
                            return Ok(ExpressionNode::Boolean(*value));
                        }
                        return Err("a static scalar does not have its binder's carrier");
                    } else if !has_declared_domains {
                        let decoded = match expected_carrier {
                            Some(carrier) => self
                                .decode_closed_const_aggregate_expression(carrier, *value)
                                .ok(),
                            None => self
                                .decode_closed_const_primitive_expression(primitive, None, *value)
                                .ok(),
                        };
                        decoded.and_then(|decoded| CanonicalConstValue::from_decoded(&decoded, ""))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        } else {
            argument
                .path
                .first()
                .filter(|_| argument.path.len() == 1)
                .and_then(|name| CanonicalConstValue::from_atom(name.as_str()))
        }
        .ok_or("a static scalar requires its canonical closed value")?;
        match canonical
            .decode_encoding()
            .ok_or("a static scalar has a malformed canonical value")?
        {
            DecodedCanonicalConstValue::Integer {
                integer_type,
                value,
            } if primitive.computational_integer() == Some(integer_type) => {
                let literal = IntegerLiteral::from_integer(value);
                Ok(ExpressionNode::Integer(literal.with_landing(
                    IntegerLanding {
                        landed_type: integer_type,
                        domain: numerics::arithmetic::ArithmeticDomain::Exact,
                    },
                )))
            }
            DecodedCanonicalConstValue::Boolean(value) if primitive == PrimitiveType::Bool => {
                Ok(ExpressionNode::Boolean(value))
            }
            _ => Err("a static scalar does not have its binder's carrier"),
        }
    }

    /// Returns the checked scalar value in its parameter's declared type.
    pub fn callable_scalar_value(
        &self,
        primitive: crate::source_state::types::PrimitiveType,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        use crate::source_state::expression::ExpressionNode;
        use application_identity::const_value::DecodedCanonicalConstValue;

        match self.prepare_callable_scalar_argument(primitive, argument)? {
            ExpressionNode::Integer(literal) => Ok(DecodedCanonicalConstValue::Integer {
                integer_type: primitive
                    .computational_integer()
                    .ok_or("an application's integer binding has no admitted carrier")?,
                value: literal
                    .value_bignum()
                    .ok_or("an application's integer binding has no canonical value")?,
            }),
            ExpressionNode::Boolean(value) => Ok(DecodedCanonicalConstValue::Boolean(value)),
            _ => Err("an application's value binding has no admitted scalar value"),
        }
    }

    /// Returns the schema of a const operation-record parameter without checking
    /// construction or callable refinement.
    pub fn static_record_schema(
        &self,
        reference: crate::source_state::types::TypeReferenceHandle,
        owner: symbols::SymbolHandle,
    ) -> Option<crate::source_state::trait_definition::AppliedTraitScope<'_>> {
        if !self.type_reference_table.contains_type_reference(reference)
            || !matches!(
                self.type_reference_table.type_reference(reference),
                crate::source_state::types::TypeReferenceNode::Named { .. }
                    | crate::source_state::types::TypeReferenceNode::Generic { .. }
            )
        {
            return None;
        }
        crate::source_state::trait_definition::AppliedTraitScope::from_type_reference(
            self, reference, owner,
        )
    }

    /// Builds a canonical callable atom from its declaration, static application,
    /// and optional requirement identity.
    pub fn canonical_callable_selection_value(
        &self,
        selected: &crate::source_state::expression::StaticMachineArgument,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        requirement: Option<String>,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        let (declaration, application) = crate::source_state::type_identity::portable_machine_selection_identity(
            self,
            selected,
            application,
            exact_sources,
        )
        .map_err(
            |_| "a canonical callable lost its exact selected declaration or static application",
        )?;
        let nominal = self
            .exact_owner_nominal_identity(declaration, exact_sources)
            .and_then(|identity| self.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or("a canonical callable lost its exact declaration owner")?;
        self.canonical_callable_atom(declaration, application, requirement, nominal)
    }

    pub(crate) fn canonical_callable_selection_value_in_context(
        &self,
        selected: &crate::source_state::expression::StaticMachineArgument,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        requirement: Option<String>,
        context: &crate::source_state::type_identity::identity_context::TypeIdentityContext<'_>,
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        let (declaration, application) = crate::source_state::type_identity::portable_machine_selection_identity_in_context(
            self, selected, application, context,
        ).map_err(|_| "a canonical callable lost its exact selected declaration or static application")?;
        let nominal = context.name(self, declaration, "");
        self.canonical_callable_atom(declaration, application, requirement, nominal)
    }

    fn canonical_callable_atom(
        &self,
        declaration: symbols::SymbolHandle,
        application: Option<String>,
        requirement: Option<String>,
        nominal: String,
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        if nominal.is_empty() {
            return Err("a canonical callable lost its declaration owner");
        }
        let callable = self
            .machine_by_symbol(declaration)
            .and_then(|machine| self.machine_callable_identity_text(machine))
            .filter(|identity| !identity.is_empty())
            .ok_or("a canonical callable lost its selected overload identity")?;
        let declaration = application_identity::type_identity::encoding::callable_declaration_path(
            &nominal, &callable,
        );
        Ok(
            application_identity::const_value::DecodedCanonicalConstValue::StaticCallable {
                declaration,
                application,
                requirement,
            },
        )
    }

    /// Encodes an existing checked machine value as a canonical atom after
    /// verifying its stored requirement row.
    pub fn canonical_static_callable_value(
        &self,
        value: &crate::source_state::callable_values::MachineValue,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        let machine = self
            .machine_by_symbol(value.selected.symbol)
            .or_else(|| self.machine_holding_state(value.selected.symbol))
            .ok_or("a canonical callable lost its exact selected declaration")?;
        let requirement = match (value.conformance.is_valid(), value.requirement.is_valid()) {
            (false, false) => None,
            (true, true) => {
                let (_, row, signature) = self
                    .named_conformance_member(value.conformance, value.requirement)?
                    .ok_or("a canonical callable lost its requirement binding")?;
                if row.realization_machine != machine.symbol {
                    return Err("a canonical callable changed its selected requirement member");
                }
                let owner = self
                    .trait_definition_by_symbol(row.declaring_trait)
                    .ok_or("a canonical callable lost its declaring schema")?;
                Some(self.trait_requirement_callable_identity_text(owner, signature))
            }
            (false, true) => {
                let (owner, signature) = self
                    .trait_machine_signature(value.requirement)
                    .ok_or("a canonical callable lost its declaring schema")?;
                if !self
                    .machine_trait_conformances
                    .span_or_empty(machine.satisfies)
                    .iter()
                    .any(|edge| edge.requirement_symbol == value.requirement)
                {
                    return Err("a canonical callable lost its exact requirement binding");
                }
                Some(self.trait_requirement_callable_identity_text(owner, signature))
            }
            (true, false) => {
                return Err("a canonical callable lost its complete requirement binding");
            }
        };
        self.canonical_callable_selection_value(
            &value.selected,
            value.application,
            requirement,
            exact_sources,
        )
    }

    pub(crate) fn is_closed_aggregate_operand(
        &self,
        carrier: crate::source_state::types::TypeReferenceHandle,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> bool {
        if !self.contains_type_reference(carrier)
            || self.primitive_type_reference(carrier).is_some()
        {
            return false;
        }
        if argument.symbol.is_valid() {
            return self.const_declaration_by_symbol(argument.symbol).is_some()
                || self.variant_owner(argument.symbol).is_some();
        }
        argument.application.is_none()
            && argument.evidence_projection.is_none()
            && argument.const_literal.is_none()
            && argument.type_reference.is_valid()
            && matches!(
                self.type_reference_node(argument.type_reference),
                crate::source_state::types::TypeReferenceNode::ConstExpression(expression)
                    if self.canonical_struct_literal_value(carrier, *expression).is_ok()
            )
    }

    /// Decodes a closed struct literal (such as `Configuration { minimum: 7 }`)
    /// into its canonical static value in `declared_type`.
    fn canonical_struct_literal_value(
        &self,
        declared_type: crate::source_state::types::TypeReferenceHandle,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        let decoded = self.decode_closed_const_aggregate_expression(declared_type, expression)?;
        application_identity::const_value::CanonicalConstValue::from_decoded(&decoded, "")
            .ok_or("a static aggregate exceeds the admitted static value profile")
    }

    fn decode_closed_const_aggregate_expression(
        &self,
        declared_type: crate::source_state::types::TypeReferenceHandle,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::types::TypeReferenceNode;
        use application_identity::const_value::DecodedCanonicalConstValue;

        if !self.expression_table.expression_is_valid(expression) {
            return Err("a static aggregate lost its expression");
        }
        // Resolve closed field (`CONFIG.minimum`) and array element (`ARR[1]`) projections.
        if let ExpressionNode::Member(member) = self.expression_table.expression(expression) {
            let receiver = self.decode_closed_const_untyped(member.receiver)?;
            let DecodedCanonicalConstValue::Record { fields, .. } = receiver else {
                return Err("a static field projection requires a closed record value");
            };
            let field_name = member.member.as_str();
            let (_, value) = fields
                .into_iter()
                .find(|(name, _)| name == field_name)
                .ok_or("a static field projection names an absent field")?;
            return self.verify_decoded_const_carrier(declared_type, value);
        }
        if let ExpressionNode::Indexed(indexed) = self.expression_table.expression(expression) {
            let receiver = self.decode_closed_const_untyped(indexed.collection)?;
            let DecodedCanonicalConstValue::Array { values, .. } = receiver else {
                return Err("a static element projection requires a closed array value");
            };
            let index = self.decode_closed_const_index(indexed.index)?;
            let value = values
                .into_iter()
                .nth(index)
                .ok_or("a static element projection is outside the declared array extent")?;
            return self.verify_decoded_const_carrier(declared_type, value);
        }
        if let Some(primitive) = self.primitive_type_reference(declared_type) {
            return self.decode_closed_const_primitive_expression(
                primitive,
                Some(declared_type),
                expression,
            );
        }
        if let ExpressionNode::Name(path) = self.expression_table.expression(expression)
            && path.symbol.is_valid()
            && !path.static_application.is_valid()
            && let Some(declaration) = self.const_declaration_by_symbol(path.symbol)
        {
            if declaration.declared_type != declared_type
                && self.normalized_type_identity(declaration.declared_type)
                    != self.normalized_type_identity(declared_type)
            {
                return Err("a static aggregate constant has another declared carrier");
            }
            let canonical =
                crate::source_state::canonical_const_declaration_value(self, declaration.symbol)
                    .ok_or("a static aggregate constant has no evaluated value")?;
            return canonical
                .decode_encoding()
                .ok_or("a static aggregate constant has a malformed encoding");
        }
        let unwrapped = self
            .unwrapped_type_reference(declared_type)
            .ok_or("a static aggregate lost its declared carrier")?;
        if let TypeReferenceNode::FixedArray { element_type, .. } =
            *self.type_reference_node(unwrapped)
        {
            let ExpressionNode::ArrayLiteral(elements) =
                self.expression_table.expression(expression)
            else {
                return Err("a static array requires a closed array literal");
            };
            let expected_len = self
                .closed_fixed_array_length(unwrapped)
                .ok_or("a static array carrier has no closed extent")?;
            let handles = self.expression_table.expression_handles(*elements);
            if handles.len() != expected_len {
                return Err("a static array literal does not match its declared extent");
            }
            let mut values = Vec::with_capacity(handles.len());
            for &element in handles {
                values.push(self.decode_closed_const_aggregate_expression(element_type, element)?);
            }
            return Ok(DecodedCanonicalConstValue::Array {
                type_name: self.display_type_reference(unwrapped),
                values,
            });
        }
        let ExpressionNode::StructLiteral(literal) = self.expression_table.expression(expression)
        else {
            return Err("a static aggregate requires a closed record literal");
        };
        if literal.case_symbol.is_some() {
            return Err("variant struct literal is not supported as an anonymous static record");
        }
        let definition = self
            .closed_data_definition(unwrapped)
            .or_else(|| {
                self.type_reference_node(unwrapped)
                    .as_named_symbol()
                    .and_then(|symbol| self.data_definition_by_symbol(symbol))
            })
            .ok_or("a static aggregate carrier has no data definition")?;
        if literal.type_symbol != definition.symbol {
            return Err("a static aggregate literal has another declared carrier");
        }
        let declared_members = self.data_members(definition);
        let written_fields = self.expression_table.struct_fields(literal.fields);
        if written_fields.len() != declared_members.len() {
            return Err("a static aggregate literal does not supply every declared field");
        }
        let mut fields = Vec::with_capacity(declared_members.len());
        for (index, member) in declared_members.iter().enumerate() {
            let Some(declared) = member.as_field() else {
                return Err("a static aggregate carrier has non-field members");
            };
            let written = written_fields
                .get(index)
                .filter(|field| {
                    (field.field_symbol.is_valid() && field.field_symbol == declared.symbol)
                        || field.name.as_str() == declared.name.as_str()
                })
                .or_else(|| {
                    written_fields.iter().find(|field| {
                        (field.field_symbol.is_valid() && field.field_symbol == declared.symbol)
                            || field.name.as_str() == declared.name.as_str()
                    })
                })
                .ok_or("a static aggregate literal is missing a declared field")?;
            let value = self
                .decode_closed_const_aggregate_expression(declared.type_reference, written.value)?;
            fields.push((declared.name.as_str().to_owned(), value));
        }
        Ok(DecodedCanonicalConstValue::Record {
            type_name: definition.name.as_str().to_owned(),
            fields,
        })
    }

    fn verify_decoded_const_carrier(
        &self,
        declared_type: crate::source_state::types::TypeReferenceHandle,
        value: application_identity::const_value::DecodedCanonicalConstValue,
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        use crate::source_state::types::{PrimitiveType, TypeReferenceNode};
        use application_identity::const_value::DecodedCanonicalConstValue;
        if let Some(primitive) = self.primitive_type_reference(declared_type) {
            return match value {
                DecodedCanonicalConstValue::Integer {
                    integer_type,
                    value,
                } if primitive.computational_integer() == Some(integer_type) => {
                    Ok(DecodedCanonicalConstValue::Integer {
                        integer_type,
                        value,
                    })
                }
                DecodedCanonicalConstValue::Boolean(flag) if primitive == PrimitiveType::Bool => {
                    Ok(DecodedCanonicalConstValue::Boolean(flag))
                }
                _ => Err("a projected static value does not match its declared carrier"),
            };
        }
        let unwrapped = self
            .unwrapped_type_reference(declared_type)
            .ok_or("a projected static value lost its declared carrier")?;
        if let TypeReferenceNode::FixedArray { element_type, .. } =
            *self.type_reference_node(unwrapped)
        {
            let expected_len = self
                .closed_fixed_array_length(unwrapped)
                .ok_or("a projected static array carrier has no closed extent")?;
            let DecodedCanonicalConstValue::Array { values, .. } = value else {
                return Err("a projected static value is not an array");
            };
            if values.len() != expected_len {
                return Err("a projected static array does not match its declared extent");
            }
            let mut checked = Vec::with_capacity(values.len());
            for element in values {
                checked.push(self.verify_decoded_const_carrier(element_type, element)?);
            }
            return Ok(DecodedCanonicalConstValue::Array {
                type_name: self.display_type_reference(unwrapped),
                values: checked,
            });
        }
        if let Some(definition) = self.closed_data_definition(unwrapped).or_else(|| {
            self.type_reference_node(unwrapped)
                .as_named_symbol()
                .and_then(|symbol| self.data_definition_by_symbol(symbol))
        }) {
            let DecodedCanonicalConstValue::Record { type_name, fields } = value else {
                return Err("a projected static value is not a record");
            };
            if type_name != definition.name.as_str() {
                return Err("a projected static record has another declared carrier");
            }
            return Ok(DecodedCanonicalConstValue::Record { type_name, fields });
        }
        Err("a projected static value has an unsupported carrier")
    }

    fn decode_closed_const_untyped(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        use crate::source_state::expression::ExpressionNode;
        use application_identity::const_value::DecodedCanonicalConstValue;

        if !self.expression_table.expression_is_valid(expression) {
            return Err("a static projection lost its receiver expression");
        }
        match self.expression_table.expression(expression) {
            ExpressionNode::Name(path) if path.symbol.is_valid() => {
                let canonical =
                    crate::source_state::canonical_const_declaration_value(self, path.symbol)
                        .ok_or("a static projection receiver constant has no evaluated value")?;
                canonical
                    .decode_encoding()
                    .ok_or("a static projection receiver constant has a malformed encoding")
            }
            ExpressionNode::Member(member) => {
                let receiver = self.decode_closed_const_untyped(member.receiver)?;
                let DecodedCanonicalConstValue::Record { fields, .. } = receiver else {
                    return Err("a static field projection requires a closed record value");
                };
                let field_name = member.member.as_str();
                fields
                    .into_iter()
                    .find(|(name, _)| name == field_name)
                    .map(|(_, value)| value)
                    .ok_or("a static field projection names an absent field")
            }
            ExpressionNode::Indexed(indexed) => {
                let receiver = self.decode_closed_const_untyped(indexed.collection)?;
                let DecodedCanonicalConstValue::Array { values, .. } = receiver else {
                    return Err("a static element projection requires a closed array value");
                };
                let index = self.decode_closed_const_index(indexed.index)?;
                values
                    .into_iter()
                    .nth(index)
                    .ok_or("a static element projection is outside the declared array extent")
            }
            ExpressionNode::StructLiteral(literal) if literal.case_symbol.is_none() => {
                let carrier = if literal.application_type.is_valid() {
                    literal.application_type
                } else {
                    self.type_reference_table
                        .find_named_type_reference(literal.type_symbol)
                        .ok_or("a static struct literal has no retained carrier")?
                };
                self.decode_closed_const_aggregate_expression(carrier, expression)
            }
            ExpressionNode::ArrayLiteral(elements) => {
                let carrier = self
                    .expression_table
                    .constructed_value_type_reference(expression);
                if carrier.is_valid() && self.type_reference_table.contains_type_reference(carrier)
                {
                    return self.decode_closed_const_aggregate_expression(carrier, expression);
                }
                let handles = self.expression_table.expression_handles(*elements);
                let mut values = Vec::with_capacity(handles.len());
                for &element in handles {
                    values.push(self.decode_closed_const_untyped(element)?);
                }
                Ok(DecodedCanonicalConstValue::Array {
                    type_name: String::new(),
                    values,
                })
            }
            ExpressionNode::Integer(literal) => {
                let landed_type = literal
                    .landing()
                    .map(|l| l.landed_type)
                    .ok_or("an unlanded integer has no static carrier")?;
                let value = literal
                    .value_bignum()
                    .ok_or("a static integer has no value")?;
                Ok(DecodedCanonicalConstValue::Integer {
                    integer_type: landed_type,
                    value,
                })
            }
            ExpressionNode::Boolean(flag) => Ok(DecodedCanonicalConstValue::Boolean(*flag)),
            _ => Err("a static projection requires a closed constant expression"),
        }
    }

    fn decode_closed_const_index(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<usize, &'static str> {
        let value = self.eval_closed_const_integer(expression)?;
        value
            .to_u64()
            .and_then(|v| usize::try_from(v).ok())
            .ok_or("a static array index must be a non-negative integer")
    }

    fn decode_closed_const_primitive_expression(
        &self,
        primitive: crate::source_state::types::PrimitiveType,
        declared_type: Option<crate::source_state::types::TypeReferenceHandle>,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::types::PrimitiveType;
        use application_identity::const_value::DecodedCanonicalConstValue;

        if !self.expression_table.expression_is_valid(expression) {
            return Err("a static scalar expression is invalid");
        }
        let verify_primitive = |decoded| match declared_type {
            Some(declared) => self.verify_decoded_const_carrier(declared, decoded),
            None => match decoded {
                DecodedCanonicalConstValue::Integer {
                    integer_type,
                    value,
                } if primitive.computational_integer() == Some(integer_type) => {
                    Ok(DecodedCanonicalConstValue::Integer {
                        integer_type,
                        value,
                    })
                }
                DecodedCanonicalConstValue::Boolean(flag) if primitive == PrimitiveType::Bool => {
                    Ok(DecodedCanonicalConstValue::Boolean(flag))
                }
                _ => Err("a static scalar does not match its declared carrier"),
            },
        };
        match self.expression_table.expression(expression) {
            ExpressionNode::Integer(literal) => {
                let landed_type = primitive
                    .computational_integer()
                    .ok_or("an integer field requires an integer carrier")?;
                let value = literal
                    .value_bignum()
                    .filter(|value| landed_type.admits(value))
                    .ok_or("a static integer field is outside its declared carrier")?;
                Ok(DecodedCanonicalConstValue::Integer {
                    integer_type: landed_type,
                    value,
                })
            }
            ExpressionNode::Boolean(value) if primitive == PrimitiveType::Bool => {
                Ok(DecodedCanonicalConstValue::Boolean(*value))
            }
            ExpressionNode::Name(path) if path.symbol.is_valid() => {
                let canonical =
                    crate::source_state::canonical_const_declaration_value(self, path.symbol)
                        .ok_or("a static aggregate field constant has no evaluated value")?;
                let decoded = canonical
                    .decode_encoding()
                    .ok_or("a static aggregate field constant has a malformed encoding")?;
                verify_primitive(decoded)
            }
            ExpressionNode::Member(_) | ExpressionNode::Indexed(_) => {
                let decoded = self.decode_closed_const_untyped(expression)?;
                verify_primitive(decoded)
            }
            ExpressionNode::Unary(_) | ExpressionNode::Binary(_) => {
                if primitive == PrimitiveType::Bool {
                    let flag = self.eval_closed_const_boolean(expression, 0)?;
                    return Ok(DecodedCanonicalConstValue::Boolean(flag));
                }
                let landed_type = primitive
                    .computational_integer()
                    .ok_or("an integer expression requires an integer carrier")?;
                let (value, landing) =
                    self.eval_closed_const_integer_with_landing(expression, Some(landed_type), 0)?;
                if landing.is_some_and(|stated| stated.landed_type != landed_type)
                    || !landed_type.admits(&value)
                {
                    return Err("a static integer expression is outside its declared carrier");
                }
                Ok(DecodedCanonicalConstValue::Integer {
                    integer_type: landed_type,
                    value,
                })
            }
            _ => Err("a static aggregate field requires a closed value"),
        }
    }

    fn eval_closed_const_integer(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<bignum::BigInt, &'static str> {
        self.eval_closed_const_integer_with_landing(expression, None, 0)
            .map(|(value, _)| value)
    }

    fn eval_closed_const_integer_with_landing(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
        expected: Option<numeric_literals::LandedIntegerType>,
        depth: usize,
    ) -> Result<(bignum::BigInt, Option<numeric_literals::IntegerLanding>), &'static str> {
        use crate::source_state::const_integer::ExactInteger;
        use crate::source_state::expression::{BinaryOperator, ExpressionNode, UnaryOperator};
        use application_identity::const_value::DecodedCanonicalConstValue;
        use bignum::{BigInt, IntegerBitwiseOperation};
        use numeric_literals::IntegerLanding;
        use numerics::arithmetic::ArithmeticDomain;

        if depth > 64 || !self.expression_table.expression_is_valid(expression) {
            return Err("a static integer expression is invalid");
        }
        match self.expression_table.expression(expression) {
            ExpressionNode::Integer(literal) => {
                let value = literal
                    .value_bignum()
                    .ok_or("a static integer literal has no value")?;
                let landing = literal.landing();
                if let Some(stated) = landing
                    && !stated.landed_type.admits(&value)
                {
                    return Err("a static integer literal is outside its declared carrier");
                }
                Ok((value, landing))
            }
            ExpressionNode::Name(path) if path.symbol.is_valid() => {
                let canonical =
                    crate::source_state::canonical_const_declaration_value(self, path.symbol)
                        .ok_or("a static integer constant has no evaluated value")?;
                match canonical
                    .decode_encoding()
                    .ok_or("a static integer constant has a malformed encoding")?
                {
                    DecodedCanonicalConstValue::Integer {
                        integer_type,
                        value,
                    } => Ok((
                        value,
                        Some(IntegerLanding {
                            landed_type: integer_type,
                            domain: ArithmeticDomain::Exact,
                        }),
                    )),
                    _ => Err("a static integer constant is not an integer"),
                }
            }
            ExpressionNode::Member(_) | ExpressionNode::Indexed(_) => {
                match self.decode_closed_const_untyped(expression)? {
                    DecodedCanonicalConstValue::Integer {
                        integer_type,
                        value,
                    } => Ok((
                        value,
                        Some(IntegerLanding {
                            landed_type: integer_type,
                            domain: ArithmeticDomain::Exact,
                        }),
                    )),
                    _ => Err("a projected static integer is not an integer"),
                }
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::BitwiseNot => {
                let (operand, landing) = self.eval_closed_const_integer_with_landing(
                    unary.operand,
                    expected,
                    depth + 1,
                )?;
                let carrier = landing
                    .map(|stated| stated.landed_type)
                    .or(expected)
                    .ok_or("bitwise-not requires a declared integer carrier")?;
                if !carrier.admits(&operand) {
                    return Err("a static bitwise-not operand is outside its declared carrier");
                }
                let result = if carrier.is_signed() {
                    operand.add(&BigInt::from_u64(1)).negate()
                } else {
                    let width = carrier
                        .bit_width()
                        .and_then(|bits| usize::try_from(bits).ok())
                        .filter(|&bits| bits <= 4096)
                        .ok_or("bitwise-not requires a fixed integer width")?;
                    let maximum = BigInt::from_u64(1)
                        .shl_bits(width)
                        .sub(&BigInt::from_u64(1));
                    maximum.sub(&operand)
                };
                if !carrier.admits(&result) {
                    return Err("a static bitwise-not result is outside its declared carrier");
                }
                Ok((
                    result,
                    Some(IntegerLanding {
                        landed_type: carrier,
                        domain: ArithmeticDomain::Exact,
                    }),
                ))
            }
            ExpressionNode::Binary(binary) if binary.policy == ArithmeticDomain::Exact => {
                match binary.operator {
                    BinaryOperator::Add
                    | BinaryOperator::Subtract
                    | BinaryOperator::Multiply
                    | BinaryOperator::Divide
                    | BinaryOperator::Modulo => {
                        let (left_val, left_landing) = self
                            .eval_closed_const_integer_with_landing(
                                binary.left,
                                expected,
                                depth + 1,
                            )?;
                        let (right_val, right_landing) = self
                            .eval_closed_const_integer_with_landing(
                                binary.right,
                                expected,
                                depth + 1,
                            )?;
                        match crate::source_state::const_integer::apply(
                            binary.operator,
                            (left_val, left_landing),
                            (right_val, right_landing),
                        ) {
                            ExactInteger::Value { value, landing } => Ok((value, landing)),
                            ExactInteger::Undecided | ExactInteger::Refused(_) => {
                                Err("a static integer expression has no exact value")
                            }
                        }
                    }
                    BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOr
                    | BinaryOperator::BitwiseXor => {
                        let (left_val, left_landing) = self
                            .eval_closed_const_integer_with_landing(
                                binary.left,
                                expected,
                                depth + 1,
                            )?;
                        let (right_val, right_landing) = self
                            .eval_closed_const_integer_with_landing(
                                binary.right,
                                expected,
                                depth + 1,
                            )?;
                        let landing = match (left_landing, right_landing) {
                            (Some(left), Some(right)) if left != right => {
                                return Err("a static bitwise operation mixes integer carriers");
                            }
                            (left, right) => left.or(right),
                        };
                        let carrier = landing
                            .map(|stated| stated.landed_type)
                            .or(expected)
                            .ok_or(
                                "a static bitwise operation requires a declared integer carrier",
                            )?;
                        if !carrier.admits(&left_val) || !carrier.admits(&right_val) {
                            return Err("a static bitwise operand is outside its declared carrier");
                        }
                        let operation = match binary.operator {
                            BinaryOperator::BitwiseAnd => IntegerBitwiseOperation::And,
                            BinaryOperator::BitwiseOr => IntegerBitwiseOperation::Or,
                            BinaryOperator::BitwiseXor => IntegerBitwiseOperation::Xor,
                            _ => unreachable!(),
                        };
                        let result = left_val.bitwise(&right_val, operation);
                        if !carrier.admits(&result) {
                            return Err("a static bitwise result is outside its declared carrier");
                        }
                        Ok((
                            result,
                            Some(IntegerLanding {
                                landed_type: carrier,
                                domain: ArithmeticDomain::Exact,
                            }),
                        ))
                    }
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight => {
                        let (left_val, left_landing) = self
                            .eval_closed_const_integer_with_landing(
                                binary.left,
                                expected,
                                depth + 1,
                            )?;
                        let (right_val, right_landing) = self
                            .eval_closed_const_integer_with_landing(
                                binary.right,
                                None,
                                depth + 1,
                            )?;
                        let carrier = left_landing
                            .map(|stated| stated.landed_type)
                            .or(expected)
                            .ok_or("a static shift requires a declared integer carrier")?;
                        if !carrier.admits(&left_val) {
                            return Err("a static shift value is outside its declared carrier");
                        }
                        if let Some(count_landing) = right_landing
                            && !count_landing.landed_type.admits(&right_val)
                        {
                            return Err("a static shift count is outside its declared carrier");
                        }
                        let width = carrier
                            .bit_width()
                            .ok_or("a static shift requires a fixed integer width")?;
                        let amount = if right_val.is_negative() {
                            return Err("a static shift count must be non-negative");
                        } else {
                            right_val
                                .to_u64()
                                .filter(|&count| count < width)
                                .ok_or("a static shift count must be below its declared width")?
                        };
                        let result = if left_val.is_zero() {
                            BigInt::zero()
                        } else if binary.operator == BinaryOperator::ShiftRight {
                            if amount >= left_val.bit_length() as u64 {
                                BigInt::from(if left_val.is_negative() { -1 } else { 0 })
                            } else {
                                let shift = usize::try_from(amount)
                                    .map_err(|_| "a static right shift exceeds host indexing")?;
                                left_val.shr_bits(shift)
                            }
                        } else {
                            let shift = usize::try_from(amount)
                                .ok()
                                .filter(|&shift| {
                                    left_val.bit_length().saturating_add(shift) <= 4096
                                })
                                .ok_or("a static left shift exceeds the evaluation width budget")?;
                            left_val.shl_bits(shift)
                        };
                        if !carrier.admits(&result) {
                            return Err("a static shift result is outside its declared carrier");
                        }
                        Ok((
                            result,
                            Some(IntegerLanding {
                                landed_type: carrier,
                                domain: ArithmeticDomain::Exact,
                            }),
                        ))
                    }
                    _ => Err("a static integer expression requires a closed value"),
                }
            }
            _ => Err("a static integer expression requires a closed value"),
        }
    }

    fn eval_closed_const_boolean(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
        depth: usize,
    ) -> Result<bool, &'static str> {
        use crate::source_state::expression::{BinaryOperator, ExpressionNode, UnaryOperator};
        use application_identity::const_value::DecodedCanonicalConstValue;
        use numerics::arithmetic::ArithmeticDomain;

        if depth > 64 || !self.expression_table.expression_is_valid(expression) {
            return Err("a static boolean expression is invalid");
        }
        match self.expression_table.expression(expression) {
            ExpressionNode::Boolean(flag) => Ok(*flag),
            ExpressionNode::Name(path) if path.symbol.is_valid() => {
                let canonical =
                    crate::source_state::canonical_const_declaration_value(self, path.symbol)
                        .ok_or("a static boolean constant has no evaluated value")?;
                match canonical
                    .decode_encoding()
                    .ok_or("a static boolean constant has a malformed encoding")?
                {
                    DecodedCanonicalConstValue::Boolean(flag) => Ok(flag),
                    _ => Err("a static boolean constant is not a boolean"),
                }
            }
            ExpressionNode::Member(_) | ExpressionNode::Indexed(_) => {
                match self.decode_closed_const_untyped(expression)? {
                    DecodedCanonicalConstValue::Boolean(flag) => Ok(flag),
                    _ => Err("a projected static boolean is not a boolean"),
                }
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                Ok(!self.eval_closed_const_boolean(unary.operand, depth + 1)?)
            }
            ExpressionNode::Binary(binary) if binary.policy == ArithmeticDomain::Exact => {
                match binary.operator {
                    BinaryOperator::And => {
                        if !self.eval_closed_const_boolean(binary.left, depth + 1)? {
                            Ok(false)
                        } else {
                            self.eval_closed_const_boolean(binary.right, depth + 1)
                        }
                    }
                    BinaryOperator::Or => {
                        if self.eval_closed_const_boolean(binary.left, depth + 1)? {
                            Ok(true)
                        } else {
                            self.eval_closed_const_boolean(binary.right, depth + 1)
                        }
                    }
                    BinaryOperator::Equal | BinaryOperator::NotEqual => {
                        if let Ok(left) = self.eval_closed_const_boolean(binary.left, depth + 1)
                            && let Ok(right) =
                                self.eval_closed_const_boolean(binary.right, depth + 1)
                        {
                            return Ok(if binary.operator == BinaryOperator::Equal {
                                left == right
                            } else {
                                left != right
                            });
                        }
                        let (left_val, left_landing) = self
                            .eval_closed_const_integer_with_landing(binary.left, None, depth + 1)?;
                        let (right_val, right_landing) = self
                            .eval_closed_const_integer_with_landing(
                                binary.right,
                                None,
                                depth + 1,
                            )?;
                        let landing = match (left_landing, right_landing) {
                            (Some(left), Some(right)) if left != right => {
                                return Err("a static comparison mixes integer carriers");
                            }
                            (left, right) => left.or(right),
                        };
                        if let Some(carrier) = landing
                            && (!carrier.landed_type.admits(&left_val)
                                || !carrier.landed_type.admits(&right_val))
                        {
                            return Err(
                                "a static comparison operand is outside its declared carrier",
                            );
                        }
                        Ok(if binary.operator == BinaryOperator::Equal {
                            left_val == right_val
                        } else {
                            left_val != right_val
                        })
                    }
                    BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual => {
                        let (left_val, left_landing) = self
                            .eval_closed_const_integer_with_landing(binary.left, None, depth + 1)?;
                        let (right_val, right_landing) = self
                            .eval_closed_const_integer_with_landing(
                                binary.right,
                                None,
                                depth + 1,
                            )?;
                        let landing = match (left_landing, right_landing) {
                            (Some(left), Some(right)) if left != right => {
                                return Err("a static comparison mixes integer carriers");
                            }
                            (left, right) => left.or(right),
                        };
                        if let Some(carrier) = landing
                            && (!carrier.landed_type.admits(&left_val)
                                || !carrier.landed_type.admits(&right_val))
                        {
                            return Err(
                                "a static comparison operand is outside its declared carrier",
                            );
                        }
                        Ok(match binary.operator {
                            BinaryOperator::Less => left_val < right_val,
                            BinaryOperator::LessOrEqual => left_val <= right_val,
                            BinaryOperator::Greater => left_val > right_val,
                            BinaryOperator::GreaterOrEqual => left_val >= right_val,
                            _ => unreachable!(),
                        })
                    }
                    _ => Err("a static boolean expression requires a closed value"),
                }
            }
            _ => Err("a static boolean expression requires a closed value"),
        }
    }

    /// Encodes an evaluated aggregate argument using the constant's declared type.
    pub fn canonical_aggregate_argument(
        &self,
        declared_type: crate::source_state::types::TypeReferenceHandle,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        if !self.contains_type_reference(declared_type) {
            return Err("a static aggregate has no declared carrier");
        }
        if argument.application.is_some()
            || argument.evidence_projection.is_some()
            || argument.const_literal.is_some()
        {
            return Err("a static aggregate needs its exact closed value operand");
        }
        if !argument.symbol.is_valid()
            && argument.type_reference.is_valid()
            && let crate::source_state::types::TypeReferenceNode::ConstExpression(expression) =
                self.type_reference_node(argument.type_reference)
        {
            return self.canonical_struct_literal_value(declared_type, *expression);
        }
        if let Some((owner, case)) = self.variant_owner(argument.symbol) {
            return self.canonical_case_argument(declared_type, owner, case);
        }
        let declaration = self
            .const_declaration_by_symbol(argument.symbol)
            .ok_or("a static aggregate has no evaluated declaration")?;
        if declaration.declared_type != declared_type
            && self.normalized_type_identity(declaration.declared_type)
                != self.normalized_type_identity(declared_type)
        {
            return Err("a static aggregate has another declared carrier");
        }
        let value =
            crate::source_state::canonical_const_declaration_value(self, declaration.symbol)
                .ok_or("a static aggregate lost its evaluated value")?;
        if !value.is_canonical_static_value() {
            return Err("a static aggregate has no canonical static value");
        }
        let decoded = value
            .decode_encoding()
            .ok_or("a static aggregate lost its canonical encoding")?;
        if !self.canonical_const_materialization_matches(
            declaration.declared_type,
            declaration.materialized_initializer,
            &decoded,
        ) {
            return Err("a static aggregate differs from its checked fields or selections");
        }
        Ok(value)
    }

    /// Encodes a named operation-record value in schema field order, retaining
    /// concrete selections rather than aliases.
    pub fn canonical_operation_record_value(
        &self,
        symbol: symbols::SymbolHandle,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        self.canonical_operation_record_value_with_records(symbol, exact_sources, None)
    }

    pub fn canonical_operation_record_value_with_records(
        &self,
        symbol: symbols::SymbolHandle,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
        operation_records: Option<&crate::source_state::type_identity::OperationRecordTable>,
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        crate::source_state::type_identity::portable_machine_applications::portable_operation_record_value_with_records(
            self,
            symbol,
            exact_sources,
            operation_records,
        )
        .map_err(|_| "a canonical operation record lost its finite selected-value identity")
    }

    /// Like `canonical_operation_record_value`, for invocation-scoped modules
    /// whose declarations may live in an anonymous source.
    pub fn invocation_operation_record_value(
        &self,
        symbol: symbols::SymbolHandle,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        crate::source_state::type_identity::portable_machine_applications::portable_operation_record_value_in_context(
            self,
            symbol,
            &crate::source_state::type_identity::identity_context::TypeIdentityContext {
                qualification: crate::source_state::type_identity::TypeIdentityQualification::PackageQualified,
                exact_toolchain_sources: exact_sources,
                ..Default::default()
            },
        )
        .map_err(|_| "a canonical operation record lost its finite selected-value identity")
    }

    /// Encodes a named implementation or boundary-slot view as one static record value.
    pub fn canonical_static_record_target_value(
        &self,
        target: crate::source_state::trait_definition::StaticRecordTarget,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        self.canonical_static_record_target_value_with_records(target, exact_sources, None)
    }

    pub fn canonical_static_record_target_value_with_records(
        &self,
        target: crate::source_state::trait_definition::StaticRecordTarget,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
        operation_records: Option<&crate::source_state::type_identity::OperationRecordTable>,
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        match target {
            crate::source_state::trait_definition::StaticRecordTarget::Implementation(symbol) => {
                self.canonical_operation_record_value_with_records(
                    symbol,
                    exact_sources,
                    operation_records,
                )
            }
            crate::source_state::trait_definition::StaticRecordTarget::BoundarySlotView {
                slot,
                parent_trait,
            } => self.canonical_boundary_slot_view_value(slot, parent_trait, exact_sources),
        }
    }

    /// Like `canonical_static_record_target_value`, for Stage 04 preparation and
    /// invocation-scoped modules before publication mode is chosen.
    pub fn invocation_static_record_target_value(
        &self,
        target: crate::source_state::trait_definition::StaticRecordTarget,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        match target {
            crate::source_state::trait_definition::StaticRecordTarget::Implementation(symbol) => {
                self.invocation_operation_record_value(symbol, exact_sources)
            }
            crate::source_state::trait_definition::StaticRecordTarget::BoundarySlotView {
                slot,
                parent_trait,
            } => self.canonical_boundary_slot_view_value(slot, parent_trait, exact_sources),
        }
    }

    /// Encodes a boundary-slot view by `(boundary_slot, parent_application, member_mapping)`'s
    /// identity; the selected provider is excluded.
    pub fn canonical_boundary_slot_view_value(
        &self,
        slot: symbols::SymbolHandle,
        parent_trait: symbols::SymbolHandle,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        crate::source_state::type_identity::portable_machine_applications::portable_boundary_slot_view_value(
            self,
            slot,
            parent_trait,
            exact_sources,
        )
        .map_err(|_| "a boundary-slot view lost its finite static identity")
    }

    pub(crate) fn canonical_boundary_slot_view_value_in_context(
        &self,
        slot: symbols::SymbolHandle,
        parent_trait: symbols::SymbolHandle,
        context: &crate::source_state::type_identity::identity_context::TypeIdentityContext<'_>,
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        use crate::source_state::trait_definition::AppliedTraitScope;
        use application_identity::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};

        let slot_declaration = self
            .trait_definition_by_symbol(slot)
            .filter(|declaration| declaration.is_boundary)
            .ok_or("a boundary-slot view has no boundary trait declaration")?;
        if !slot_declaration.lifetime_parameters.is_empty()
            || !self.trait_type_parameters(slot_declaration).is_empty()
        {
            return Err("a boundary-slot view needs its complete closed boundary slot");
        }
        let slot_root = AppliedTraitScope::abstract_scope(slot_declaration);
        let parent_root = slot_root
            .declaring_scope(self, parent_trait)
            .filter(|scope| !scope.declaration.is_boundary)
            .ok_or("a boundary-slot view lost its declared ordinary parent")?;
        let slot_nominal = context.name(self, slot, "");
        if slot_nominal.is_empty() {
            return Err("a boundary-slot view lost its boundary slot owner identity");
        }
        let schema =
            crate::source_state::type_identity::portable_record_schema_identity_in_context(
                self,
                &parent_root,
                context,
            )
            .map_err(|_| "a boundary-slot view lost its applied parent schema identity")?;
        let mut scopes = Vec::<AppliedTraitScope<'_>>::new();
        parent_root.try_visit(self, &mut |scope| {
            if scope.declaration.has_value_fields(self) {
                return Err("a boundary-slot view cannot materialize value or witness fields");
            }
            if let Some(previous) = scopes
                .iter()
                .find(|previous| previous.declaration.symbol == scope.declaration.symbol)
            {
                if !previous.same_application(self, scope) {
                    return Err(
                        "a boundary-slot view inherits different parent schema applications",
                    );
                }
            } else {
                scopes.push(scope.clone());
            }
            Ok(())
        })?;
        let mut fields = Vec::with_capacity(
            scopes
                .iter()
                .map(|scope| self.trait_machine_signatures(scope.declaration).len())
                .sum(),
        );
        for scope in scopes {
            for requirement in self.trait_machine_signatures(scope.declaration) {
                let requirement_text =
                    self.trait_requirement_callable_identity_text(scope.declaration, requirement);
                if requirement_text.is_empty() {
                    return Err("a boundary-slot view lost its applied member contract");
                }
                let declaration =
                    application_identity::type_identity::encoding::callable_declaration_path(
                        &slot_nominal,
                        &requirement_text,
                    );
                let value = DecodedCanonicalConstValue::StaticCallable {
                    declaration,
                    application: None,
                    requirement: Some(requirement_text.clone()),
                };
                fields.push((requirement_text, value));
            }
        }
        CanonicalConstValue::from_decoded(
            &DecodedCanonicalConstValue::Record {
                type_name: schema,
                fields,
            },
            "",
        )
        .ok_or("a boundary-slot view exceeds the admitted static value profile")
    }

    pub(crate) fn canonical_operation_record_value_in_context(
        &self,
        symbol: symbols::SymbolHandle,
        context: &crate::source_state::type_identity::identity_context::TypeIdentityContext<'_>,
    ) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
        use crate::source_state::trait_definition::AppliedTraitScope;
        use application_identity::const_value::CanonicalConstValue;
        use application_identity::const_value::DecodedCanonicalConstValue;

        let symbol = if context.identifies_constructed_values() {
            self.implementation_value_head(symbol)
        } else {
            symbol
        };
        let selected = self
            .conformance_by_symbol(symbol)
            .ok_or("a canonical operation record has no named value")?;
        if !self.implementation_is_closed_value(symbol)
            && (!selected.lifetime_parameters.is_empty()
                || !self.conformance_type_parameters(selected).is_empty())
        {
            return Err("a canonical operation record needs its complete closed application");
        }
        let root = AppliedTraitScope::from_conformance(self, selected)
            .ok_or("a canonical operation record lost its schema application")?;
        let schema =
            crate::source_state::type_identity::portable_record_schema_identity_in_context(
                self, &root, context,
            )
            .map_err(|_| "a canonical operation record lost its applied schema identity")?;
        let mut scopes = Vec::<AppliedTraitScope<'_>>::new();
        root.try_visit(self, &mut |scope| {
            if scope.declaration.has_value_fields(self) {
                return Err(
                    "a canonical operation record needs every ordinary and erased field value",
                );
            }
            if let Some(previous) = scopes
                .iter()
                .find(|previous| previous.declaration.symbol == scope.declaration.symbol)
            {
                if !previous.same_application(self, scope) {
                    return Err(
                        "a canonical operation record inherits different schema applications",
                    );
                }
            } else {
                scopes.push(scope.clone());
            }
            Ok(())
        })?;
        let mut fields = Vec::with_capacity(
            scopes
                .iter()
                .map(|scope| self.trait_machine_signatures(scope.declaration).len())
                .sum(),
        );
        for scope in scopes {
            for requirement in self.trait_machine_signatures(scope.declaration) {
                let (_, row, applied) = self
                    .named_conformance_member(symbol, requirement.symbol)?
                    .ok_or("a canonical operation record lost its exact member selection")?;
                if row.declaring_trait != scope.declaration.symbol {
                    return Err("a canonical operation record changed its declaring schema");
                }
                let requirement =
                    self.trait_requirement_callable_identity_text(scope.declaration, applied);
                if requirement.is_empty() {
                    return Err("a canonical operation record lost its applied member contract");
                }
                let selected_machine = self
                    .machine_by_symbol(row.realization_machine)
                    .ok_or("a canonical operation record lost its selected machine")?;
                let Some([entry]) = self.machine_states(selected_machine).as_array() else {
                    return Err("a canonical operation record needs one exact selected entry");
                };
                if entry.symbol != row.realization_state {
                    return Err("a canonical operation record changed its selected entry");
                }
                let selected = crate::source_state::expression::StaticMachineArgument {
                    symbol: selected_machine.symbol,
                    ..Default::default()
                };
                let value = self.canonical_callable_selection_value_in_context(
                    &selected,
                    crate::source_state::static_applications::StaticMachineApplicationHandle::invalid(),
                    Some(requirement.clone()),
                    context,
                )?;
                fields.push((requirement, value));
            }
        }
        CanonicalConstValue::from_decoded(
            &DecodedCanonicalConstValue::Record {
                type_name: schema,
                fields,
            },
            "",
        )
        .ok_or("a canonical operation record exceeds the admitted static value profile")
    }

    /// Builds the declaration's static argument tuple in binder order without
    /// instantiating an executable machine.
    pub(crate) fn prepare_callable_operand_application(
        &mut self,
        selected: &crate::source_state::expression::StaticMachineArgument,
        owner: symbols::SymbolHandle,
    ) -> Result<
        (
            crate::source_state::types::TypeReferenceHandle,
            Vec<crate::source_state::static_applications::StaticMachineBinding>,
        ),
        &'static str,
    > {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::static_applications::{
            StaticMachineBinding, StaticMachineBindingValue,
        };
        use crate::source_state::types::TypeReferenceNode;
        let owner = self.static_operand_region_supplier(selected, owner)?;
        let machine = self
            .machine_by_symbol(selected.symbol)
            .or_else(|| self.machine_holding_state(selected.symbol))
            .ok_or("a callable application requires its selected declaration")?;
        let declaration = machine.symbol;
        let parameters = self.machine_callable_parameters(machine);
        let application = selected.application.as_deref();
        if application.is_some_and(|application| application.member.is_valid())
            || application.map_or(0, |application| application.arguments.len()) != parameters.len()
            || application.map_or(0, |application| application.lifetime_arguments.len())
                != machine.lifetime_parameters.len()
            || parameters.iter().any(|parameter| {
                parameter.bounds != crate::source_state::data::DataProperties::default()
            })
            || (application.is_some()
                && (!machine.conformance_bounds.is_empty()
                    || !machine.declared_type_equations.is_empty()))
        {
            return Err("a callable application requires its complete admitted tuple and premises");
        }
        let name = machine.name.clone();
        let Some(application) = application else {
            let reference = self.type_reference_table.insert(TypeReferenceNode::Named {
                symbol: declaration,
                name,
            });
            self.type_reference_table
                .retain_operand_lifetime_owner(reference, owner)?;
            return Ok((reference, Vec::new()));
        };
        let mut arguments = Vec::with_capacity(parameters.len());
        let mut bindings = Vec::with_capacity(parameters.len());
        for (parameter, argument) in parameters.iter().zip(&application.arguments) {
            let reference = match parameter.kind {
                TypeParameterKind::Type => {
                    if argument.const_literal.is_some()
                        || argument.evidence_projection.is_some()
                        || (!argument.type_reference.is_valid()
                            && (!self.symbols.symbols().nodes().is_valid(argument.symbol)
                                || !matches!(
                                    self.symbols.get(argument.symbol).kind,
                                    symbols::SymbolKind::BuiltinType
                                        | symbols::SymbolKind::Data
                                        | symbols::SymbolKind::TypeParameter
                                )))
                    {
                        return Err("a callable type argument requires its resolved type");
                    }
                    let reference = self.static_operand_type_reference_in_scope(argument, owner)?;
                    if self.type_argument_names_value(reference) {
                        return Err("a callable type argument cannot be a value");
                    }
                    reference
                }
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    if !matches!(
                        self.type_reference_node(type_reference),
                        TypeReferenceNode::Named { .. }
                    ) {
                        return Err("a callable scalar requires its admitted declared carrier");
                    }
                    let primitive = self
                        .primitive_type_reference(type_reference)
                        .ok_or("a callable scalar requires its admitted carrier")?;
                    let value = self.prepare_callable_scalar_argument(primitive, argument)?;
                    let expression = self.expression_table.insert(value);
                    self.type_reference_table
                        .insert(TypeReferenceNode::ConstExpression(expression))
                }
                _ => {
                    return Err(
                        "a callable application requires its admitted callable or conformance argument",
                    );
                }
            };
            arguments.push(reference);
            bindings.push(StaticMachineBinding {
                parameter: parameter.symbol,
                value: if parameter.kind.is_const_or_value() {
                    StaticMachineBindingValue::Const(reference)
                } else {
                    StaticMachineBindingValue::Type(reference)
                },
            });
        }
        let arguments = self
            .type_reference_table
            .insert_type_reference_handles(arguments);
        let reference = self
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: declaration,
                base_name: name,
                lifetime_arguments: application.lifetime_arguments.to_vec(),
                arguments,
            });
        self.type_reference_table
            .retain_operand_lifetime_owner(reference, owner)?;
        Ok((reference, bindings))
    }
}
