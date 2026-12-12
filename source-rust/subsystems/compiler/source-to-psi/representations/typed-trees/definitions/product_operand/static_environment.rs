use crate::declaration_selection::product_operands::*;
use crate::source_state::{TypedTrees, expression as expr, types};
use arena::{Handle, HandleSpan};
use source_text::SourceSpan;
use std::sync::Arc;
use symbols::SymbolHandle;

pub fn capture_static_environment(
    program: &TypedTrees,
    machine: SymbolHandle,
) -> Result<Option<Arc<ProductStaticEnvironment>>, String> {
    let mut specializations = program.machine_specializations.for_instance(machine);
    let Some(specialization) = specializations.next() else {
        return Ok(None);
    };
    if specializations.next().is_some() {
        return Err("Build helper has multiple exact specialization receipts".into());
    }
    if !specialization.binding_application.is_valid() {
        return Err(
            "Build helper specialization lost its original static binding application".into(),
        );
    }
    let binding_declaration = program
        .specialization_binding_declaration(specialization)
        .map_err(str::to_owned)?;
    let application = program.static_machine_application(specialization.binding_application);
    if application.binding_declaration != binding_declaration {
        return Err("Build helper specialization changed its exact binding declaration".into());
    }
    let owner = program
        .symbols
        .symbol_provenance_source_span(application.lexical_owner)
        .ok_or("Build helper actuals lost their original lexical owner")?;
    let mut capture = Capture {
        program,
        environment: ProductStaticEnvironment {
            template: program
                .symbols
                .symbol_provenance_source_span(specialization.template),
            lexical_owner: Some(owner),
            ..Default::default()
        },
        owner,
        types: Vec::new(),
        active_types: Vec::new(),
        expressions: Vec::new(),
        active_expressions: Vec::new(),
    };
    let template = program
        .machine_by_symbol(binding_declaration)
        .ok_or("Build helper lost its source binding declaration")?;
    let operand = program
        .specialization_source_operand(specialization)
        .map_err(str::to_owned)?;
    let selected = operand
        .application
        .as_deref()
        .ok_or("Build helper lost its reconstructed source application")?;
    for (formal, actual) in program
        .machine_callable_parameters(template)
        .iter()
        .zip(&selected.arguments)
    {
        let parameter = program
            .symbols
            .symbol_provenance_source_span(formal.symbol)
            .ok_or("Build helper static binder lost source identity")?;
        let argument = capture.operand(actual)?;
        let declared_type = match formal.kind {
            crate::source_state::data::TypeParameterKind::Const { type_reference } => {
                Some(type_reference)
            }
            _ => None,
        }
        .map(|reference| capture.ty(reference))
        .transpose()?
        .unwrap_or_default();
        capture
            .environment
            .bindings
            .insert(ProductStaticEnvironmentBinding {
                parameter,
                argument,
                lexical_owner: owner,
                declared_type,
            });
    }
    let mut parameter_owner = None;
    for binding in program.static_machine_application_lifetimes(specialization.binding_application)
    {
        let ordinal = template
            .lifetime_parameters
            .iter()
            .position(|parameter| parameter.as_str() == binding.parameter.as_str())
            .ok_or("Build helper lifetime binding has no exact template position")?;
        let owner_span = match parameter_owner {
            Some(span) => span,
            None => {
                let span = program
                    .symbols
                    .symbol_provenance_source_span(binding_declaration)
                    .ok_or("Build helper lifetime binder lost its original declaration")?;
                parameter_owner = Some(span);
                span
            }
        };
        let argument = capture.name(binding.argument.as_str(), SymbolHandle::invalid());
        capture
            .environment
            .lifetimes
            .insert(ProductStaticEnvironmentLifetime {
                parameter_owner: owner_span,
                parameter_ordinal: ordinal as u32,
                argument,
                lexical_owner: owner,
            });
    }
    capture.environment.identity = program
        .specialization_source_identity(specialization)
        .map_err(str::to_owned)?
        .into_bytes();
    Ok(Some(Arc::new(capture.environment)))
}

pub fn capture_closed_operand(
    program: &TypedTrees,
    argument: &expr::StaticMachineArgument,
    lexical_owner: SymbolHandle,
) -> Result<ProductStaticOperandGraph, String> {
    let owner = program
        .symbols
        .symbol_provenance_source_span(lexical_owner)
        .ok_or("closed Product application lost its original lexical scope")?;
    let mut capture = Capture {
        program,
        environment: ProductStaticEnvironment::default(),
        owner,
        types: Vec::new(),
        active_types: Vec::new(),
        expressions: Vec::new(),
        active_expressions: Vec::new(),
    };
    capture.environment.graph.root = capture.operand(argument)?;
    Ok(capture.environment.graph)
}

struct Capture<'a> {
    program: &'a TypedTrees,
    environment: ProductStaticEnvironment,
    owner: SourceSpan,
    types: Vec<(types::TypeReferenceHandle, Handle<ProductOperandType>)>,
    active_types: Vec<types::TypeReferenceHandle>,
    expressions: Vec<(expr::ExpressionHandle, Handle<ProductOperandExpression>)>,
    active_expressions: Vec<expr::ExpressionHandle>,
}
impl Capture<'_> {
    fn build_name(&self, text: &str, symbol: SymbolHandle) -> ProductOperandName {
        let program = self.program;
        let declaration = symbol
            .is_valid()
            .then(|| program.symbols.symbol_provenance_source_span(symbol))
            .flatten();
        ProductOperandName {
            authored_selection: Handle::invalid(),
            text: text.to_owned(),
            source_span: declaration.unwrap_or(self.owner),
            declaration,
            builtin_type: symbol
                .is_valid()
                .then(|| program.symbols.builtin_type_atom(symbol))
                .flatten(),
            builtin_function: symbol
                .is_valid()
                .then(|| program.symbols.builtin_function_for_symbol(symbol))
                .flatten(),
        }
    }
    fn name(&mut self, text: &str, symbol: SymbolHandle) -> Handle<ProductOperandName> {
        let built = self.build_name(text, symbol);
        self.environment.graph.names.insert(built)
    }
    fn names(
        &mut self,
        names: &[crate::source_state::name::Identifier],
    ) -> HandleSpan<ProductOperandName> {
        if names.is_empty() {
            return HandleSpan::empty();
        }
        let values = names
            .iter()
            .map(|name| self.build_name(name.as_str(), SymbolHandle::invalid()))
            .collect::<Vec<_>>();
        self.environment.graph.names.insert_many(values)
    }
    fn operand(
        &mut self,
        argument: &expr::StaticMachineArgument,
    ) -> Result<Handle<ProductStaticOperand>, String> {
        let program = self.program;
        if !argument.symbol.is_valid()
            && !argument.type_reference.is_valid()
            && argument.application.is_none()
            && argument.const_literal.is_none()
            && argument.path.len() == 1
            && let Some(value) = application_identity::const_value::CanonicalConstValue::from_atom(
                argument.path[0].as_str(),
            )
        {
            return Ok(self
                .environment
                .graph
                .operands
                .insert(ProductStaticOperand {
                    structural_type: self
                        .environment
                        .graph
                        .types
                        .insert(ProductOperandType::CanonicalConst(value)),
                    ..Default::default()
                }));
        }
        let path = if argument.path.is_empty() {
            HandleSpan::empty()
        } else {
            let names = argument
                .path
                .iter()
                .enumerate()
                .map(|(index, name)| {
                    self.build_name(
                        name.as_str(),
                        if index + 1 == argument.path.len() {
                            argument.symbol
                        } else {
                            SymbolHandle::invalid()
                        },
                    )
                })
                .collect::<Vec<_>>();
            self.environment.graph.names.insert_many(names)
        };
        let structural_type = if argument.type_reference.is_valid() {
            self.ty(argument.type_reference)?
        } else {
            Handle::invalid()
        };
        let application = if let Some(app) = &argument.application {
            let arguments = if app.arguments.is_empty() {
                HandleSpan::empty()
            } else {
                let values = app
                    .arguments
                    .iter()
                    .map(|argument| self.operand(argument))
                    .collect::<Result<Vec<_>, _>>()?;
                self.environment.graph.static_arguments.insert_many(values)
            };
            let lifetimes = self.names(&app.lifetime_arguments);
            let member = if app.member.is_valid() {
                let member = program
                    .expression_table
                    .static_member(app.member)
                    .ok_or("Build static actual has an invalid member continuation")?;
                self.operand(member)?
            } else {
                Handle::invalid()
            };
            self.environment
                .graph
                .applications
                .insert(ProductStaticApplication {
                    arguments,
                    lifetimes,
                    member,
                })
        } else {
            Handle::invalid()
        };
        let projection = argument.evidence_projection.as_ref().map(|projection| {
            (
                self.name(projection.term.as_str(), SymbolHandle::invalid()),
                self.name(projection.member.as_str(), SymbolHandle::invalid()),
            )
        });
        Ok(self
            .environment
            .graph
            .operands
            .insert(ProductStaticOperand {
                authored_selection: Handle::invalid(),
                path,
                structural_type,
                application,
                integer: argument.const_literal.clone(),
                projection,
                declaration: argument
                    .symbol
                    .is_valid()
                    .then(|| {
                        program
                            .symbols
                            .symbol_provenance_source_span(argument.symbol)
                    })
                    .flatten(),
            }))
    }
    fn type_arguments(
        &mut self,
        arguments: HandleSpan<types::TypeReferenceHandle>,
    ) -> Result<HandleSpan<Handle<ProductOperandType>>, String> {
        let program = self.program;
        let handles = program.type_reference_handles(arguments);
        if handles.is_empty() {
            return Ok(HandleSpan::empty());
        }
        let values = handles
            .iter()
            .map(|reference| self.ty(*reference))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(self.environment.graph.type_arguments.insert_many(values))
    }
    fn lookup_type(
        &self,
        reference: types::TypeReferenceHandle,
    ) -> Result<Handle<ProductOperandType>, usize> {
        if self.types.is_empty() {
            return Err(0);
        }
        let key = (reference.arena_index(), reference.generation());
        self.types
            .binary_search_by_key(&key, |(source, _)| {
                (source.arena_index(), source.generation())
            })
            .map(|index| self.types[index].1)
    }
    fn insert_type(
        &mut self,
        reference: types::TypeReferenceHandle,
        value: Handle<ProductOperandType>,
    ) {
        let key = (reference.arena_index(), reference.generation());
        match self
            .types
            .last()
            .map(|(source, _)| (source.arena_index(), source.generation()).cmp(&key))
        {
            Some(std::cmp::Ordering::Equal) => return,
            None | Some(std::cmp::Ordering::Less) => {
                self.types.push((reference, value));
                return;
            }
            Some(std::cmp::Ordering::Greater) => {}
        }
        let prefix = &self.types[..self.types.len() - 1];
        if let Err(position) = prefix.binary_search_by_key(&key, |(source, _)| {
            (source.arena_index(), source.generation())
        }) {
            self.types.insert(position, (reference, value));
        }
    }
    fn lookup_expression(
        &self,
        expression: expr::ExpressionHandle,
    ) -> Result<Handle<ProductOperandExpression>, usize> {
        if self.expressions.is_empty() {
            return Err(0);
        }
        let key = (expression.arena_index(), expression.generation());
        self.expressions
            .binary_search_by_key(&key, |(source, _)| {
                (source.arena_index(), source.generation())
            })
            .map(|index| self.expressions[index].1)
    }
    fn insert_expression(
        &mut self,
        expression: expr::ExpressionHandle,
        value: Handle<ProductOperandExpression>,
    ) {
        let key = (expression.arena_index(), expression.generation());
        match self
            .expressions
            .last()
            .map(|(source, _)| (source.arena_index(), source.generation()).cmp(&key))
        {
            Some(std::cmp::Ordering::Equal) => return,
            None | Some(std::cmp::Ordering::Less) => {
                self.expressions.push((expression, value));
                return;
            }
            Some(std::cmp::Ordering::Greater) => {}
        }
        let prefix = &self.expressions[..self.expressions.len() - 1];
        if let Err(position) = prefix.binary_search_by_key(&key, |(source, _)| {
            (source.arena_index(), source.generation())
        }) {
            self.expressions.insert(position, (expression, value));
        }
    }
    fn ty(
        &mut self,
        reference: types::TypeReferenceHandle,
    ) -> Result<Handle<ProductOperandType>, String> {
        if let Ok(value) = self.lookup_type(reference) {
            return Ok(value);
        }
        if self.active_types.contains(&reference) {
            return Err("Build static actual type contains a cycle".into());
        }
        let program = self.program;
        for alias in program
            .type_reference_table
            .type_alias_applications(reference)
        {
            // A helper environment receives the value of an ordinary Build call.
            // Its checked specialization owns the alias use and every supplied
            // argument, including arguments absent from the expanded type.
            // A closed Product snapshot has no such Build application owner.
            if self.environment.lexical_owner.is_none() {
                let obligation_free = alias.arguments.is_empty()
                    && alias.lifetime_arguments.is_empty()
                    && program.type_aliases().iter().any(|definition| {
                        definition.symbol == alias.declaration
                            && definition.is_public
                            && definition.type_parameters.is_empty()
                            && definition.lifetime_parameters.is_empty()
                            && definition.conformance_bounds.is_empty()
                    });
                if !obligation_free {
                    return Err(
                        "a retained Product application cannot yet carry transparent alias obligations"
                            .into(),
                    );
                }
                continue;
            }
            if alias.instance == alias.application
                || !program
                    .type_reference_table
                    .contains_type_reference(alias.application)
                || matches!(
                    program
                        .type_reference_table
                        .operand_origin(alias.application),
                    types::TypeOperandOrigin::ProductInput(_)
                )
            {
                return Err(
                    "a Build helper type alias lost its ordinary source application".into(),
                );
            }
        }
        self.active_types.push(reference);
        let value = match program.type_reference_table.type_reference(reference) {
            types::TypeReferenceNode::Callable { .. } => return Err(
                "a captured Build type needs the complete machine contract; the static operand format cannot retain it".into(),
            ),
            types::TypeReferenceNode::Unit => ProductOperandType::Unit,
            types::TypeReferenceNode::Named { symbol, name } => {
                if !symbol.is_valid()
                    && let Some(value) =
                        application_identity::const_value::CanonicalConstValue::from_atom(
                            name.as_str(),
                        )
                {
                    let value = self
                        .environment
                        .graph
                        .types
                        .insert(ProductOperandType::CanonicalConst(value));
                    self.active_types.pop();
                    self.insert_type(reference, value);
                    return Ok(value);
                }
                if let Some(application) = symbol
                    .is_valid()
                    .then(|| program.data_definition_by_symbol(*symbol))
                    .flatten()
                    .and_then(|definition| definition.generic_instance)
                {
                    let value = self.ty(application)?;
                    self.active_types.pop();
                    self.insert_type(reference, value);
                    return Ok(value);
                }
                if let Some(literal) =
                    program.static_const_literal_from_type_reference(reference)
                {
                    let expression = self.environment.graph.expressions.insert(
                        ProductOperandExpression {
                            source_span: self.owner,
                            authored_selections: HandleSpan::empty(),
                            kind: ProductExpressionKind::Integer(literal),
                        },
                    );
                    ProductOperandType::ConstExpression(expression)
                } else {
                    ProductOperandType::Named(self.name(name.as_str(), *symbol))
                }
            }
            types::TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                lifetime_arguments,
                arguments,
            } => ProductOperandType::Generic {
                name: self.name(base_name.as_str(), *base_symbol),
                lifetimes: self.names(lifetime_arguments),
                arguments: self.type_arguments(*arguments)?,
            },
            types::TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => ProductOperandType::Reference {
                referee: self.ty(*referee)?,
                access: *access,
                lifetime: lifetime
                    .as_ref()
                    .map(|name| self.name(name.as_str(), SymbolHandle::invalid())),
            },
            types::TypeReferenceNode::Slice { element_type } => {
                ProductOperandType::Slice(self.ty(*element_type)?)
            }
            types::TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => ProductOperandType::Array {
                element: self.ty(*element_type)?,
                length: match length {
                    types::FixedArrayLength::Literal(value) => {
                        ProductArrayLength::Literal(*value)
                    }
                    types::FixedArrayLength::Expression(value) => {
                        ProductArrayLength::Expression(self.ty(*value)?)
                    }
                    types::FixedArrayLength::ConstParameter { symbol, name } => {
                        match program.closed_fixed_array_length(reference) {
                            Some(length) => ProductArrayLength::Literal(length),
                            None => ProductArrayLength::Parameter(self.name(name.as_str(), *symbol)),
                        }
                    }
                    types::FixedArrayLength::ConstCall { machine, name, .. } => {
                        ProductArrayLength::Call(self.name(name.as_str(), *machine))
                    }
                },
            },
            types::TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base = self.ty(*base_type)?;
                let raw_constraints = program.type_reference_table.constraints(*constraints);
                let constraints = if raw_constraints.is_empty() {
                    HandleSpan::empty()
                } else {
                    let values = raw_constraints
                        .iter()
                        .map(|constraint| self.constraint(constraint))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.environment.graph.constraints.insert_many(values)
                };
                ProductOperandType::Constrained { base, constraints }
            }
            types::TypeReferenceNode::ConstExpression(expression) => {
                ProductOperandType::ConstExpression(self.expression(*expression)?)
            }
        };
        let value = self.environment.graph.types.insert(value);
        self.active_types.pop();
        self.insert_type(reference, value);
        Ok(value)
    }
    fn constraint(
        &mut self,
        value: &types::TypeConstraintNode,
    ) -> Result<ProductOperandConstraint, String> {
        Ok(match value {
            types::TypeConstraintNode::Named(name) => {
                ProductOperandConstraint::Named(self.name(name.as_str(), SymbolHandle::invalid()))
            }
            types::TypeConstraintNode::ArithmeticDomain(policy) => {
                ProductOperandConstraint::Arithmetic(*policy)
            }

            types::TypeConstraintNode::Domain(domain) => {
                let arguments = if domain.arguments.is_empty() {
                    HandleSpan::empty()
                } else {
                    let args = domain
                        .arguments
                        .iter()
                        .map(|reference| self.ty(*reference))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.environment.graph.type_arguments.insert_many(args)
                };
                ProductOperandConstraint::Domain {
                    name: self.name(domain.name.as_str(), domain.symbol),
                    arguments,
                }
            }
        })
    }
    fn expression_selections(
        &mut self,
        expression: expr::ExpressionHandle,
    ) -> Result<HandleSpan<ProductOperandSelection>, String> {
        let program = self.program;
        let ledger = program.authored_declaration_selections();
        let mut selections = Vec::new();
        for occurrence in program
            .expression_table
            .authored_selection_occurrences(expression)
        {
            let selection = ledger
                .get(occurrence)
                .ok_or("Build static actual retains an unknown authored selection")?;
            let rejoined = ledger
                .source_coordinate_occurrence(
                    selection.source_span(),
                    selection.exposure(),
                    selection.kind(),
                )
                .map_err(|reason| reason.to_string())?;
            if rejoined != occurrence {
                return Err(
                    "Build static actual changed its exact source selection association".into(),
                );
            }
            selections.push(ProductOperandSelection {
                source_span: selection.source_span(),
                exposure: selection.exposure(),
                kind: Some(selection.kind()),
            });
        }
        if selections.is_empty() {
            return Ok(HandleSpan::empty());
        }
        Ok(self.environment.graph.selections.insert_many(selections))
    }

    fn expression(
        &mut self,
        expression: expr::ExpressionHandle,
    ) -> Result<Handle<ProductOperandExpression>, String> {
        let program = self.program;
        if let Ok(value) = self.lookup_expression(expression) {
            return Ok(value);
        }
        if self.active_expressions.contains(&expression) {
            return Err("Build static actual expression contains a cycle".into());
        }
        self.active_expressions.push(expression);
        let kind = match program.expression_table.expression(expression) {
            expr::ExpressionNode::Integer(literal) => {
                ProductExpressionKind::Integer(literal.clone())
            }
            expr::ExpressionNode::Boolean(value) => ProductExpressionKind::Boolean(*value),
            expr::ExpressionNode::Float(value) => ProductExpressionKind::Float(value.clone()),
            expr::ExpressionNode::String(value) => ProductExpressionKind::Text(value.to_vec()),
            expr::ExpressionNode::Name(path) => {
                let members = program.expression_table.name_path_members(path.members);
                let names = if members.is_empty() {
                    HandleSpan::empty()
                } else {
                    let values = members
                        .iter()
                        .enumerate()
                        .map(|(index, name)| {
                            self.build_name(
                                name.as_str(),
                                if index + 1 == members.len() {
                                    path.symbol
                                } else {
                                    SymbolHandle::invalid()
                                },
                            )
                        })
                        .collect::<Vec<_>>();
                    self.environment.graph.names.insert_many(values)
                };
                ProductExpressionKind::Name(names)
            }
            expr::ExpressionNode::StructLiteral(literal) => {
                let name = self.name(literal.type_name.as_str(), literal.type_symbol);
                let case = literal
                    .case_name
                    .as_ref()
                    .map(|name| self.name(name.as_str(), literal.case_symbol.unwrap_or_default()));
                let raw_fields = program.expression_table.struct_fields(literal.fields);
                let fields = if raw_fields.is_empty() {
                    HandleSpan::empty()
                } else {
                    let values = raw_fields
                        .iter()
                        .map(|field| {
                            Ok(ProductOperandField {
                                name: self.name(field.name.as_str(), field.field_symbol),
                                value: self.expression(field.value)?,
                            })
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    self.environment.graph.fields.insert_many(values)
                };
                ProductExpressionKind::Record {
                    zero_omitted_fields: literal.zero_omitted_fields,
                    name,
                    case,
                    fields,
                }
            }
            expr::ExpressionNode::ArrayLiteral(elements) => {
                let raw_elements = program.expression_table.expression_handles(*elements);
                let values = if raw_elements.is_empty() {
                    HandleSpan::empty()
                } else {
                    let items = raw_elements
                        .iter()
                        .map(|value| self.expression(*value))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.environment
                        .graph
                        .expression_arguments
                        .insert_many(items)
                };
                ProductExpressionKind::Array(values)
            }
            expr::ExpressionNode::UndeterminedNaN(format) => {
                ProductExpressionKind::UndeterminedNaN(*format)
            }
            expr::ExpressionNode::ZeroValue(reference) => {
                ProductExpressionKind::ZeroValue(self.ty(*reference)?)
            }
            expr::ExpressionNode::TypeExpression(reference) => {
                ProductExpressionKind::TypeExpression(self.ty(*reference)?)
            }
            expr::ExpressionNode::Unary(unary) => ProductExpressionKind::Unary {
                operator: match unary.operator {
                    expr::UnaryOperator::BitwiseNot => ProductUnaryOperator::BitwiseNot,
                    expr::UnaryOperator::Dereference => ProductUnaryOperator::Dereference,
                    expr::UnaryOperator::LogicalNot => ProductUnaryOperator::LogicalNot,
                },
                operand: self.expression(unary.operand)?,
            },
            expr::ExpressionNode::Binary(binary) => ProductExpressionKind::Binary {
                left: self.expression(binary.left)?,
                right: self.expression(binary.right)?,
                operator: match binary.operator {
                    expr::BinaryOperator::CaseMembership => ProductBinaryOperator::CaseMembership,
                    expr::BinaryOperator::Add => ProductBinaryOperator::Add,
                    expr::BinaryOperator::And => ProductBinaryOperator::And,
                    expr::BinaryOperator::BitwiseAnd => ProductBinaryOperator::BitwiseAnd,
                    expr::BinaryOperator::BitwiseOr => ProductBinaryOperator::BitwiseOr,
                    expr::BinaryOperator::BitwiseXor => ProductBinaryOperator::BitwiseXor,
                    expr::BinaryOperator::Divide => ProductBinaryOperator::Divide,
                    expr::BinaryOperator::Equal => ProductBinaryOperator::Equal,
                    expr::BinaryOperator::Greater => ProductBinaryOperator::Greater,
                    expr::BinaryOperator::GreaterOrEqual => ProductBinaryOperator::GreaterOrEqual,
                    expr::BinaryOperator::Less => ProductBinaryOperator::Less,
                    expr::BinaryOperator::LessOrEqual => ProductBinaryOperator::LessOrEqual,
                    expr::BinaryOperator::Modulo => ProductBinaryOperator::Modulo,
                    expr::BinaryOperator::Multiply => ProductBinaryOperator::Multiply,
                    expr::BinaryOperator::NotEqual => ProductBinaryOperator::NotEqual,
                    expr::BinaryOperator::Or => ProductBinaryOperator::Or,
                    expr::BinaryOperator::ShiftLeft => ProductBinaryOperator::ShiftLeft,
                    expr::BinaryOperator::ShiftRight => ProductBinaryOperator::ShiftRight,
                    expr::BinaryOperator::Subtract => ProductBinaryOperator::Subtract,
                },
            },
            expr::ExpressionNode::Member(member) => ProductExpressionKind::Member {
                receiver: self.expression(member.receiver)?,
                member: self.name(member.member.as_str(), member.selection.field_symbol()),
            },
            expr::ExpressionNode::Indexed(indexed) => ProductExpressionKind::Indexed {
                receiver: self.expression(indexed.collection)?,
                index: self.expression(indexed.index)?,
            },
            expr::ExpressionNode::Cast(cast) => {
                let domain_arguments = self.type_arguments(cast.semantic_domain_arguments)?;
                let members = program
                    .expression_table
                    .name_path_members(cast.semantic_domain);
                let domain = self.names(members);
                ProductExpressionKind::Cast {
                    value: self.expression(cast.value)?,
                    target: self.ty(cast.target_type)?,
                    policy: cast.domain,
                    domain,
                    domain_arguments,
                    form: cast.form,
                }
            }
            expr::ExpressionNode::Call(call) => {
                if call.runtime_call.is_some() {
                    return Err("a runtime callable invocation must retain its checked materialized value before Product capture".into());
                }
                if call.native_code_layout.is_some() {
                    return Err("an executed static layout actual must retain its materialized value before Product capture".into());
                }
                let receiver = if call.receiver.is_valid() {
                    self.expression(call.receiver)?
                } else {
                    Handle::invalid()
                };
                let target = self.name(call.target.as_str(), call.target_symbol);
                if let Some(occurrence) = call.authored_call_selection {
                    let selection = program
                        .authored_declaration_selections()
                        .get(occurrence)
                        .ok_or("Build static call lost its authored Call occurrence")?;
                    if selection.kind()
                        != crate::declaration_selection::AuthoredDeclarationSelectionKind::Call
                        || !program
                            .expression_table
                            .authored_selection_occurrences(expression)
                            .any(|attached| attached == occurrence)
                    {
                        return Err(
                            "Build static call changed its source-owned Call association".into(),
                        );
                    }
                    self.environment.graph.names.get_mut(target).source_span =
                        selection.source_span();
                }
                let owner = if call.requirement_application.is_valid() {
                    self.ty(call.requirement_application)?
                } else {
                    Handle::invalid()
                };
                let static_arguments = if call.machine_arguments.is_empty() {
                    HandleSpan::empty()
                } else {
                    let values = call
                        .machine_arguments
                        .iter()
                        .map(|argument| self.operand(argument))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.environment.graph.static_arguments.insert_many(values)
                };
                let arg_handles = program.expression_table.expression_handles(call.arguments);
                let arguments = if arg_handles.is_empty() {
                    HandleSpan::empty()
                } else {
                    let values = arg_handles
                        .iter()
                        .map(|expression| self.expression(*expression))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.environment
                        .graph
                        .expression_arguments
                        .insert_many(values)
                };
                let evidence = self.names(&call.evidence_arguments);
                ProductExpressionKind::Call {
                    receiver,
                    target,
                    owner,
                    static_arguments,
                    arguments,
                    evidence,
                    acknowledgement: call.operational_acknowledgement,
                }
            }
            _ => {
                return Err(
                    "Build specialization has a non-static or unmaterialized selected value".into(),
                );
            }
        };
        let authored_selections = self.expression_selections(expression)?;
        let value = self
            .environment
            .graph
            .expressions
            .insert(ProductOperandExpression {
                source_span: program.expression_table.source_span(expression),
                authored_selections,
                kind,
            });
        self.active_expressions.pop();
        self.insert_expression(expression, value);
        Ok(value)
    }
}
