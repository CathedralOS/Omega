//! Accepted contract facts and expressions used by public declarations, callable clauses, and providers.
use super::super::{declarations::unavailable, input::PolicySource};
use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewNominalOwner;
use review_evidence::record::{
    PackageReviewArithmeticDomain, PackageReviewCastForm, PackageReviewContractBinaryOperator,
    PackageReviewContractCallTarget, PackageReviewContractExpression,
    PackageReviewContractOperatorMeaning, PackageReviewTypeIdentity,
};
use source_compiler::representations::source_state::expression::{
    BinaryOperator, CollectionMeasure, ExpressionHandle, ExpressionNode, MemberSelection,
    TableIndexedExpression, TableUnaryExpression, UnaryOperator,
};
use source_compiler::representations::source_state::mathematical::MathematicalBody;
use source_compiler::representations::source_state::type_identity::builtin_type_identity;
use source_compiler::representations::source_state::types::{
    TypeReferenceHandle, TypeReferenceNode, builtin_type_atom,
};
use symbols::SymbolHandle;

/// Names in a reviewed clause come from its retained declaration, never from
/// their spelling. Domain predicates and callable clauses share this projection.
#[derive(Clone, Copy)]
pub(in crate::planning::package_review) struct ContractScope<'a> {
    pub owner: SymbolHandle,
    pub subject: Option<(SymbolHandle, TypeReferenceHandle)>,
    pub statics:
        arena::RootRows<'a, source_compiler::representations::source_state::data::TypeParameter>,
    pub parameters: arena::RootRows<
        'a,
        source_compiler::representations::source_state::signature::StateParameter,
    >,
    pub result: Option<TypeReferenceHandle>,
}

impl PolicySource<'_> {
    pub(in crate::planning::package_review) fn review_fact(
        &self,
        fact: &source_compiler::representations::source_state::domain::ProofFact,
        scope: ContractScope<'_>,
    ) -> Result<review_evidence::record::PackageReviewContractFact, Vec<Diagnostic>> {
        use review_evidence::record::PackageReviewContractFact;
        Ok(match fact {
            source_compiler::representations::source_state::domain::ProofFact::Expression(
                expression,
            ) => PackageReviewContractFact::Expression(self.scoped_expression(
                *expression,
                scope,
                0,
            )?),
            source_compiler::representations::source_state::domain::ProofFact::Membership(
                membership,
            ) => {
                let application = self
                    .typed()
                    .runtime_membership_domain_identity(
                        membership,
                        self.sources().exact_toolchain_sources(),
                        &[],
                        &[],
                    )
                    .map_err(unavailable)?;
                PackageReviewContractFact::Membership {
                    value: self.scoped_expression(membership.value, scope, 0)?,
                    domain: self.contract_domain(scope.owner, membership.domain_symbol)?,
                    application,
                }
            }
            _ => {
                return Err(unavailable("this contract clause's proposition binding"));
            }
        })
    }

    /// Selection and operand identity decide a spelled operator's meaning.
    /// The ledger need not contain a row for a fixed builtin connective, and
    /// absence of a row cannot itself turn an unresolved operator into one.
    fn builtin_operator(
        &self,
        expression: ExpressionHandle,
        scope: ContractScope<'_>,
        depth: usize,
        reviewed_operands: [&PackageReviewContractExpression; 2],
    ) -> Result<(), Vec<Diagnostic>> {
        let typed = self.typed();
        let ExpressionNode::Binary(binary) = typed.expression_table.expression(expression) else {
            return Err(unavailable("a non-binary contract operator"));
        };
        // Conjunction and disjunction are fixed clause connectives, not
        // overloadable operator families. The accepted judgment checked both
        // operands as clauses, and recursive projection still retains them.
        if matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or) {
            return Ok(());
        }
        use source_compiler::representations::source_state::closed_numeric::has_anonymous_numeric_results;
        use source_compiler::representations::source_state::operator::{
            binary_operator_spelling, core_integer_result, has_builtin_spelled_expression_meaning,
        };
        let operands = if reviewed_operands.into_iter().any(mathematical_integer) {
            // Both operands of a checked mathematical operation live in Int.
            // An anonymous literal takes that meaning from its other operand.
            let reference = typed
                .symbols
                .builtin_atom_symbol(symbols::BuiltinTypeAtom::Int)
                .and_then(|symbol| typed.type_reference_table.find_named_type_reference(symbol));
            [reference; 2]
        } else {
            [
                self.operand_type(binary.left, scope, depth + 1)?,
                self.operand_type(binary.right, scope, depth + 1)?,
            ]
        };
        let builtin = if let Some(spelling) = binary_operator_spelling(binary.operator) {
            has_builtin_spelled_expression_meaning(
                typed,
                scope.owner,
                expression,
                spelling,
                &operands,
            )
        } else if binary.operator.is_arithmetic() {
            // Shifts and bitwise operations have fixed integer signatures.
            // Typing determines the result carrier, including when a shift
            // count has a different carrier from the shifted value.
            core_integer_result(
                typed,
                binary.operator,
                binary.policy,
                operands[0],
                operands[1],
            )
            .is_some()
                || has_anonymous_numeric_results(typed, expression)
        } else {
            return Err(unavailable("an unserved contract operator family"));
        };
        if builtin {
            Ok(())
        } else {
            Err(unavailable(
                "a selected or unresolved contract operator meaning",
            ))
        }
    }

    // Record invariants can name a field without writing `self`. Only an
    // exact field declared directly by this predicate's owner has that receiver.
    fn subject_field_type(
        &self,
        scope: ContractScope<'_>,
        symbol: SymbolHandle,
    ) -> Option<TypeReferenceHandle> {
        scope.subject?;
        let typed = self.typed();
        let field = typed.unique_declared_field_by_symbol(symbol)?;
        (typed.symbols.get(field.symbol).parent == scope.owner).then_some(field.type_reference)
    }

    fn operand_type(
        &self,
        expression: ExpressionHandle,
        scope: ContractScope<'_>,
        depth: usize,
    ) -> Result<Option<TypeReferenceHandle>, Vec<Diagnostic>> {
        let typed = self.typed();
        let table = &typed.expression_table;
        if depth > 128 || !table.expression_is_valid(expression) {
            return Err(unavailable("an invalid or over-deep contract operand"));
        }
        let retained = table.constructed_value_type_reference(expression);
        if retained.is_valid() && typed.type_reference_table.contains_type_reference(retained) {
            return Ok(Some(retained));
        }
        let (atom, policy) = match table.expression(expression) {
            ExpressionNode::Name(name) => {
                if let Some((symbol, value_type)) = scope.subject
                    && symbol.is_valid()
                    && name.symbol == symbol
                {
                    return Ok(Some(value_type));
                }
                if let Some(field) = self.subject_field_type(scope, name.symbol) {
                    return Ok(Some(field));
                }
                if let Some(parameter) = scope.statics.iter().find(|p| p.symbol == name.symbol) {
                    return match parameter.kind {
                        source_compiler::representations::source_state::data::TypeParameterKind::Const {
                            type_reference,
                        }
                        | source_compiler::representations::source_state::data::TypeParameterKind::Value {
                            type_reference,
                        } => Ok(Some(type_reference)),
                        _ => Err(unavailable("a non-value contract binder")),
                    };
                }
                if let Some(parameter) = scope.parameters.iter().find(|p| p.symbol == name.symbol) {
                    return Ok(Some(parameter.type_reference));
                }
                if name.reserved_result_of == scope.owner
                    && scope.owner.is_valid()
                    && let Some(result) = scope.result
                {
                    return Ok(Some(result));
                }
                if name.symbol.is_valid()
                    && let Some(declaration) = typed.const_declaration_by_symbol(name.symbol)
                {
                    return Ok(Some(declaration.declared_type));
                }
                return Err(unavailable(
                    "a contract name outside its declaration's scope",
                ));
            }
            ExpressionNode::Member(member) if member.selection.field_symbol().is_valid() => {
                return self
                    .typed()
                    .unique_declared_field_by_symbol(member.selection.field_symbol())
                    .map(|field| Some(field.type_reference))
                    .ok_or_else(|| unavailable("a contract field's declared type"));
            }
            ExpressionNode::Member(member)
                if member.selection
                    == MemberSelection::CollectionMeasure(CollectionMeasure::Length) =>
            {
                (
                    symbols::BuiltinTypeAtom::U64,
                    numerics::arithmetic::ArithmeticDomain::Exact,
                )
            }
            ExpressionNode::Indexed(indexed) => {
                return self
                    .builtin_index_element_type(expression, indexed, scope, depth)
                    .map(Some);
            }
            ExpressionNode::Binary(binary) if binary.operator.is_arithmetic() => {
                use source_compiler::representations::source_state::{
                    closed_numeric::has_anonymous_numeric_results, operator::core_integer_result,
                };
                if has_anonymous_numeric_results(typed, expression) {
                    return Ok(None);
                }
                // The expression projection independently checks the selected operator.
                // Use the same carrier judgment as typing when its result is an operand.
                return core_integer_result(
                    typed,
                    binary.operator,
                    binary.policy,
                    self.operand_type(binary.left, scope, depth + 1)?,
                    self.operand_type(binary.right, scope, depth + 1)?,
                )
                .map(Some)
                .ok_or_else(|| unavailable("a computed contract operand's exact integer carrier"));
            }
            ExpressionNode::Cast(cast) if cast.result_type.is_valid() => {
                return Ok(Some(cast.result_type));
            }
            ExpressionNode::Integer(literal) => {
                let Some(landing) = literal.landing() else {
                    return Ok(None);
                };
                (builtin_type_atom(landing.landed_type), landing.domain)
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
                let reference = self
                    .operand_type(unary.operand, scope, depth + 1)?
                    .filter(|value| typed.type_reference_table.contains_type_reference(*value))
                    .ok_or_else(|| unavailable("the source type of a contract reference read"))?;
                let TypeReferenceNode::Reference { referee, .. } =
                    typed.type_reference_table.type_reference(reference)
                else {
                    return Err(unavailable(
                        "the referent type of a contract reference read",
                    ));
                };
                return typed
                    .type_reference_table
                    .contains_type_reference(*referee)
                    .then_some(Some(*referee))
                    .ok_or_else(|| {
                        unavailable("the declared referent of a contract reference read")
                    });
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::BitwiseNot => {
                // Complement preserves the operand's integer carrier and arithmetic policy.
                return self.operand_type(unary.operand, scope, depth + 1);
            }
            ExpressionNode::Boolean(_)
            | ExpressionNode::Unary(TableUnaryExpression {
                operator: UnaryOperator::LogicalNot,
                ..
            }) => (
                symbols::BuiltinTypeAtom::Bool,
                numerics::arithmetic::ArithmeticDomain::Exact,
            ),
            _ => return Err(unavailable("a contract operand's retained type")),
        };
        let reference = typed
            .symbols
            .builtin_atom_symbol(atom)
            .and_then(|symbol| {
                typed
                    .type_reference_table
                    .find_arithmetic_result_type_reference(symbol, policy)
            })
            .ok_or_else(|| unavailable("a contract operand's canonical declared carrier"))?;
        Ok(Some(reference))
    }

    fn builtin_index_element_type(
        &self,
        expression: ExpressionHandle,
        indexed: &TableIndexedExpression,
        scope: ContractScope<'_>,
        depth: usize,
    ) -> Result<TypeReferenceHandle, Vec<Diagnostic>> {
        use source_compiler::representations::source_state::{
            operator::builtin_index_read_is_spelled,
            type_system::source_projections::indexed_element_type_reference,
        };
        let typed = self.typed();
        let collection = self
            .operand_type(indexed.collection, scope, depth + 1)?
            .ok_or_else(|| unavailable("an indexed contract collection's declared type"))?;
        let index = self.operand_type(indexed.index, scope, depth + 1)?;
        if !builtin_index_read_is_spelled(
            typed,
            scope.owner,
            expression,
            &[Some(collection), index],
        ) {
            return Err(unavailable(
                "a selected or unresolved contract index operator",
            ));
        }
        indexed_element_type_reference(typed, collection, &[])
            .ok_or_else(|| unavailable("an indexed contract collection's element type"))
    }

    pub(in crate::planning::package_review) fn scoped_expression(
        &self,
        expression: ExpressionHandle,
        scope: ContractScope<'_>,
        depth: usize,
    ) -> Result<PackageReviewContractExpression, Vec<Diagnostic>> {
        use PackageReviewContractBinaryOperator as Output;
        use PackageReviewContractExpression as Expression;
        if depth > 128
            || !self
                .typed()
                .expression_table
                .expression_is_valid(expression)
        {
            return Err(unavailable("an invalid or over-deep contract expression"));
        }
        Ok(match self.typed().expression_table.expression(expression) {
            ExpressionNode::Boolean(value) => Expression::Boolean(*value),
            ExpressionNode::Integer(literal) => {
                let value = literal
                    .value_bignum()
                    .ok_or_else(|| unavailable("the value of an integer literal"))?;
                let value = Expression::Integer(value.to_string());
                if let Some(landing) = literal.landing() {
                    // A landed literal denotes a value conversion at this leaf. Its
                    // width can change the meaning of the enclosing operation.
                    let atom = builtin_type_atom(landing.landed_type);
                    Expression::Cast {
                        value: Box::new(value),
                        target: PackageReviewTypeIdentity {
                            canonical: builtin_type_identity(atom),
                        },
                        arithmetic_domain: review_arithmetic_domain(landing.domain),
                        semantic_domain: None,
                        semantic_domain_arguments: Vec::new(),
                        form: PackageReviewCastForm::Value,
                    }
                } else {
                    value
                }
            }
            ExpressionNode::Float(literal) => {
                use numeric_literals::FloatFormat;
                use review_evidence::record::PackageReviewFloatLiteral;
                Expression::Float(match literal.landing() {
                    Some(FloatFormat::F32) => PackageReviewFloatLiteral::F32(literal.f32_bits()),
                    Some(FloatFormat::F64) => {
                        PackageReviewFloatLiteral::F64(literal.landed_f64().to_bits())
                    }
                    None => return Err(unavailable("the checked width of a floating literal")),
                })
            }
            ExpressionNode::String(bytes) => Expression::ByteSequence(bytes.to_vec()),
            ExpressionNode::ArrayLiteral(values) => Expression::Array(
                self.typed()
                    .expression_table
                    .expression_handles(*values)
                    .iter()
                    .map(|value| self.scoped_expression(*value, scope, depth + 1))
                    .collect::<Result<_, _>>()?,
            ),
            ExpressionNode::Range(range) => {
                let endpoint = |value: ExpressionHandle| {
                    value
                        .is_valid()
                        .then(|| {
                            self.scoped_expression(value, scope, depth + 1)
                                .map(Box::new)
                        })
                        .transpose()
                };
                Expression::Range {
                    start: endpoint(range.start)?,
                    end: endpoint(range.end)?,
                    end_inclusive: range.end_inclusive,
                }
            }
            ExpressionNode::Borrow(borrow) => Expression::Reference {
                access: reference_access(borrow.access),
                target: Box::new(self.scoped_expression(borrow.target, scope, depth + 1)?),
            },
            ExpressionNode::Cast(cast) => {
                use language_core::cast_form::{CastEntryKind, CastForm};
                let (form, target) = match cast.form {
                    CastForm::Value => (PackageReviewCastForm::Value, cast.target_type),
                    CastForm::Recast(access) => (
                        PackageReviewCastForm::Recast(reference_access(access)),
                        cast.target_type,
                    ),
                    CastForm::Entry(entry) => {
                        if !cast.result_type.is_valid() {
                            return Err(unavailable("an unaccounted domain-cast entry"));
                        }
                        let form = match entry.kind {
                            CastEntryKind::Keep => PackageReviewCastForm::KeepDomain,
                            CastEntryKind::Remove => PackageReviewCastForm::RemoveDomain,
                            CastEntryKind::Add => PackageReviewCastForm::AddDomain,
                        };
                        (form, cast.result_type)
                    }
                };
                let semantic_domain = if cast.semantic_domain_symbol.is_valid() {
                    Some(self.contract_domain(scope.owner, cast.semantic_domain_symbol)?)
                } else if !cast.semantic_domain.is_empty() {
                    return Err(unavailable("an unresolved cast qualification"));
                } else {
                    None
                };
                Expression::Cast {
                    value: Box::new(self.scoped_expression(cast.value, scope, depth + 1)?),
                    target: self.declared_type(scope.owner, target)?,
                    arithmetic_domain: review_arithmetic_domain(cast.domain),
                    semantic_domain,
                    semantic_domain_arguments: self
                        .typed()
                        .type_reference_table
                        .type_reference_handles(cast.semantic_domain_arguments)
                        .iter()
                        .map(|r| self.declared_type(scope.owner, *r))
                        .collect::<Result<_, _>>()?,
                    form,
                }
            }
            ExpressionNode::Name(name) => {
                if scope
                    .subject
                    .is_some_and(|(symbol, _)| symbol.is_valid() && name.symbol == symbol)
                {
                    Expression::DomainSubject
                } else if self.subject_field_type(scope, name.symbol).is_some() {
                    Expression::Member {
                        receiver: Box::new(Expression::DomainSubject),
                        member: self.nominal(name.symbol)?,
                        case_variant: None,
                    }
                } else if let Some(position) =
                    scope.statics.iter().position(|p| p.symbol == name.symbol)
                {
                    Expression::GenericBinder(
                        u32::try_from(position)
                            .map_err(|_| unavailable("a contract static binder ordinal"))?,
                    )
                } else if let Some(position) = scope
                    .parameters
                    .iter()
                    .position(|p| p.symbol == name.symbol)
                {
                    Expression::Parameter(
                        u32::try_from(position)
                            .map_err(|_| unavailable("a contract parameter ordinal"))?,
                    )
                } else if scope.result.is_some()
                    && scope.owner.is_valid()
                    && name.reserved_result_of == scope.owner
                {
                    Expression::Result
                } else if name.symbol.is_valid()
                    && let Some(member) = self.typed().symbols.builtin_type_member(name.symbol)
                {
                    Expression::BuiltinTypeMember(member)
                } else if name.symbol.is_valid()
                    && let Some(declaration) = self.typed().const_declaration_by_symbol(name.symbol)
                {
                    if declaration.is_public {
                        Expression::Nominal(self.nominal(name.symbol)?)
                    } else {
                        // Private declarations have no row in the public API. The
                        // contract still depends on their type and checked value.
                        Expression::Constant {
                            declared_type: self
                                .type_identity(declaration.symbol, declaration.declared_type)?,
                            meaning: Box::new(self.const_meaning(declaration, depth + 1)?),
                        }
                    }
                } else {
                    return Err(unavailable(
                        "a contract name outside its declaration's scope",
                    ));
                }
            }
            ExpressionNode::Indexed(indexed) => {
                self.builtin_index_element_type(expression, indexed, scope, depth)?;
                Expression::Indexed {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    collection: Box::new(self.scoped_expression(
                        indexed.collection,
                        scope,
                        depth + 1,
                    )?),
                    index: Box::new(self.scoped_expression(indexed.index, scope, depth + 1)?),
                }
            }
            ExpressionNode::Unary(unary) => {
                use review_evidence::record::PackageReviewContractUnaryOperator as Operator;
                let operator = match unary.operator {
                    UnaryOperator::LogicalNot => Operator::LogicalNot,
                    UnaryOperator::BitwiseNot => Operator::BitwiseNot,
                    UnaryOperator::Dereference => Operator::Dereference,
                };
                Expression::Unary {
                    operator,
                    operand: Box::new(self.scoped_expression(unary.operand, scope, depth + 1)?),
                }
            }
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::CaseMembership => {
                let ExpressionNode::Name(case) =
                    self.typed().expression_table.expression(binary.right)
                else {
                    return Err(unavailable("the selected variant of a case test"));
                };
                let symbols = &self.typed().symbols;
                if !symbols.symbols().nodes().is_valid(case.symbol)
                    || symbols.get(case.symbol).kind != symbols::SymbolKind::Variant
                {
                    return Err(unavailable("the nominal declaration of a case test"));
                }
                Expression::CaseMembership {
                    subject: Box::new(self.scoped_expression(binary.left, scope, depth + 1)?),
                    case: self.nominal(case.symbol)?,
                }
            }
            ExpressionNode::Call(call) if call.layout_query.is_some() => {
                use language_core::data_layout_queries::DataLayoutQueryKind;
                use review_evidence::record::PackageReviewLayoutQueryKind;
                use source_compiler::representations::source_state::expression::DataLayoutQueryRequest;
                let Some(DataLayoutQueryRequest::Type { kind, operand }) = &call.layout_query
                else {
                    return Err(unavailable(
                        "the fixed type operand of a public layout observation",
                    ));
                };
                if !operand.type_reference.is_valid()
                    || operand.const_literal.is_some()
                    || operand.evidence_projection.is_some()
                    || call.receiver.is_valid()
                    || !call.arguments.is_empty()
                {
                    return Err(unavailable(
                        "the fixed type operand of a public layout observation",
                    ));
                }
                Expression::LayoutQuery {
                    kind: match kind {
                        DataLayoutQueryKind::Size => PackageReviewLayoutQueryKind::Size,
                        DataLayoutQueryKind::Alignment => PackageReviewLayoutQueryKind::Alignment,
                    },
                    operand: self.declared_type(scope.owner, operand.type_reference)?,
                }
            }
            ExpressionNode::Call(call) => {
                let source = self.typed();
                let is_identity = source
                    .symbols
                    .fixed_core_declaration_for_symbol(call.target_symbol)
                    == Some(symbols::FixedCoreDeclaration::Identity);
                let has_nonempty_application =
                    if call.authored_machine_application.is_valid() && !is_identity {
                        let application = source
                            .expression_table
                            .static_machine_application(call.authored_machine_application);
                        !application.arguments.is_empty()
                            || !application.selected_machine_arguments.is_empty()
                            || !application.input_selections.is_empty()
                            || !application.bindings.is_empty()
                            || !application.lifetime_bindings.is_empty()
                            || application.conformance_selection.is_some()
                            || application.callable_contract_source.is_valid()
                            || application.source_record_receiver.is_some()
                            || !application.forwarded_machine_binders.is_empty()
                    } else {
                        false
                    };
                if call.runtime_call.is_some()
                    || has_nonempty_application
                    || call.static_machine_parameter.is_valid()
                    || call.static_requirement_dispatch.is_some()
                    || (!call.machine_arguments.is_empty() && !is_identity)
                    || !call.evidence_arguments.is_empty()
                    || call.quotient_operation.is_some()
                    || call.private_layout_operation.is_some()
                    || call.installed_interrupt_operation.is_some()
                    || call.native_code_layout.is_some()
                    || call.exact_coercion_target.is_valid()
                    || call.requirement_application.is_valid()
                    || call.build_selection.is_valid()
                {
                    return Err(unavailable(
                        "the complete static, evidence or builtin arguments of this contract call",
                    ));
                }
                let mut static_arguments = Vec::new();
                let target = if let Some(function) = source
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)
                {
                    PackageReviewContractCallTarget::BuiltinFunction(function)
                } else if is_identity {
                    let [argument] = call.machine_arguments.as_ref() else {
                        return Err(unavailable(
                            "the complete static, evidence or builtin arguments of this contract call",
                        ));
                    };
                    if call.arguments.len() != 2
                        || !argument.type_reference.is_valid()
                        || argument.const_literal.is_some()
                        || argument.evidence_projection.is_some()
                        || argument.authored_machine_application.is_valid()
                        || argument.application.is_some()
                    {
                        return Err(unavailable(
                            "the complete static, evidence or builtin arguments of this contract call",
                        ));
                    }
                    static_arguments.push(
                        review_evidence::record::PackageReviewContractStaticArgument::Type(
                            self.declared_type(scope.owner, argument.type_reference)?,
                        ),
                    );
                    PackageReviewContractCallTarget::ProofView {
                        name: String::from("Identity"),
                    }
                } else {
                    let binding = call
                        .authored_call_binding
                        .as_ref()
                        .filter(|binding| {
                            binding.selected == call.target_symbol
                                && binding.original == binding.selected
                        })
                        .ok_or_else(|| {
                            unavailable("the checked nominal target of a contract call")
                        })?;
                    let nominal = self.nominal(binding.selected)?;
                    let retained = match source.symbols.get(binding.selected).kind {
                        symbols::SymbolKind::MathematicalDefinition => {
                            // The source commitment and declaration path identify the definition.
                            // A package-owned definition would need its own review record.
                            matches!(nominal.owner, PackageReviewNominalOwner::ToolchainSource(_))
                                && source.mathematical_definitions().iter().any(|definition| {
                                    definition.symbol == binding.selected
                                        && definition.is_public
                                        && definition.binders.is_empty()
                                        && definition.parameters.len() == call.arguments.len()
                                        && matches!(
                                            definition.body,
                                            MathematicalBody::Definition(_)
                                        )
                                })
                        }
                        symbols::SymbolKind::State => {
                            let parent = source.symbols.get(binding.selected).parent;
                            source.machine(parent).is_some_and(|machine| {
                                machine.is_public
                                    && machine.type_parameters.is_empty()
                                    && source
                                        .machine_states
                                        .span(machine.states)
                                        .and_then(|states| states.as_array())
                                        .is_some_and(|[state]| state.symbol == binding.selected)
                            })
                        }
                        _ => source.machine(binding.selected).is_some_and(|machine| {
                            machine.is_public && machine.type_parameters.is_empty()
                        }),
                    };
                    if !retained {
                        return Err(unavailable("a complete public contract-call signature"));
                    }
                    PackageReviewContractCallTarget::Nominal(nominal)
                };
                let receiver = call
                    .receiver
                    .is_valid()
                    .then(|| {
                        self.scoped_expression(call.receiver, scope, depth + 1)
                            .map(Box::new)
                    })
                    .transpose()?;
                let arguments = source
                    .expression_table
                    .expression_handles(call.arguments)
                    .iter()
                    .map(|a| self.scoped_expression(*a, scope, depth + 1))
                    .collect::<Result<_, _>>()?;
                Expression::Call {
                    receiver,
                    target,
                    static_arguments,
                    evidence_arguments: Vec::new(),
                    arguments,
                }
            }
            ExpressionNode::Member(member) => {
                let receiver =
                    Box::new(self.scoped_expression(member.receiver, scope, depth + 1)?);
                match member.selection {
                    MemberSelection::Field(field) => {
                        let declared = self
                            .typed()
                            .unique_declared_field_by_symbol(field)
                            .ok_or_else(|| unavailable("the unique selected field declaration"))?;
                        let parent = self.typed().symbols.get(declared.symbol).parent;
                        let case_variant = (self.typed().symbols.get(parent).kind
                            == symbols::SymbolKind::Variant)
                            .then(|| self.nominal(parent))
                            .transpose()?;
                        Expression::Member {
                            receiver,
                            member: self.nominal(field)?,
                            case_variant,
                        }
                    }
                    MemberSelection::CollectionMeasure(CollectionMeasure::Length) => {
                        Expression::CollectionLength {
                            collection: receiver,
                        }
                    }
                    MemberSelection::CollectionMeasure(CollectionMeasure::Capacity) => {
                        Expression::CollectionCapacity {
                            collection: receiver,
                        }
                    }
                    MemberSelection::Unresolved => {
                        return Err(unavailable("an unresolved contract member"));
                    }
                }
            }
            ExpressionNode::Binary(binary) => {
                let left = Box::new(self.scoped_expression(binary.left, scope, depth + 1)?);
                let right = Box::new(self.scoped_expression(binary.right, scope, depth + 1)?);
                self.builtin_operator(expression, scope, depth, [&left, &right])?;
                let operator = match binary.operator {
                    BinaryOperator::Add => Output::Add,
                    BinaryOperator::And => Output::And,
                    BinaryOperator::BitwiseAnd => Output::BitwiseAnd,
                    BinaryOperator::BitwiseOr => Output::BitwiseOr,
                    BinaryOperator::BitwiseXor => Output::BitwiseXor,
                    BinaryOperator::Divide => Output::Divide,
                    BinaryOperator::Equal => Output::Equal,
                    BinaryOperator::Greater => Output::Greater,
                    BinaryOperator::GreaterOrEqual => Output::GreaterOrEqual,
                    BinaryOperator::Less => Output::Less,
                    BinaryOperator::LessOrEqual => Output::LessOrEqual,
                    BinaryOperator::Modulo => Output::Modulo,
                    BinaryOperator::Multiply => Output::Multiply,
                    BinaryOperator::NotEqual => Output::NotEqual,
                    BinaryOperator::Or => Output::Or,
                    BinaryOperator::ShiftLeft => Output::ShiftLeft,
                    BinaryOperator::ShiftRight => Output::ShiftRight,
                    BinaryOperator::Subtract => Output::Subtract,
                    BinaryOperator::CaseMembership => {
                        return Err(unavailable("a nominal case test"));
                    }
                };
                if binary.policy != numerics::arithmetic::ArithmeticDomain::Exact {
                    return Err(unavailable("an unnormalized arithmetic contract policy"));
                }
                Expression::Binary {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    operator,
                    left,
                    right,
                }
            }
            _ => return Err(unavailable("this contract expression form")),
        })
    }
}

fn review_arithmetic_domain(
    domain: numerics::arithmetic::ArithmeticDomain,
) -> PackageReviewArithmeticDomain {
    use numerics::arithmetic::ArithmeticDomain;
    match domain {
        ArithmeticDomain::Exact => PackageReviewArithmeticDomain::Exact,
        ArithmeticDomain::Wrapping => PackageReviewArithmeticDomain::Wrapping,
        ArithmeticDomain::Saturating => PackageReviewArithmeticDomain::Saturating,
        ArithmeticDomain::Trapping => PackageReviewArithmeticDomain::Trapping,
    }
}

fn reference_access(
    access: language_core::ReferenceAccess,
) -> review_evidence::record::PackageReviewReferenceAccess {
    use review_evidence::record::PackageReviewReferenceAccess as Access;
    match access {
        language_core::ReferenceAccess::Shared => Access::Shared,
        language_core::ReferenceAccess::Mutable => Access::Mutable,
        language_core::ReferenceAccess::WriteOnly => Access::WriteOnly,
    }
}

/// Only mathematical arithmetic carries an embedded integer out to its parent.
/// A call, index or comparison can consume one and still return a runtime value.
fn mathematical_integer(expression: &PackageReviewContractExpression) -> bool {
    use PackageReviewContractBinaryOperator::{Add, Multiply, Subtract};
    use PackageReviewContractExpression as Expression;
    match expression {
        Expression::Call {
            target:
                PackageReviewContractCallTarget::BuiltinFunction(symbols::BuiltinFunction::IntegerEmbed),
            ..
        }
        | Expression::BuiltinTypeMember(symbols::BuiltinTypeMember::AddressBound) => true,
        Expression::Binary {
            operator: Add | Subtract | Multiply,
            left,
            right,
            ..
        } => mathematical_integer(left) || mathematical_integer(right),
        _ => false,
    }
}
