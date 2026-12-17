//! Accepted contract facts and expressions used by public declarations, callable clauses, and providers.
use super::super::{declarations::unavailable, input::PolicySource};
use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewNominalOwner;
use review_evidence::record::{
    PackageReviewArithmeticDomain, PackageReviewCastForm, PackageReviewContractBinaryOperator,
    PackageReviewContractCallTarget, PackageReviewContractExpression,
    PackageReviewContractOperatorMeaning, PackageReviewMatchArm, PackageReviewMatchField,
    PackageReviewMatchFieldAction, PackageReviewMatchPattern, PackageReviewNominalIdentity,
    PackageReviewTypeIdentity,
};
use source_compiler::representations::source_state::contract_expressions::{
    ContractCallTypeArguments, ContractExpression, ContractLayoutQuery, ContractMatchFieldAction,
    ContractMatchPattern,
};
use source_compiler::representations::source_state::expression::{
    BinaryOperator, CollectionMeasure, CompletedValueCapture, ExpressionHandle, MemberSelection,
    UnaryOperator,
};
use source_compiler::representations::source_state::mathematical::MathematicalBody;
use source_compiler::representations::source_state::type_identity::builtin_type_identity;
use source_compiler::representations::source_state::types::{
    TypeReferenceHandle, builtin_type_atom,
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
    pub parameters: ContractParameters<'a>,
    pub result: Option<TypeReferenceHandle>,
}

#[derive(Clone, Copy)]
pub(in crate::planning::package_review) enum ContractParameters<'a> {
    Callable(
        arena::RootRows<
            'a,
            source_compiler::representations::source_state::signature::StateParameter,
        >,
    ),
    Mathematical(&'a [(SymbolHandle, TypeReferenceHandle)]),
}

impl Default for ContractParameters<'_> {
    fn default() -> Self {
        Self::Callable(Default::default())
    }
}

impl<'a>
    From<
        arena::RootRows<
            'a,
            source_compiler::representations::source_state::signature::StateParameter,
        >,
    > for ContractParameters<'a>
{
    fn from(
        value: arena::RootRows<
            'a,
            source_compiler::representations::source_state::signature::StateParameter,
        >,
    ) -> Self {
        Self::Callable(value)
    }
}

impl ContractParameters<'_> {
    fn find(self, symbol: SymbolHandle) -> Option<(usize, TypeReferenceHandle)> {
        match self {
            Self::Callable(rows) => rows.iter().enumerate().find_map(|(position, row)| {
                (row.symbol == symbol).then_some((position, row.type_reference))
            }),
            Self::Mathematical(rows) => {
                rows.iter()
                    .enumerate()
                    .find_map(|(position, &(formal, reference))| {
                        (formal == symbol).then_some((position, reference))
                    })
            }
        }
    }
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
        match_subjects: &[arena::Handle<CompletedValueCapture>],
        depth: usize,
        reviewed_operands: [&PackageReviewContractExpression; 2],
    ) -> Result<(), Vec<Diagnostic>> {
        let typed = self.typed();
        let Some(ContractExpression::Binary(binary)) = typed.contract_expression(expression) else {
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
            let reference = typed.builtin_named_type_reference(symbols::BuiltinTypeAtom::Int);
            [reference; 2]
        } else {
            [
                self.operand_type(binary.left, scope, match_subjects, depth + 1)?,
                self.operand_type(binary.right, scope, match_subjects, depth + 1)?,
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

    /// An unannotated float literal passed to a non-generic operator machine
    /// takes the width of the formal it fills, as the checked call did.
    fn operator_float_literal(
        &self,
        operator: SymbolHandle,
        formal: TypeReferenceHandle,
        literal: &numeric_literals::FloatLiteral,
    ) -> Result<PackageReviewContractExpression, Vec<Diagnostic>> {
        use numeric_literals::FloatFormat;
        use review_evidence::record::PackageReviewFloatLiteral;
        let formal = self.declared_type(operator, formal)?.canonical;
        let format = if formal == builtin_type_identity(symbols::BuiltinTypeAtom::F32) {
            FloatFormat::F32
        } else if formal == builtin_type_identity(symbols::BuiltinTypeAtom::F64) {
            FloatFormat::F64
        } else {
            return Err(unavailable("the checked width of a floating literal"));
        };
        let literal = literal.with_landing(format);
        Ok(PackageReviewContractExpression::Float(match format {
            FloatFormat::F32 => PackageReviewFloatLiteral::F32(literal.f32_bits()),
            FloatFormat::F64 => PackageReviewFloatLiteral::F64(literal.landed_f64().to_bits()),
        }))
    }

    fn operand_type(
        &self,
        expression: ExpressionHandle,
        scope: ContractScope<'_>,
        match_subjects: &[arena::Handle<CompletedValueCapture>],
        depth: usize,
    ) -> Result<Option<TypeReferenceHandle>, Vec<Diagnostic>> {
        let typed = self.typed();
        if depth > 128 {
            return Err(unavailable("an invalid or over-deep contract operand"));
        }
        let Some(node) = typed.contract_expression(expression) else {
            return Err(unavailable("an invalid or over-deep contract operand"));
        };
        if let Some(retained) = typed.contract_constructed_value_type(expression) {
            return Ok(Some(retained));
        }
        let (atom, policy) = match node {
            ContractExpression::Name(name) => {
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
                if let Some((_, reference)) = scope.parameters.find(name.symbol) {
                    return Ok(Some(reference));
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
            ContractExpression::Member { selection, .. } if selection.field_symbol().is_valid() => {
                return self
                    .typed()
                    .unique_declared_field_by_symbol(selection.field_symbol())
                    .map(|field| Some(field.type_reference))
                    .ok_or_else(|| unavailable("a contract field's declared type"));
            }
            ContractExpression::Member {
                selection: MemberSelection::CollectionMeasure(CollectionMeasure::Length),
                ..
            } => (
                symbols::BuiltinTypeAtom::U64,
                numerics::arithmetic::ArithmeticDomain::Exact,
            ),
            ContractExpression::Call(call) => {
                // Projection has already retained this operand's nominal call.
                // Use the selected declaration's result for the enclosing operator.
                let result = call.exact_authored_call_target.and_then(|selected| {
                    let (machine, state) = if let Some(machine) = typed.machine(selected) {
                        (machine, typed.machine_states(machine).iter().next()?)
                    } else {
                        typed.unique_machine_by_entry_state_symbol(selected)?
                    };
                    (machine.is_public && machine.type_parameters.is_empty())
                        .then_some(state.return_type)
                });
                return result
                    .filter(|result| typed.contains_type_reference(*result))
                    .map(Some)
                    .ok_or_else(|| unavailable("a contract call's declared result type"));
            }
            ContractExpression::Indexed { collection, index } => {
                return self
                    .builtin_index_element_type(
                        expression,
                        collection,
                        index,
                        scope,
                        match_subjects,
                        depth,
                    )
                    .map(Some);
            }
            ContractExpression::Binary(binary) if binary.operator.is_arithmetic() => {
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
                    self.operand_type(binary.left, scope, match_subjects, depth + 1)?,
                    self.operand_type(binary.right, scope, match_subjects, depth + 1)?,
                )
                .map(Some)
                .ok_or_else(|| unavailable("a computed contract operand's integer type"));
            }
            ContractExpression::Cast(cast) if cast.result_type.is_valid() => {
                return Ok(Some(cast.result_type));
            }
            ContractExpression::Integer(literal) => {
                let Some(landing) = literal.landing() else {
                    return Ok(None);
                };
                (builtin_type_atom(landing.landed_type), landing.domain)
            }
            ContractExpression::Unary {
                operator: UnaryOperator::Dereference,
                operand,
            } => {
                let reference = self.operand_type(operand, scope, match_subjects, depth + 1)?;
                return typed
                    .contract_reference_target_type(reference)
                    .map(Some)
                    .map_err(unavailable);
            }
            ContractExpression::Unary {
                operator: UnaryOperator::BitwiseNot,
                operand,
            } => {
                // Complement preserves the operand's integer carrier and arithmetic policy.
                return self.operand_type(operand, scope, match_subjects, depth + 1);
            }
            ContractExpression::SavedSubject(saved) => {
                let Some(position) = match_subjects
                    .iter()
                    .position(|capture| *capture == saved.capture)
                else {
                    return Err(unavailable("a saved match subject outside its match scope"));
                };
                let Some(completed) = typed.contract_value_capture(saved.capture) else {
                    return Err(unavailable("an invalid saved match subject capture"));
                };
                return self.operand_type(
                    completed.subject,
                    scope,
                    &match_subjects[..position],
                    depth + 1,
                );
            }
            ContractExpression::Match(dispatch) => {
                let mut nested = match_subjects.to_vec();
                nested.extend_from_slice(dispatch.captures);
                let Some(first) = dispatch.arms.first() else {
                    return Err(unavailable("an empty contract match"));
                };
                return self.operand_type(first.value, scope, &nested, depth + 1);
            }
            ContractExpression::Boolean(_)
            | ContractExpression::Unary {
                operator: UnaryOperator::LogicalNot,
                ..
            } => (
                symbols::BuiltinTypeAtom::Bool,
                numerics::arithmetic::ArithmeticDomain::Exact,
            ),
            _ => return Err(unavailable("a contract operand's recorded type")),
        };
        let reference = typed
            .builtin_arithmetic_type_reference(atom, policy)
            .ok_or_else(|| unavailable("a contract operand's declared type"))?;
        Ok(Some(reference))
    }

    fn builtin_index_element_type(
        &self,
        expression: ExpressionHandle,
        collection_expression: ExpressionHandle,
        index_expression: ExpressionHandle,
        scope: ContractScope<'_>,
        match_subjects: &[arena::Handle<CompletedValueCapture>],
        depth: usize,
    ) -> Result<TypeReferenceHandle, Vec<Diagnostic>> {
        use source_compiler::representations::source_state::{
            operator::builtin_index_read_is_spelled,
            type_system::source_projections::indexed_element_type_reference,
        };
        let typed = self.typed();
        let collection = self
            .operand_type(collection_expression, scope, match_subjects, depth + 1)?
            .ok_or_else(|| unavailable("an indexed contract collection's declared type"))?;
        let index = self.operand_type(index_expression, scope, match_subjects, depth + 1)?;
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
        self.scoped_expression_in(
            expression,
            scope,
            review_evidence::record::PackageReviewSemanticDependencyExposure::PublicInterface,
            &[],
            depth,
        )
    }

    /// Encodes a target-dependent constant's initializer expression. The
    /// constant's declared type is checked separately as public interface;
    /// types named only inside its initializer (such as `size_of::<Main>()`)
    /// are private implementation dependencies of the constant's value.
    pub(in crate::planning::package_review) fn scoped_const_initializer(
        &self,
        expression: ExpressionHandle,
        scope: ContractScope<'_>,
        depth: usize,
    ) -> Result<PackageReviewContractExpression, Vec<Diagnostic>> {
        self.scoped_expression_in(
            expression,
            scope,
            review_evidence::record::PackageReviewSemanticDependencyExposure::PrivateImplementation,
            &[],
            depth,
        )
    }

    fn match_pattern_head(
        &self,
        head: ExpressionHandle,
    ) -> Result<Option<PackageReviewNominalIdentity>, Vec<Diagnostic>> {
        if !head.is_valid() {
            return Ok(None);
        }
        let Some(node) = self.typed().contract_expression(head) else {
            return Err(unavailable("an invalid contract match pattern head"));
        };
        let symbol = match node {
            ContractExpression::Name(name)
                if name.symbol.is_valid() && !name.has_static_application =>
            {
                name.symbol
            }
            ContractExpression::StructLiteral(literal) if literal.fields.is_empty() => literal
                .case_symbol
                .or_else(|| {
                    literal
                        .type_symbol
                        .is_valid()
                        .then_some(literal.type_symbol)
                })
                .ok_or_else(|| unavailable("an unresolved contract match pattern head"))?,
            _ => return Err(unavailable("a contract match pattern head")),
        };
        self.nominal(symbol).map(Some)
    }

    fn scoped_expression_in(
        &self,
        expression: ExpressionHandle,
        scope: ContractScope<'_>,
        exposure: review_evidence::record::PackageReviewSemanticDependencyExposure,
        match_subjects: &[arena::Handle<CompletedValueCapture>],
        depth: usize,
    ) -> Result<PackageReviewContractExpression, Vec<Diagnostic>> {
        use PackageReviewContractBinaryOperator as Output;
        use PackageReviewContractExpression as Expression;
        if depth > 128 {
            return Err(unavailable("an invalid or over-deep contract expression"));
        }
        let Some(node) = self.typed().contract_expression(expression) else {
            return Err(unavailable("an invalid or over-deep contract expression"));
        };
        Ok(match node {
            ContractExpression::Boolean(value) => Expression::Boolean(value),
            ContractExpression::Integer(literal) => {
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
            ContractExpression::Float(literal) => {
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
            ContractExpression::ByteSequence(bytes) => Expression::ByteSequence(bytes.to_vec()),
            ContractExpression::Array(values) => Expression::Array(
                values
                    .iter()
                    .map(|value| {
                        self.scoped_expression_in(
                            *value,
                            scope,
                            exposure,
                            match_subjects,
                            depth + 1,
                        )
                    })
                    .collect::<Result<_, _>>()?,
            ),
            ContractExpression::StructLiteral(literal) => {
                if literal.has_package
                    || literal.zero_omitted_fields
                    || !literal.plain_application
                    || !literal.type_symbol.is_valid()
                    || (literal.has_case_name && literal.case_symbol.is_none())
                {
                    return Err(unavailable("a contract constructor expression"));
                }
                let data = self.nominal(literal.type_symbol)?;
                let case = literal
                    .case_symbol
                    .map(|symbol| self.nominal(symbol))
                    .transpose()?;
                let mut fields = Vec::with_capacity(literal.fields.len());
                for field in literal.fields {
                    if !field.field_symbol.is_valid() {
                        return Err(unavailable("an unresolved contract constructor field"));
                    }
                    fields.push(review_evidence::record::PackageReviewConstructorField {
                        field: self.nominal(field.field_symbol)?,
                        value: self.scoped_expression_in(
                            field.value,
                            scope,
                            exposure,
                            match_subjects,
                            depth + 1,
                        )?,
                    });
                }
                Expression::Constructor { data, case, fields }
            }
            ContractExpression::Range {
                start,
                end,
                end_inclusive,
            } => {
                let endpoint = |value: Option<ExpressionHandle>| {
                    value
                        .map(|value| {
                            self.scoped_expression_in(
                                value,
                                scope,
                                exposure,
                                match_subjects,
                                depth + 1,
                            )
                            .map(Box::new)
                        })
                        .transpose()
                };
                Expression::Range {
                    start: endpoint(start)?,
                    end: endpoint(end)?,
                    end_inclusive,
                }
            }
            ContractExpression::Borrow { access, target } => Expression::Reference {
                access: reference_access(access),
                target: Box::new(self.scoped_expression_in(
                    target,
                    scope,
                    exposure,
                    match_subjects,
                    depth + 1,
                )?),
            },
            ContractExpression::Cast(cast) => {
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
                } else if cast.has_semantic_domain_spelling {
                    return Err(unavailable("an unresolved cast qualification"));
                } else {
                    None
                };
                Expression::Cast {
                    value: Box::new(self.scoped_expression_in(
                        cast.value,
                        scope,
                        exposure,
                        match_subjects,
                        depth + 1,
                    )?),
                    target: self.declared_type_with_exposure(scope.owner, target, exposure)?,
                    arithmetic_domain: review_arithmetic_domain(cast.domain),
                    semantic_domain,
                    semantic_domain_arguments: cast
                        .semantic_domain_arguments
                        .iter()
                        .map(|r| self.declared_type_with_exposure(scope.owner, *r, exposure))
                        .collect::<Result<_, _>>()?,
                    form,
                }
            }
            ContractExpression::Name(name) => {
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
                } else if let Some((position, _)) = scope.parameters.find(name.symbol) {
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
            ContractExpression::Indexed { collection, index } => {
                self.builtin_index_element_type(
                    expression,
                    collection,
                    index,
                    scope,
                    match_subjects,
                    depth,
                )?;
                Expression::Indexed {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    collection: Box::new(self.scoped_expression_in(
                        collection,
                        scope,
                        exposure,
                        match_subjects,
                        depth + 1,
                    )?),
                    index: Box::new(self.scoped_expression_in(
                        index,
                        scope,
                        exposure,
                        match_subjects,
                        depth + 1,
                    )?),
                }
            }
            ContractExpression::Unary { operator, operand } => {
                use review_evidence::record::PackageReviewContractUnaryOperator as Operator;
                let operator = match operator {
                    UnaryOperator::LogicalNot => Operator::LogicalNot,
                    UnaryOperator::BitwiseNot => Operator::BitwiseNot,
                    UnaryOperator::Dereference => Operator::Dereference,
                };
                Expression::Unary {
                    operator,
                    operand: Box::new(self.scoped_expression_in(
                        operand,
                        scope,
                        exposure,
                        match_subjects,
                        depth + 1,
                    )?),
                }
            }
            ContractExpression::Binary(binary)
                if binary.operator == BinaryOperator::CaseMembership =>
            {
                let Some(ContractExpression::Name(case)) =
                    self.typed().contract_expression(binary.right)
                else {
                    return Err(unavailable("the selected variant of a case test"));
                };
                let symbols = &self.typed().symbols;
                if !symbols.symbols().nodes().is_valid(case.symbol)
                    || symbols.get(case.symbol).kind != symbols::SymbolKind::Variant
                {
                    return Err(unavailable("the named declaration of a case test"));
                }
                Expression::CaseMembership {
                    subject: Box::new(self.scoped_expression_in(
                        binary.left,
                        scope,
                        exposure,
                        match_subjects,
                        depth + 1,
                    )?),
                    case: self.nominal(case.symbol)?,
                }
            }
            ContractExpression::Call(call) if call.callback_result_relation.is_valid() => {
                // The checked relation names the caller's static callback. Its
                // selected implementation can differ at each use of the caller.
                let binder = scope
                    .statics
                    .iter()
                    .position(|parameter| parameter.symbol == call.callback_result_relation)
                    .ok_or_else(|| {
                        unavailable("the static callback binder of a result relation")
                    })?;
                let arguments = call
                    .arguments
                    .iter()
                    .map(|&argument| {
                        self.scoped_expression_in(
                            argument,
                            scope,
                            exposure,
                            match_subjects,
                            depth + 1,
                        )
                    })
                    .collect::<Result<_, _>>()?;
                Expression::CallbackResultRelation {
                    binder: u32::try_from(binder)
                        .map_err(|_| unavailable("a contract static binder ordinal"))?,
                    arguments,
                }
            }
            ContractExpression::Call(call) if call.layout_query.is_some() => {
                use language_core::data_layout_queries::DataLayoutQueryKind;
                use review_evidence::record::PackageReviewLayoutQueryKind;
                let Some(ContractLayoutQuery::Type {
                    kind,
                    type_reference,
                }) = call.layout_query
                else {
                    return Err(unavailable(
                        "the fixed type operand of a public layout observation",
                    ));
                };
                Expression::LayoutQuery {
                    kind: match kind {
                        DataLayoutQueryKind::Size => PackageReviewLayoutQueryKind::Size,
                        DataLayoutQueryKind::Alignment => PackageReviewLayoutQueryKind::Alignment,
                    },
                    operand: self.declared_type_with_exposure(
                        scope.owner,
                        type_reference,
                        exposure,
                    )?,
                }
            }
            ContractExpression::Call(call) => {
                let source = self.typed();
                let is_identity = source
                    .symbols
                    .fixed_core_declaration_for_symbol(call.target_symbol)
                    == Some(symbols::FixedCoreDeclaration::Identity);
                // A core policy operator such as `offset <= 8` over a
                // `Trapping` offset is a call to a generic declaration of
                // the bundled library, applied at the operand's carrier.
                // Its type arguments are the whole application, so the
                // record keeps them beside the declaration's identity.
                let (applied_types, has_nonempty_application) = if is_identity {
                    (None, false)
                } else {
                    match call.applied_type_arguments {
                        ContractCallTypeArguments::Types(types) => (Some(types), false),
                        ContractCallTypeArguments::Unsupported => (None, true),
                        ContractCallTypeArguments::None => (None, false),
                    }
                };
                if call.has_unsupported_features
                    || has_nonempty_application
                    || (call.has_machine_arguments && !is_identity)
                {
                    return Err(unavailable(
                        "the complete static, evidence or builtin arguments of this contract call",
                    ));
                }
                // A non-generic operator machine, such as the `f32` `==` that
                // `Float::equal` declares, is selected by its operand types,
                // which also give an unannotated float literal operand its width.
                let operator_machine = source
                    .machine_token_binding_by_symbol(call.target_symbol)
                    .filter(|binding| {
                        binding.spelling.is_some() && binding.type_parameters.is_empty()
                    });
                let mut static_arguments = Vec::new();
                let target = if let Some(function) = source
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)
                {
                    PackageReviewContractCallTarget::BuiltinFunction(function)
                } else if is_identity {
                    let Some(type_reference) = call.identity_type_argument else {
                        return Err(unavailable(
                            "the complete static, evidence or builtin arguments of this contract call",
                        ));
                    };
                    static_arguments.push(
                        review_evidence::record::PackageReviewContractStaticArgument::Type(
                            self.declared_type_with_exposure(
                                scope.owner,
                                type_reference,
                                exposure,
                            )?,
                        ),
                    );
                    PackageReviewContractCallTarget::ProofView {
                        name: String::from("Identity"),
                    }
                } else {
                    // A written call names its target, and the binding must
                    // be that exact selection. An operator has no written
                    // name: operator selection chose the applied copy, which
                    // is the call's target.
                    let selected = match call.exact_authored_call_target {
                        Some(selected) => selected,
                        None if applied_types.is_some()
                            && source
                                .symbols
                                .get(call.target_symbol)
                                .generated_from
                                .is_valid() =>
                        {
                            call.target_symbol
                        }
                        // A non-generic operator machine, such as the `f32`
                        // `==` that `Float::equal` declares, is selected by
                        // its operand types alone; its symbol is the target.
                        None if operator_machine.is_some() => call.target_symbol,
                        _ => {
                            return Err(unavailable("the checked named target of a contract call"));
                        }
                    };
                    // For an applied generic, the selected symbol is the copy
                    // made for these arguments; the record names the
                    // declaration it was copied from.
                    let generated = source.symbols.get(selected).generated_from;
                    let declaration = if applied_types.is_some() && generated.is_valid() {
                        generated
                    } else {
                        selected
                    };
                    let nominal = self.nominal(declaration)?;
                    if let Some(types) = &applied_types {
                        let retained =
                            matches!(nominal.owner, PackageReviewNominalOwner::ToolchainSource(_))
                                && source.machine(declaration).is_some_and(|machine| {
                                    machine.is_public
                                        && machine.type_parameters.len() == types.len()
                                });
                        if !retained {
                            return Err(unavailable(format!(
                                "a complete contract-call signature for `{}`",
                                nominal.path
                            )));
                        }
                        for &reference in types {
                            static_arguments.push(
                                review_evidence::record::PackageReviewContractStaticArgument::Type(
                                    self.declared_type_with_exposure(
                                        scope.owner,
                                        reference,
                                        exposure,
                                    )?,
                                ),
                            );
                        }
                    }
                    let retained_machine = |symbol| -> Result<bool, Vec<Diagnostic>> {
                        let Some(machine) = source.machine(symbol) else {
                            return Ok(false);
                        };
                        if !machine.type_parameters.is_empty() {
                            return Ok(false);
                        }
                        if machine.is_public {
                            return Ok(true);
                        }
                        let Some(package) = self.sources().package_identity() else {
                            return Ok(false);
                        };
                        Ok(machine.supplies_checked_body()
                            && self.checked_mathematical_body(symbol)
                            && self.owns(symbol, package)?
                            && source
                                .machine_instantiation(symbol)
                                .is_ok_and(|instance| instance.is_none()))
                    };
                    let retained = applied_types.is_some()
                        || match source.symbols.get(selected).kind {
                            symbols::SymbolKind::MathematicalDefinition => {
                                // A toolchain definition is committed by its source. A definition
                                // in this Product also has its own public policy row.
                                let retained_owner = match nominal.owner {
                                    PackageReviewNominalOwner::ToolchainSource(_) => true,
                                    PackageReviewNominalOwner::Package(package)
                                        if self.sources().package_identity() == Some(package) =>
                                    {
                                        self.owns(selected, package)?
                                            || self.owns_in_scope(
                                                selected,
                                                package,
                                                source_provenance::DependencyScope::Build,
                                            )?
                                    }
                                    _ => false,
                                };
                                retained_owner
                                    && source.mathematical_definitions().iter().any(|definition| {
                                        definition.symbol == selected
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
                                let parent = source.symbols.get(selected).parent;
                                retained_machine(parent)?
                                    && source.machine(parent).is_some_and(|machine| {
                                        source
                                            .machine_states
                                            .span(machine.states)
                                            .and_then(|states| states.as_array())
                                            .is_some_and(|[state]| state.symbol == selected)
                                    })
                            }
                            _ => retained_machine(selected)?,
                        };
                    if !retained {
                        return Err(unavailable(format!(
                            "a complete contract-call signature for `{}`",
                            nominal.path
                        )));
                    }
                    PackageReviewContractCallTarget::Nominal(nominal)
                };
                let receiver = call
                    .receiver
                    .map(|receiver| {
                        self.scoped_expression_in(
                            receiver,
                            scope,
                            exposure,
                            match_subjects,
                            depth + 1,
                        )
                        .map(Box::new)
                    })
                    .transpose()?;
                let formals = operator_machine
                    .map(|binding| source.state_parameters.span_or_empty(binding.parameters));
                let arguments = call
                    .arguments
                    .iter()
                    .enumerate()
                    .map(|(position, a)| {
                        if let (Some(formals), Some(ContractExpression::Float(literal))) =
                            (&formals, source.contract_expression(*a))
                            && literal.landing().is_none()
                        {
                            let formal = formals.get(position).ok_or_else(|| {
                                unavailable("the operator formal of a floating literal")
                            })?;
                            return self.operator_float_literal(
                                call.target_symbol,
                                formal.type_reference,
                                literal,
                            );
                        }
                        self.scoped_expression_in(*a, scope, exposure, match_subjects, depth + 1)
                    })
                    .collect::<Result<_, _>>()?;
                Expression::Call {
                    receiver,
                    target,
                    static_arguments,
                    evidence_arguments: Vec::new(),
                    arguments,
                }
            }
            ContractExpression::Member {
                receiver,
                selection,
            } => {
                let receiver = Box::new(self.scoped_expression_in(
                    receiver,
                    scope,
                    exposure,
                    match_subjects,
                    depth + 1,
                )?);
                match selection {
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
            ContractExpression::Binary(binary) => {
                let left = Box::new(self.scoped_expression_in(
                    binary.left,
                    scope,
                    exposure,
                    match_subjects,
                    depth + 1,
                )?);
                let right = Box::new(self.scoped_expression_in(
                    binary.right,
                    scope,
                    exposure,
                    match_subjects,
                    depth + 1,
                )?);
                self.builtin_operator(expression, scope, match_subjects, depth, [&left, &right])?;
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
                        return Err(unavailable("a named case test"));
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
            ContractExpression::Match(dispatch) => {
                let captures = dispatch.captures;
                if captures.is_empty() {
                    return Err(unavailable("an empty contract match"));
                }
                let mut nested = match_subjects.to_vec();
                let mut subjects = Vec::with_capacity(captures.len());
                for &capture in captures {
                    let Some(completed) = self.typed().contract_value_capture(capture) else {
                        return Err(unavailable("a malformed contract match capture"));
                    };
                    if nested.contains(&capture) {
                        return Err(unavailable("a malformed contract match capture"));
                    }
                    if completed.definition != expression || !completed.subject_is_valid {
                        return Err(unavailable("a malformed contract match subject"));
                    }
                    subjects.push(self.scoped_expression_in(
                        completed.subject,
                        scope,
                        exposure,
                        match_subjects,
                        depth + 1,
                    )?);
                    nested.push(capture);
                }
                let arms = dispatch
                    .arms
                    .into_iter()
                    .map(|arm| {
                        let components = arm.patterns;
                        if !components.is_empty() && components.len() != captures.len() {
                            return Err(unavailable(
                                "a contract match arm with mismatched patterns",
                            ));
                        }
                        let patterns = if components.is_empty() {
                            vec![PackageReviewMatchPattern::Wildcard; captures.len()]
                        } else {
                            components
                                .into_iter()
                                .map(|component| match component {
                                    ContractMatchPattern::Wildcard => {
                                        Ok(PackageReviewMatchPattern::Wildcard)
                                    }
                                    ContractMatchPattern::Value(value) => {
                                        Ok(PackageReviewMatchPattern::Value(
                                            self.scoped_expression_in(
                                                value,
                                                scope,
                                                exposure,
                                                &nested,
                                                depth + 1,
                                            )?,
                                        ))
                                    }
                                    ContractMatchPattern::Destructure(pattern) => {
                                        if pattern.has_proof_selectors {
                                            return Err(unavailable(
                                                "a contract match pattern with proof selectors",
                                            ));
                                        }
                                        let head = self.match_pattern_head(pattern.head)?;
                                        let application_type = pattern
                                            .application_type
                                            .is_valid()
                                            .then(|| {
                                                self.declared_type_with_exposure(
                                                    scope.owner,
                                                    pattern.application_type,
                                                    exposure,
                                                )
                                            })
                                            .transpose()?;
                                        let fields = pattern
                                            .fields
                                            .into_iter()
                                            .map(|field| {
                                                if !field.field_symbol.is_valid() {
                                                    return Err(unavailable(
                                                        "an unresolved contract match field",
                                                    ));
                                                }
                                                let action = match field.action {
                                                    ContractMatchFieldAction::Bind => {
                                                        PackageReviewMatchFieldAction::Bind
                                                    }
                                                    ContractMatchFieldAction::Equal(value) => {
                                                        PackageReviewMatchFieldAction::Equal(
                                                            self.scoped_expression_in(
                                                                value,
                                                                scope,
                                                                exposure,
                                                                &nested,
                                                                depth + 1,
                                                            )?,
                                                        )
                                                    }
                                                    ContractMatchFieldAction::Waive => {
                                                        PackageReviewMatchFieldAction::Waive
                                                    }
                                                };
                                                Ok(PackageReviewMatchField {
                                                    field: self.nominal(field.field_symbol)?,
                                                    case_component: field.component
                                                        == language_core::PatternComponent::Case,
                                                    action,
                                                })
                                            })
                                            .collect::<Result<Vec<_>, _>>()?;
                                        let guard = pattern
                                            .guard
                                            .map(|guard| {
                                                self.scoped_expression_in(
                                                    guard,
                                                    scope,
                                                    exposure,
                                                    &nested,
                                                    depth + 1,
                                                )
                                                .map(Box::new)
                                            })
                                            .transpose()?;
                                        Ok(PackageReviewMatchPattern::Destructure {
                                            head,
                                            application_type,
                                            fields,
                                            has_rest: pattern.has_rest,
                                            guard,
                                        })
                                    }
                                })
                                .collect::<Result<Vec<_>, _>>()?
                        };
                        let guard = arm
                            .guard
                            .map(|guard| {
                                self.scoped_expression_in(
                                    guard,
                                    scope,
                                    exposure,
                                    &nested,
                                    depth + 1,
                                )
                            })
                            .transpose()?;
                        let value = self.scoped_expression_in(
                            arm.value,
                            scope,
                            exposure,
                            &nested,
                            depth + 1,
                        )?;
                        Ok(PackageReviewMatchArm {
                            patterns,
                            guard,
                            value,
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Expression::Match { subjects, arms }
            }
            ContractExpression::SavedSubject(saved) => {
                if self.typed().contract_value_capture(saved.capture).is_none() {
                    return Err(unavailable("an invalid saved match subject capture"));
                }
                let Some(subject_depth) = match_subjects
                    .iter()
                    .rev()
                    .position(|capture| *capture == saved.capture)
                else {
                    return Err(unavailable("a saved match subject outside its match scope"));
                };
                let subject_depth = u32::try_from(subject_depth)
                    .map_err(|_| unavailable("a saved match subject depth"))?;
                let pattern_head = self.match_pattern_head(saved.pattern_head)?;
                let case_component = saved.component == language_core::PatternComponent::Case;
                if case_component && pattern_head.is_none() {
                    return Err(unavailable(
                        "a case-component saved match subject without a pattern head",
                    ));
                }
                Expression::SavedSubject {
                    depth: subject_depth,
                    case_component,
                    pattern_head,
                }
            }
            ContractExpression::Unsupported => {
                return Err(unavailable("this contract expression form"));
            }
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
