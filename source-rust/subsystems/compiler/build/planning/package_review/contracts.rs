//! Preserve authored predicates with the same binders as the reviewed signature.
//! A field is always looked up on the subject declaration, never by global name.
use super::declarations::unavailable;
use diagnostics::Diagnostic;
use numeric_literals::LandedIntegerType;
use review_evidence::record::{
    PackageReviewCallableContract, PackageReviewContractBinaryOperator as Comparison,
    PackageReviewContractExpression as Expression, PackageReviewContractFact as Fact,
    PackageReviewContractKind, PackageReviewContractOperatorMeaning,
    PackageReviewContractUnaryOperator, PackageReviewNominalIdentity,
};
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::{
    expression::{BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator},
    item::{CapabilityContractKind, DataDefinition, DataMember, Machine, ProofFact, State},
    types::{TypeReferenceHandle, TypeReferenceNode},
};

enum Scope<'a> {
    Data(
        &'a PackageReviewNominalIdentity,
        &'a DataDefinition,
        &'a SourceMap,
    ),
    Callable(&'a State, PackageReviewContractKind),
}

pub(super) fn invariants(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    identity: &PackageReviewNominalIdentity,
    data: &DataDefinition,
) -> Result<Vec<Fact>, Vec<Diagnostic>> {
    let scope = Scope::Data(identity, data, files);
    let mut facts = declarations
        .syntax
        .ast
        .items
        .proof_facts(data.requires_facts)
        .iter()
        .map(|fact| scope.fact(declarations, fact))
        .collect::<Result<Vec<_>, _>>()?;
    facts.sort();
    facts.dedup();
    Ok(facts)
}

pub(super) fn clauses(
    declarations: &PackageDeclarations,
    machine: &Machine,
    state: &State,
    header: &terminal_psi::MachineContract,
) -> Result<Vec<PackageReviewCallableContract>, Vec<Diagnostic>> {
    let items = &declarations.syntax.ast.items;
    let mut clauses = Vec::new();
    for clause in items
        .capability_contracts(machine.contracts)
        .iter()
        .chain(items.capability_contracts(state.contracts))
    {
        let kind = match clause.kind {
            CapabilityContractKind::Requires => PackageReviewContractKind::Requires,
            CapabilityContractKind::Ensures => PackageReviewContractKind::Ensures,
            CapabilityContractKind::Crashes { cause, modality } => {
                // The callable's checked_crash publishes these routes separately.
                // A guarded or guaranteed crash cannot be represented as a may-ceiling.
                if modality != language_core::OperationalModality::May
                    || header.declared_must_crash
                    || clause.binding.is_some()
                    || !clause.facts.is_empty()
                    || !has_unconditional_route(header.declared_crash_routes.as_deref(), cause)
                {
                    return Err(unavailable("the checked crash ceiling"));
                }
                continue;
            }
            CapabilityContractKind::EnsuresForResultCase { .. } => {
                return Err(unavailable("the outcome-specific contract"));
            }
        };
        if clause.binding.is_some() || clause.facts.is_empty() {
            return Err(unavailable("the contract's result binder and facts"));
        }
        let scope = Scope::Callable(state, kind);
        for fact in items.proof_facts(clause.facts) {
            clauses.push(PackageReviewCallableContract {
                kind,
                result_case: None,
                binding: None,
                fact: scope.fact(declarations, fact)?,
            });
        }
    }
    clauses.sort();
    clauses.dedup();
    Ok(clauses)
}

fn has_unconditional_route(
    routes: Option<&[terminal_psi::CrashRouteBucket]>,
    cause: semantic_vocabulary::CrashCause,
) -> bool {
    let Some(routes) = routes else { return false };
    let mut matching = routes.iter().filter(|route| route.cause == cause);
    matches!((matching.next(), matching.next()), (Some(route), None)
        if route.alternatives.as_slice() == [terminal_psi::CrashRouteGuard::Truth])
}

impl Scope<'_> {
    fn fact(
        &self,
        declarations: &PackageDeclarations,
        fact: &ProofFact,
    ) -> Result<Fact, Vec<Diagnostic>> {
        let ProofFact::Expression(handle) = fact else {
            return Err(unavailable("the exact predicate membership"));
        };
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        if let (Scope::Data(_, _, files), ExpressionNode::Call(call)) =
            (self, ast.expressions.expression(*handle))
        {
            return self.predicate_call(declarations, files, *handle, call);
        }
        self.predicate(declarations, *handle, 0)
            .map(Fact::Expression)
    }

    fn predicate(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<Expression, Vec<Diagnostic>> {
        if depth > 64 {
            return Err(unavailable("the complete predicate tree"));
        }
        let syntax = &declarations.syntax;
        let ExpressionNode::Binary(binary) = syntax.ast.expressions.expression(handle) else {
            return Err(unavailable(match self {
                Scope::Data(..) => "a complete public contract-call signature",
                Scope::Callable(..) => "the checked named target of a contract call",
            }));
        };
        if binary.negation
            || syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, handle)
                .is_some()
        {
            return Err(unavailable("the declared comparison operation"));
        }
        let operator = match binary.operator {
            BinaryOperator::And | BinaryOperator::Or => {
                return Ok(Expression::Binary {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    operator: if binary.operator == BinaryOperator::And {
                        Comparison::And
                    } else {
                        Comparison::Or
                    },
                    left: Box::new(self.predicate(declarations, binary.left, depth + 1)?),
                    right: Box::new(self.predicate(declarations, binary.right, depth + 1)?),
                });
            }
            BinaryOperator::Equal => Comparison::Equal,
            BinaryOperator::NotEqual => Comparison::NotEqual,
            BinaryOperator::Less => Comparison::Less,
            BinaryOperator::LessOrEqual => Comparison::LessOrEqual,
            BinaryOperator::Greater => Comparison::Greater,
            BinaryOperator::GreaterOrEqual => Comparison::GreaterOrEqual,
            _ => return Err(unavailable("the predicate operation")),
        };
        let left = self.operand(declarations, binary.left)?;
        let right = self.operand(declarations, binary.right)?;
        if !left.1.compatible(right.1) {
            return Err(unavailable(
                "a comparison whose clause operand types differ",
            ));
        }
        if left.1 == OperandType::Boolean
            && !matches!(operator, Comparison::Equal | Comparison::NotEqual)
        {
            return Err(unavailable("an ordered Boolean comparison"));
        }
        Ok(Expression::Binary {
            meaning: PackageReviewContractOperatorMeaning::Builtin,
            operator,
            left: Box::new(left.0),
            right: Box::new(right.0),
        })
    }

    fn predicate_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Result<Fact, Vec<Diagnostic>> {
        use review_evidence::record::PackageReviewContractCallTarget;
        use syntax_trees::item::{MathematicalDefinitionBody, MathematicalTypeNode};
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("a complete public contract-call signature");
        if call.receiver.is_valid()
            || !call.lifetime_arguments.is_empty()
            || !call.machine_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
        {
            return Err(unavailable("the checked named target of a contract call"));
        }
        let symbol = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, handle)
            .or_else(|| {
                syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, call.callee)
            })
            .ok_or_else(incomplete)?;
        let mut matches = syntax
            .resolved
            .mathematical_definitions
            .iter()
            .filter_map(|&(candidate, definition)| (candidate == symbol).then_some(definition));
        let (Some(definition), None) = (matches.next(), matches.next()) else {
            return Err(incomplete());
        };
        let definition = ast.root_mathematical_definition(definition);
        let file = files
            .file_at(definition.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id) && file.origin.is_toolchain())
            .ok_or_else(incomplete)?;
        if !definition.is_public
            || !definition.type_parameters.is_empty()
            || !matches!(definition.body, MathematicalDefinitionBody::Definition(_))
        {
            return Err(incomplete());
        }
        let MathematicalTypeNode::Ordinary(result) = ast.items.mathematical_type(definition.result)
        else {
            return Err(incomplete());
        };
        if !matches!(
            ast.type_references.type_reference(*result),
            TypeReferenceNode::Generic { .. }
        ) || !syntax.resolved.is_strict_type(&syntax.dense_index, *result)
        {
            return Err(incomplete());
        }
        let parameters = ast.items.mathematical_parameters(definition.parameters);
        let actual = ast.expressions.expression_handles(call.arguments);
        if actual.len() != parameters.len() {
            return Err(incomplete());
        }
        let mut arguments = Vec::with_capacity(actual.len());
        for (&argument, &parameter) in actual.iter().zip(parameters) {
            let parameter = ast.items.mathematical_parameter(parameter);
            let MathematicalTypeNode::Ordinary(reference) =
                ast.items.mathematical_type(parameter.ty)
            else {
                return Err(incomplete());
            };
            let TypeReferenceNode::Named(name) = ast.type_references.type_reference(*reference)
            else {
                return Err(incomplete());
            };
            let (value, carrier) = self.operand(declarations, argument)?;
            let expected = match name.as_str(ast) {
                "address" => OperandType::Address,
                "bool" => OperandType::Boolean,
                "u64" => OperandType::Integer(LandedIntegerType::U64),
                _ => return Err(incomplete()),
            };
            if !carrier.compatible(expected) {
                return Err(unavailable("a predicate whose clause operand types differ"));
            }
            arguments.push(value);
        }
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            definition.name.as_str(ast)
        );
        let identity = super::declarations::nominal_identity_from_parts(
            file,
            &path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )?;
        Ok(Fact::Expression(Expression::Call {
            receiver: None,
            target: PackageReviewContractCallTarget::Nominal(identity),
            static_arguments: Vec::new(),
            evidence_arguments: Vec::new(),
            arguments,
        }))
    }

    fn operand(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
    ) -> Result<(Expression, OperandType), Vec<Diagnostic>> {
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let name = |expression| {
            if let ExpressionNode::Name {
                members,
                application: None,
            } = ast.expressions.expression(expression)
                && let [name] = ast.expressions.identifier_path_members(*members)
            {
                Some(name.as_str(ast))
            } else {
                None
            }
        };
        // Keep the dereference in the review expression. A parameter's
        // reference identity and its current scalar contents are distinct.
        let dereferenced = match ast.expressions.expression(handle) {
            ExpressionNode::Unary(unary)
                if unary.operator == UnaryOperator::Dereference
                    && matches!(self, Scope::Callable(..))
                    && name(unary.operand).is_some() =>
            {
                Some(unary.operand)
            }
            _ => None,
        };
        let member = match ast.expressions.expression(dereferenced.unwrap_or(handle)) {
            ExpressionNode::Integer(value) => {
                let number = value
                    .value_bignum()
                    .ok_or_else(|| unavailable("an exact comparison literal"))?;
                let decimal = number.to_string();
                let carrier = match value.landing() {
                    Some(landing) if landing.landed_type.admits(&number) => {
                        OperandType::Integer(landing.landed_type)
                    }
                    Some(_) => return Err(unavailable("a representable comparison literal")),
                    None => OperandType::Literal(
                        decimal
                            .parse()
                            .map_err(|_| unavailable("a fixed comparison literal"))?,
                    ),
                };
                return Ok((Expression::Integer(decimal), carrier));
            }
            ExpressionNode::Boolean(value) => {
                return Ok((Expression::Boolean(*value), OperandType::Boolean));
            }
            ExpressionNode::Member(member)
                if member.qualifier.is_none()
                    && member.position.is_none()
                    && member.case_variant.is_none() =>
            {
                Some((name(member.receiver), member.member.as_str(ast)))
            }
            ExpressionNode::Name { .. } => None,
            _ => return Err(unavailable("a checked predicate operand")),
        };
        let scalar = |reference: TypeReferenceHandle| {
            let TypeReferenceNode::Named(identifier) =
                ast.type_references.type_reference(reference)
            else {
                return Err(unavailable("a scalar comparison carrier"));
            };
            let carrier = syntax
                .type_reference_type(reference)
                .ok_or_else(|| unavailable("a typed comparison carrier"))?;
            let pool = &syntax.typed.type_pool;
            if identifier.as_str(ast) == "address" && pool.is_integer(carrier) {
                return Ok(OperandType::Address);
            }
            match pool.scalar_name(carrier).as_deref() {
                Some("bool") => Ok(OperandType::Boolean),
                Some(name) => LandedIntegerType::from_name(name)
                    .map(OperandType::Integer)
                    .ok_or_else(|| unavailable("a built-in comparison carrier")),
                None => Err(unavailable("a built-in comparison carrier")),
            }
        };
        match self {
            Scope::Data(identity, data, _) => {
                let field_name = match member {
                    Some((Some("self"), field)) => Some(field),
                    None => name(handle),
                    _ => None,
                }
                .ok_or_else(|| unavailable("the invariant receiver"))?;
                let mut fields =
                    ast.items
                        .data_members(data.members)
                        .iter()
                        .filter_map(|declaration| match declaration {
                            DataMember::Field(field) if field.name.as_str(ast) == field_name => {
                                Some(field)
                            }
                            _ => None,
                        });
                let (Some(field), None) = (fields.next(), fields.next()) else {
                    return Err(unavailable("the invariant field on its exact owner"));
                };
                let mut member = (*identity).clone();
                member.path.push_str("::");
                member.path.push_str(field_name);
                Ok((
                    Expression::Member {
                        receiver: Box::new(Expression::DomainSubject),
                        member,
                        case_variant: None,
                    },
                    scalar(field.type_reference)?,
                ))
            }
            Scope::Callable(state, kind) => {
                if *kind == PackageReviewContractKind::Ensures
                    && name(handle) == Some("result")
                    && state.return_type.is_valid()
                {
                    return Ok((Expression::Result, scalar(state.return_type)?));
                }
                let receiver = match member {
                    Some((receiver, "length")) => receiver,
                    None => name(dereferenced.unwrap_or(handle)),
                    _ => None,
                }
                .ok_or_else(|| unavailable("the parameter of a comparison"))?;
                let mut parameters = ast
                    .items
                    .state_parameters(state.parameters)
                    .iter()
                    .enumerate()
                    .filter_map(|(ordinal, &handle)| {
                        let parameter = ast.items.state_parameter(handle);
                        (parameter.name.as_str(ast) == receiver)
                            .then_some((ordinal, parameter.type_reference))
                    });
                let (Some((position, reference)), None) = (parameters.next(), parameters.next())
                else {
                    return Err(unavailable("one matching comparison parameter"));
                };
                let parameter = Expression::Parameter(
                    position
                        .try_into()
                        .map_err(|_| unavailable("the parameter ordinal"))?,
                );
                if dereferenced.is_some() {
                    let TypeReferenceNode::Reference {
                        access, referee, ..
                    } = ast.type_references.type_reference(reference)
                    else {
                        return Err(unavailable("a reference parameter for dereference"));
                    };
                    if *access == language_core::ReferenceAccess::WriteOnly {
                        return Err(unavailable("a readable comparison parameter"));
                    }
                    return Ok((
                        Expression::Unary {
                            operator: PackageReviewContractUnaryOperator::Dereference,
                            operand: Box::new(parameter),
                        },
                        scalar(*referee)?,
                    ));
                }
                if member.is_none() {
                    return Ok((parameter, scalar(reference)?));
                }
                let collection = match ast.type_references.type_reference(reference) {
                    TypeReferenceNode::Reference { referee, .. } => *referee,
                    _ => reference,
                };
                if !matches!(
                    ast.type_references.type_reference(collection),
                    TypeReferenceNode::FixedArray { .. } | TypeReferenceNode::Slice { .. }
                ) || syntax.type_reference_type(reference).is_none()
                {
                    return Err(unavailable("length on a checked collection"));
                }
                Ok((
                    Expression::CollectionLength {
                        collection: Box::new(parameter),
                    },
                    OperandType::Integer(LandedIntegerType::U64),
                ))
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OperandType {
    Address,
    Integer(LandedIntegerType),
    Literal(i128),
    Boolean,
}

impl OperandType {
    fn compatible(self, other: Self) -> bool {
        match (self, other) {
            (Self::Literal(value), Self::Integer(carrier))
            | (Self::Integer(carrier), Self::Literal(value)) => carrier.admits_i128(value),
            (Self::Literal(left), Self::Literal(right)) => {
                u64::try_from(left).is_ok() && u64::try_from(right).is_ok()
            }
            _ => self == other,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::has_unconditional_route;
    use semantic_vocabulary::CrashCause::{Abort, Trap};
    use terminal_psi::{CrashRouteBucket, CrashRouteGuard};

    #[test]
    fn unguarded_crash_requires_one_matching_checked_route() {
        let route = CrashRouteBucket {
            cause: Trap,
            alternatives: vec![CrashRouteGuard::Truth],
        };
        let checked = Some(std::slice::from_ref(&route));
        assert!(has_unconditional_route(checked, Trap));
        assert!(!has_unconditional_route(checked, Abort));
        assert!(!has_unconditional_route(None, Trap));
        assert!(!has_unconditional_route(
            Some(&[route.clone(), route]),
            Trap
        ));
        assert!(!has_unconditional_route(
            Some(&[CrashRouteBucket {
                cause: Trap,
                alternatives: Vec::new()
            }]),
            Trap,
        ));
    }
}
