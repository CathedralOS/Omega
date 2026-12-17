//! Preserve authored predicates with the same binders as the reviewed signature.
//! A field is always looked up on the subject declaration, never by global name.
use super::declarations::unavailable;
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackageReviewCallableContract, PackageReviewContractBinaryOperator as Comparison,
    PackageReviewContractExpression as Expression, PackageReviewContractFact as Fact,
    PackageReviewContractKind, PackageReviewContractOperatorMeaning, PackageReviewNominalIdentity,
};
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::{
    expression::{BinaryOperator, ExpressionHandle, ExpressionNode},
    item::{CapabilityContractKind, DataDefinition, DataMember, Machine, ProofFact, State},
    types::{TypeReferenceHandle, TypeReferenceNode},
};

enum Scope<'a> {
    Data(
        &'a PackageReviewNominalIdentity,
        &'a DataDefinition,
        &'a SourceMap,
    ),
    Callable(&'a State),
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
) -> Result<Vec<PackageReviewCallableContract>, Vec<Diagnostic>> {
    let items = &declarations.syntax.ast.items;
    let mut clauses = Vec::new();
    let scope = Scope::Callable(state);
    for clause in items
        .capability_contracts(machine.contracts)
        .iter()
        .chain(items.capability_contracts(state.contracts))
    {
        let kind = match clause.kind {
            CapabilityContractKind::Requires => PackageReviewContractKind::Requires,
            CapabilityContractKind::Ensures => PackageReviewContractKind::Ensures,
            _ => return Err(unavailable("the outcome-specific contract")),
        };
        if clause.binding.is_some() || clause.facts.is_empty() {
            return Err(unavailable("the contract's result binder and facts"));
        }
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
        let ExpressionNode::Binary(binary) = ast.expressions.expression(*handle) else {
            return Err(unavailable(match self {
                Scope::Data(..) => "a complete public contract-call signature",
                Scope::Callable(..) => "the checked named target of a contract call",
            }));
        };
        if binary.negation
            || syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, *handle)
                .is_some()
        {
            return Err(unavailable("the declared comparison operation"));
        }
        let operator = match binary.operator {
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
        if left.1 != right.1 {
            return Err(unavailable(
                "a comparison whose clause operand types differ",
            ));
        }
        if left.1 == OperandType::Boolean
            && !matches!(operator, Comparison::Equal | Comparison::NotEqual)
        {
            return Err(unavailable("an ordered Boolean comparison"));
        }
        Ok(Fact::Expression(Expression::Binary {
            meaning: PackageReviewContractOperatorMeaning::Builtin,
            operator,
            left: Box::new(left.0),
            right: Box::new(right.0),
        }))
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
        let TypeReferenceNode::Generic { base_name, .. } =
            ast.type_references.type_reference(*result)
        else {
            return Err(incomplete());
        };
        if base_name.as_str(ast).rsplit("::").next() != Some("Strict") {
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
            if !matches!(
                (carrier, name.as_str(ast)),
                (OperandType::Address, "address")
                    | (OperandType::Boolean, "bool")
                    | (OperandType::Count, "u64")
            ) {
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
        let member = match ast.expressions.expression(handle) {
            ExpressionNode::Integer(value) => {
                let value = value
                    .value_bignum()
                    .and_then(|number| number.to_string().parse::<u64>().ok())
                    .ok_or_else(|| unavailable("an unsigned comparison literal"))?;
                return Ok((Expression::Integer(value.to_string()), OperandType::Count));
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
            if syntax.type_reference_type(reference).is_none() {
                return Err(unavailable("a typed comparison carrier"));
            }
            match identifier.as_str(ast) {
                "u64" => Ok(OperandType::Count),
                "address" => Ok(OperandType::Address),
                "bool" => Ok(OperandType::Boolean),
                _ => Err(unavailable("a built-in comparison carrier")),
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
            Scope::Callable(state) => {
                let receiver = match member {
                    Some((receiver, "length")) => receiver,
                    None => name(handle),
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
                if member.is_none() {
                    return Ok((parameter, scalar(reference)?));
                }
                if !matches!(
                    ast.type_references.type_reference(reference),
                    TypeReferenceNode::FixedArray { .. } | TypeReferenceNode::Slice { .. }
                ) || syntax.type_reference_type(reference).is_none()
                {
                    return Err(unavailable("length on a checked collection"));
                }
                Ok((
                    Expression::CollectionLength {
                        collection: Box::new(parameter),
                    },
                    OperandType::Count,
                ))
            }
        }
    }
}

#[derive(PartialEq, Eq)]
enum OperandType {
    Address,
    Count,
    Boolean,
}
