// Operand, place, comparison, and domain-removal projection for reviewed package contracts.
// Mirrors `source/subsystems/compiler/build/planning/package-review/declaration-review/contract_operands.omg`.
use super::*;

impl<'a> Scope<'a> {
    pub(super) fn place_expression(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
    ) -> Result<(Expression, TypeReferenceHandle), Vec<Diagnostic>> {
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
        let mut root = handle;
        let mut fields = Vec::new();
        while let ExpressionNode::Member(field_handle) = ast.expressions.expression(root) {
            let field = ast.expressions.member(*field_handle);
            if fields.len() >= 64
                || field.qualifier.is_some()
                || field.position.is_some()
                || field.case_variant.is_some()
            {
                return Err(unavailable("a direct field path in a comparison"));
            }
            fields.push(field.member.as_str(ast));
            root = field.receiver;
        }
        let receiver = name(root).ok_or_else(|| unavailable("a checked predicate operand"))?;
        match self.kind {
            ScopeKind::Data(identity, data, _, files) => {
                let first_field = if receiver == "self" {
                    fields
                        .pop()
                        .ok_or_else(|| unavailable("the invariant receiver"))?
                } else {
                    receiver
                };
                let active_case = self.active_case_for(&Expression::DomainSubject);
                let mut matching = ast
                    .items
                    .data_members(data.members)
                    .iter()
                    .flat_map(|declaration| {
                        let (case, members) = match declaration {
                            DataMember::Field(field) => (None, std::slice::from_ref(field)),
                            DataMember::Variant(variant) => {
                                let name = variant.name.as_str(ast);
                                if let Some(expected) = active_case {
                                    let mut variant_identity = identity.clone();
                                    variant_identity.path.push_str("::");
                                    variant_identity.path.push_str(name);
                                    if variant_identity != *expected {
                                        (None, &[][..])
                                    } else {
                                        (Some(name), ast.items.data_payload_fields(variant.payload))
                                    }
                                } else {
                                    (Some(name), ast.items.data_payload_fields(variant.payload))
                                }
                            }
                            DataMember::Retired(_) => (None, &[][..]),
                        };
                        members.iter().map(move |field| (case, field))
                    })
                    .filter(|(_, field)| field.name.as_str(ast) == first_field);
                let (Some((case, field)), None) = (matching.next(), matching.next()) else {
                    return Err(unavailable("the invariant field on its exact owner"));
                };
                let case_variant = case.map(|name| {
                    let mut variant = identity.clone();
                    variant.path.push_str("::");
                    variant.path.push_str(name);
                    variant
                });
                let mut member = case_variant.as_ref().unwrap_or(identity).clone();
                member.path.push_str("::");
                member.path.push_str(first_field);
                let mut current = Expression::Member {
                    receiver: Box::new(Expression::DomainSubject),
                    member,
                    case_variant,
                };
                let mut reference = field.type_reference;
                while let Some(next_field) = fields.pop() {
                    let (field_identity, case_variant, child) = comparison_field(
                        declarations,
                        files,
                        reference,
                        next_field,
                        self.active_case_for(&current),
                    )?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, reference))
            }
            ScopeKind::Domain(domain, files) => {
                if receiver != "self" {
                    return Err(unavailable("the domain predicate receiver"));
                }
                let mut current = Expression::DomainSubject;
                let mut reference = domain.target_type;
                while let Some(next_field) = fields.pop() {
                    let (field_identity, case_variant, child) = comparison_field(
                        declarations,
                        files,
                        reference,
                        next_field,
                        self.active_case_for(&current),
                    )?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, reference))
            }
            ScopeKind::Callable(state, kind, files, _, _, _, _arm_bindings, _) => {
                let (mut current, mut reference) =
                    comparison_binding(declarations, state, kind, receiver)?;
                while let Some(next_field) = fields.pop() {
                    if syntax.type_reference_type(reference).is_none() {
                        return Err(unavailable("a checked field receiver"));
                    }
                    let mut owner = reference;
                    for _ in 0..8 {
                        match ast.type_references.type_reference(owner) {
                            TypeReferenceNode::Constrained { base_type, .. } => {
                                owner = *base_type;
                            }
                            TypeReferenceNode::Reference {
                                referee, access, ..
                            } => {
                                if *access == language_core::ReferenceAccess::WriteOnly {
                                    return Err(unavailable("a readable field receiver"));
                                }
                                owner = *referee;
                            }
                            TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => break,
                        }
                    }
                    let (field_identity, case_variant, child) = comparison_field(
                        declarations,
                        files,
                        owner,
                        next_field,
                        self.active_case_for(&current),
                    )?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, reference))
            }
            ScopeKind::MathematicalDefinition(definition, _, files) => {
                let (mut current, mut reference) =
                    mathematical_binding(declarations, definition, receiver)?;
                while let Some(next_field) = fields.pop() {
                    if syntax.type_reference_type(reference).is_none() {
                        return Err(unavailable("a checked field receiver"));
                    }
                    let (field_identity, case_variant, child) = comparison_field(
                        declarations,
                        files,
                        reference,
                        next_field,
                        self.active_case_for(&current),
                    )?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, reference))
            }
        }
    }

    pub(super) fn arithmetic_operand(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<(Expression, OperandType), Vec<Diagnostic>> {
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        if depth > 64 {
            return Err(unavailable("the complete predicate tree"));
        }
        match ast.expressions.expression(handle) {
            ExpressionNode::Name { .. } if declarations.is_address_bound(handle) => Ok((
                Expression::BuiltinTypeMember(symbols::BuiltinTypeMember::AddressBound),
                OperandType::MathematicalInteger,
            )),
            ExpressionNode::Call(call)
                if declarations.is_integer_embed(handle) || declarations.is_old(handle) =>
            {
                let [argument] = ast.expressions.expression_handles(call.arguments) else {
                    return Err(unavailable("the unary proof intrinsic operand"));
                };
                if call.receiver.is_valid()
                    || !call.lifetime_arguments.is_empty()
                    || !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(unavailable("the unary proof intrinsic signature"));
                }
                let (value, carrier) =
                    self.arithmetic_operand(declarations, *argument, depth + 1)?;
                let (builtin, result_type) = if declarations.is_old(handle) {
                    (symbols::BuiltinFunction::ContentOld, carrier)
                } else {
                    if !matches!(carrier, OperandType::Integer(_) | OperandType::Address) {
                        return Err(unavailable("a checked integer to embed"));
                    }
                    (
                        symbols::BuiltinFunction::IntegerEmbed,
                        OperandType::MathematicalInteger,
                    )
                };
                Ok((Expression::Call {
                    receiver: None,
                    target: review_evidence::record::PackageReviewContractCallTarget::BuiltinFunction(
                        builtin,
                    ),
                    static_arguments: Vec::new(),
                    evidence_arguments: Vec::new(),
                    arguments: vec![value],
                }, result_type))
            }
            ExpressionNode::Binary(binary) => {
                if binary.negation
                    || binary.policy != numerics::arithmetic::ArithmeticDomain::Exact
                    || syntax
                        .resolved
                        .call_route_for_expression(&syntax.dense_index, handle)
                        .is_some()
                {
                    return Err(unavailable("the checked arithmetic operator"));
                }
                let (operator, bitwise_only) = match binary.operator {
                    BinaryOperator::Add => (Comparison::Add, false),
                    BinaryOperator::Subtract => (Comparison::Subtract, false),
                    BinaryOperator::Multiply => (Comparison::Multiply, false),
                    BinaryOperator::Divide => (Comparison::Divide, false),
                    BinaryOperator::Modulo => (Comparison::Modulo, false),
                    BinaryOperator::BitwiseAnd => (Comparison::BitwiseAnd, true),
                    BinaryOperator::BitwiseOr => (Comparison::BitwiseOr, true),
                    BinaryOperator::BitwiseXor => (Comparison::BitwiseXor, true),
                    BinaryOperator::ShiftLeft => (Comparison::ShiftLeft, true),
                    BinaryOperator::ShiftRight => (Comparison::ShiftRight, true),
                    BinaryOperator::And
                    | BinaryOperator::Equal
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Or => return Err(unavailable("a checked predicate operand")),
                };
                let (left, left_type) =
                    self.arithmetic_operand(declarations, binary.left, depth + 1)?;
                let (right, right_type) =
                    self.arithmetic_operand(declarations, binary.right, depth + 1)?;
                let carrier = left_type
                    .arithmetic_result(right_type)
                    .filter(|carrier| !bitwise_only || matches!(carrier, OperandType::Integer(_)))
                    .ok_or_else(|| unavailable("the checked arithmetic carrier"))?;
                Ok((
                    Expression::Binary {
                        meaning: PackageReviewContractOperatorMeaning::Builtin,
                        operator,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    carrier,
                ))
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::BitwiseNot => {
                let (value, carrier) =
                    self.arithmetic_operand(declarations, unary.operand, depth + 1)?;
                if !matches!(carrier, OperandType::Integer(_)) {
                    return Err(unavailable("the checked bitwise operand"));
                }
                Ok((
                    Expression::Unary {
                        operator: PackageReviewContractUnaryOperator::BitwiseNot,
                        operand: Box::new(value),
                    },
                    carrier,
                ))
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => self.operand(declarations, handle),
        }
    }

    pub(super) fn operand(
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
        if matches!(
            ast.expressions.expression(handle),
            ExpressionNode::Membership(_)
        ) {
            let expr = self.predicate(declarations, handle, 0)?;
            return Ok((expr, OperandType::Boolean));
        }
        if let ExpressionNode::Call(call) = ast.expressions.expression(handle) {
            return self.machine_value_call(
                declarations,
                self.files(),
                self.public_owner().is_some(),
                handle,
                call,
                0,
            );
        }
        if let ExpressionNode::Indexed(indexed) = ast.expressions.expression(handle) {
            if syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, handle)
                .is_some()
            {
                return Err(unavailable("a checked predicate operand"));
            }
            let (collection_expr, mut collection_ref) =
                self.place_expression(declarations, indexed.collection)?;
            loop {
                match ast.type_references.type_reference(collection_ref) {
                    TypeReferenceNode::Reference {
                        referee, access, ..
                    } => {
                        if *access == language_core::ReferenceAccess::WriteOnly {
                            return Err(unavailable("a readable field receiver"));
                        }
                        collection_ref = *referee;
                    }
                    TypeReferenceNode::Constrained { base_type, .. } => {
                        collection_ref = *base_type;
                    }
                    TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => break,
                }
            }
            let element_type = match ast.type_references.type_reference(collection_ref) {
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => *element_type,
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => {
                    return Err(unavailable("a checked predicate operand"));
                }
            };
            let element_carrier = comparison_scalar(declarations, element_type)?;
            let (index_expression, index_carrier) =
                self.arithmetic_operand(declarations, indexed.index, 0)?;
            if !matches!(
                index_carrier,
                OperandType::Integer(_) | OperandType::Literal(_)
            ) {
                return Err(unavailable("a checked predicate operand"));
            }
            return Ok((
                Expression::Indexed {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    collection: Box::new(collection_expr),
                    index: Box::new(index_expression),
                },
                element_carrier,
            ));
        }
        if let ExpressionNode::Cast(cast_handle) = ast.expressions.expression(handle) {
            let cast = ast.expressions.cast(*cast_handle);
            use language_core::cast_form::{CastEntryKind, CastForm};
            if matches!(cast.form, CastForm::Entry(entry) if entry.kind == CastEntryKind::Remove)
                && let ScopeKind::Callable(state, kind, files, public_owner, _, _, _, _) = self.kind
                && let Some(subject) = name(cast.value)
            {
                let (value, reference) = comparison_binding(declarations, state, kind, subject)?;
                return domain_removal(
                    declarations,
                    files,
                    public_owner,
                    handle,
                    cast,
                    value,
                    reference,
                );
            }
            if cast.form == CastForm::Value
                && cast.semantic_domain.is_empty()
                && cast.semantic_domain_arguments.is_empty()
                && cast.target_type.is_valid()
            {
                use review_evidence::record::{
                    PackageReviewArithmeticDomain, PackageReviewCastForm, PackageReviewTypeIdentity,
                };
                let (value_expression, value_carrier) =
                    self.arithmetic_operand(declarations, cast.value, 0)?;
                let target_carrier = comparison_scalar(declarations, cast.target_type)?;
                let is_numeric = |carrier: OperandType| {
                    matches!(
                        carrier,
                        OperandType::Integer(_) | OperandType::Literal(_) | OperandType::Float(_)
                    )
                };
                let is_address_integer_cast = matches!(
                    (value_carrier, target_carrier),
                    (
                        OperandType::Address,
                        OperandType::Integer(_) | OperandType::Literal(_) | OperandType::Address
                    ) | (
                        OperandType::Integer(_) | OperandType::Literal(_),
                        OperandType::Address
                    )
                );
                if (!is_numeric(value_carrier) || !is_numeric(target_carrier))
                    && !is_address_integer_cast
                {
                    return Err(unavailable("a checked predicate operand"));
                }
                let canonical = super::super::callables::declared_type(
                    declarations,
                    self.files(),
                    cast.target_type,
                    self.public_owner(),
                )?;
                let arithmetic_domain = match cast.domain {
                    numerics::arithmetic::ArithmeticDomain::Exact => {
                        PackageReviewArithmeticDomain::Exact
                    }
                    numerics::arithmetic::ArithmeticDomain::Wrapping => {
                        PackageReviewArithmeticDomain::Wrapping
                    }
                    numerics::arithmetic::ArithmeticDomain::Saturating => {
                        PackageReviewArithmeticDomain::Saturating
                    }
                    numerics::arithmetic::ArithmeticDomain::Trapping => {
                        PackageReviewArithmeticDomain::Trapping
                    }
                };
                return Ok((
                    Expression::Cast {
                        value: Box::new(value_expression),
                        target: PackageReviewTypeIdentity { canonical },
                        arithmetic_domain,
                        semantic_domain: None,
                        semantic_domain_arguments: Vec::new(),
                        form: PackageReviewCastForm::Value,
                    },
                    target_carrier,
                ));
            }
            return Err(unavailable("a checked predicate operand"));
        }
        // Keep the dereference in the review expression. A parameter's
        // reference identity and its current scalar contents are distinct.
        let dereferenced = match ast.expressions.expression(handle) {
            ExpressionNode::Unary(unary)
                if unary.operator == UnaryOperator::Dereference
                    && matches!(self.kind, ScopeKind::Callable(..))
                    && name(unary.operand).is_some() =>
            {
                Some(unary.operand)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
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
            ExpressionNode::Member(member_handle)
                if {
                    let member = ast.expressions.member(*member_handle);
                    member.qualifier.is_none()
                        && member.position.is_none()
                        && member.case_variant.is_none()
                } =>
            {
                let member = ast.expressions.member(*member_handle);
                Some((name(member.receiver), member.member.as_str(ast)))
            }
            ExpressionNode::Indexed(indexed)
                if dereferenced.is_none() && matches!(self.kind, ScopeKind::Callable(..)) =>
            {
                let ScopeKind::Callable(state, kind, files, _, _, _, _, _) = self.kind else {
                    unreachable!();
                };
                let (collection, collection_ref) = callable_place(
                    declarations,
                    state,
                    kind,
                    files,
                    self.case_guards,
                    indexed.collection,
                )?;
                let target = match ast.type_references.type_reference(collection_ref) {
                    TypeReferenceNode::Reference {
                        referee, access, ..
                    } => {
                        if *access == language_core::ReferenceAccess::WriteOnly {
                            return Err(unavailable("a readable indexed collection"));
                        }
                        *referee
                    }
                    TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => collection_ref,
                };
                let element_type = match ast.type_references.type_reference(target) {
                    TypeReferenceNode::FixedArray { element_type, .. }
                    | TypeReferenceNode::Slice { element_type } => *element_type,
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => {
                        return Err(unavailable("an indexed collection element type"));
                    }
                };
                let (index_expression, index_carrier) =
                    self.arithmetic_operand(declarations, indexed.index, 0)?;
                if !matches!(
                    index_carrier,
                    OperandType::Integer(_) | OperandType::Literal(_)
                ) {
                    return Err(unavailable("an integer collection index"));
                }
                return Ok((
                    Expression::Indexed {
                        meaning: PackageReviewContractOperatorMeaning::Builtin,
                        collection: Box::new(collection),
                        index: Box::new(index_expression),
                    },
                    comparison_scalar(declarations, element_type)?,
                ));
            }
            ExpressionNode::Name { .. } => None,
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {
                return Err(unavailable("a checked predicate operand"));
            }
        };
        match self.kind {
            ScopeKind::Data(_, data, _, files) => {
                if member.is_none() && dereferenced.is_none() {
                    if let Some(constant) =
                        constant_operand(declarations, files, self.public_owner(), handle)?
                    {
                        return Ok(constant);
                    }
                    if let Some(receiver) = name(handle)
                        && let Some((ordinal, type_reference)) =
                            ast.items
                                .type_parameters(data.type_parameters)
                                .iter()
                                .enumerate()
                                .find_map(|(ordinal, parameter)| {
                                    (parameter.name.as_str(ast) == receiver)
                                        .then_some((ordinal, &parameter.kind))
                                })
                                .and_then(|(ordinal, kind)| match kind {
                                    syntax_trees::item::TypeParameterKind::Const {
                                        type_reference,
                                    }
                                    | syntax_trees::item::TypeParameterKind::Value {
                                        type_reference,
                                    } => Some((ordinal, *type_reference)),
                                    syntax_trees::item::TypeParameterKind::Type
                                    | syntax_trees::item::TypeParameterKind::Implementation
                                    | syntax_trees::item::TypeParameterKind::Proof { .. }
                                    | syntax_trees::item::TypeParameterKind::Machine { .. }
                                    | syntax_trees::item::TypeParameterKind::Proposition {
                                        ..
                                    }
                                    | syntax_trees::item::TypeParameterKind::SomeType => None,
                                })
                    {
                        return Ok((
                            Expression::GenericBinder(ordinal as u32),
                            comparison_scalar(declarations, type_reference)?,
                        ));
                    }
                }
                let (expression, reference) = self.place_expression(declarations, handle)?;
                Ok((expression, comparison_scalar(declarations, reference)?))
            }
            ScopeKind::MathematicalDefinition(definition, owner, files) => {
                let mut root = handle;
                let mut fields = Vec::new();
                while let ExpressionNode::Member(field_handle) = ast.expressions.expression(root) {
                    let field = ast.expressions.member(*field_handle);
                    if fields.len() >= 64
                        || field.qualifier.is_some()
                        || field.position.is_some()
                        || field.case_variant.is_some()
                    {
                        return Err(unavailable("a direct field path in a comparison"));
                    }
                    fields.push(field.member.as_str(ast));
                    root = field.receiver;
                }
                if fields.is_empty()
                    && let Some(constant) =
                        constant_operand(declarations, files, Some(owner), root)?
                {
                    return Ok(constant);
                }
                let receiver = name(root)
                    .ok_or_else(|| unavailable("a complete public mathematical definition"))?;
                let (mut current, mut reference) =
                    mathematical_binding(declarations, definition, receiver)?;
                while let Some(next_field) = fields.pop() {
                    if syntax.type_reference_type(reference).is_none() {
                        return Err(unavailable("a checked field receiver"));
                    }
                    let (field_identity, case_variant, child) = comparison_field(
                        declarations,
                        files,
                        reference,
                        next_field,
                        self.active_case_for(&current),
                    )?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, comparison_scalar(declarations, reference)?))
            }
            ScopeKind::Domain(domain, files) => {
                if member.is_none()
                    && dereferenced.is_none()
                    && let Some(constant) = constant_operand(
                        declarations,
                        files,
                        Some(domain.name.as_str(ast)),
                        handle,
                    )?
                {
                    return Ok(constant);
                }
                match member {
                    None if name(handle) == Some("self") => Ok((
                        Expression::DomainSubject,
                        comparison_scalar(declarations, domain.target_type)?,
                    )),
                    Some((Some("self"), field_name)) => {
                        let (field_identity, case_variant, field_type) = comparison_field(
                            declarations,
                            files,
                            domain.target_type,
                            field_name,
                            self.active_case_for(&Expression::DomainSubject),
                        )?;
                        Ok((
                            Expression::Member {
                                receiver: Box::new(Expression::DomainSubject),
                                member: field_identity,
                                case_variant,
                            },
                            comparison_scalar(declarations, field_type)?,
                        ))
                    }
                    _ => Err(unavailable("the domain predicate receiver")),
                }
            }
            ScopeKind::Callable(
                state,
                kind,
                files,
                public_owner,
                owner_parameters,
                type_parameters,
                arm_bindings,
                owner_trait_arguments,
            ) => {
                let mut root = dereferenced.unwrap_or(handle);
                let mut fields = Vec::new();
                while let ExpressionNode::Member(field_handle) = ast.expressions.expression(root) {
                    let field = ast.expressions.member(*field_handle);
                    if fields.len() >= 64
                        || field.qualifier.is_some()
                        || field.position.is_some()
                        || field.case_variant.is_some()
                    {
                        return Err(unavailable("a direct field path in a comparison"));
                    }
                    fields.push(field.member.as_str(ast));
                    root = field.receiver;
                }
                if fields.is_empty()
                    && dereferenced.is_none()
                    && let Some(constant) =
                        constant_operand(declarations, files, public_owner, root)?
                {
                    return Ok(constant);
                }
                let (mut parameter, mut reference) = if let ExpressionNode::SavedSubject(saved) =
                    ast.expressions.expression(root)
                {
                    let binding = arm_bindings
                        .iter()
                        .rev()
                        .find(|binding| binding.capture == saved.capture)
                        .ok_or_else(|| unavailable("a bound match subject in a comparison"))?;
                    let first_field = fields
                        .pop()
                        .ok_or_else(|| unavailable("a bound match payload field"))?;
                    let payload_field = ast
                        .items
                        .data_payload_fields(binding.payload)
                        .iter()
                        .find(|field| field.name.as_str(ast) == first_field)
                        .ok_or_else(|| unavailable("a bound match payload field"))?;
                    let mut field_identity = binding.case_identity.clone();
                    field_identity.path.push_str("::");
                    field_identity.path.push_str(first_field);
                    (
                        Expression::Member {
                            receiver: Box::new(Expression::SavedSubject {
                                depth: binding.depth,
                                case_component: saved.component
                                    == language_core::PatternComponent::Fields,
                                pattern_head: Some(binding.case_identity.clone()),
                            }),
                            member: field_identity,
                            case_variant: Some(binding.case_identity.clone()),
                        },
                        payload_field.type_reference,
                    )
                } else {
                    if dereferenced.is_none()
                        && let ExpressionNode::Indexed(indexed) = ast.expressions.expression(root)
                    {
                        if syntax
                            .resolved
                            .call_route_for_expression(&syntax.dense_index, root)
                            .is_some()
                        {
                            return Err(unavailable("a checked predicate operand"));
                        }
                        let (collection_expr, mut collection_ref) =
                            self.place_expression(declarations, indexed.collection)?;
                        for _ in 0..8 {
                            match ast.type_references.type_reference(collection_ref) {
                                TypeReferenceNode::Constrained { base_type, .. } => {
                                    collection_ref = *base_type;
                                }
                                TypeReferenceNode::Reference {
                                    referee, access, ..
                                } if *access != language_core::ReferenceAccess::WriteOnly => {
                                    collection_ref = *referee;
                                }
                                TypeReferenceNode::Reference { .. }
                                | TypeReferenceNode::FixedArray { .. }
                                | TypeReferenceNode::Slice { .. }
                                | TypeReferenceNode::Generic { .. }
                                | TypeReferenceNode::StaticSelection(_)
                                | TypeReferenceNode::ConstructorCarrier(_)
                                | TypeReferenceNode::Callable { .. }
                                | TypeReferenceNode::ConstExpression(_)
                                | TypeReferenceNode::Named(_)
                                | TypeReferenceNode::SomeOpening(_)
                                | TypeReferenceNode::Unit => break,
                            }
                        }
                        let element_type = match ast.type_references.type_reference(collection_ref)
                        {
                            TypeReferenceNode::FixedArray { element_type, .. }
                            | TypeReferenceNode::Slice { element_type } => *element_type,
                            TypeReferenceNode::Reference { .. }
                            | TypeReferenceNode::Constrained { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => {
                                return Err(unavailable("a checked predicate operand"));
                            }
                        };
                        let (index_expression, index_carrier) =
                            self.arithmetic_operand(declarations, indexed.index, 0)?;
                        if !matches!(
                            index_carrier,
                            OperandType::Integer(_) | OperandType::Literal(_)
                        ) {
                            return Err(unavailable("a checked predicate operand"));
                        }
                        (
                            Expression::Indexed {
                                meaning: PackageReviewContractOperatorMeaning::Builtin,
                                collection: Box::new(collection_expr),
                                index: Box::new(index_expression),
                            },
                            element_type,
                        )
                    } else {
                        let receiver = name(root)
                            .ok_or_else(|| unavailable("the parameter of a comparison"))?;
                        if fields.is_empty()
                            && dereferenced.is_none()
                            && let Some((ordinal, type_reference)) = owner_parameters
                                .iter()
                                .chain(type_parameters.iter())
                                .enumerate()
                                .find_map(|(ordinal, parameter)| {
                                    (parameter.name.as_str(ast) == receiver)
                                        .then_some((ordinal, &parameter.kind))
                                })
                                .and_then(|(ordinal, kind)| match kind {
                                    syntax_trees::item::TypeParameterKind::Const {
                                        type_reference,
                                    }
                                    | syntax_trees::item::TypeParameterKind::Value {
                                        type_reference,
                                    } => Some((ordinal, *type_reference)),
                                    syntax_trees::item::TypeParameterKind::Type
                                    | syntax_trees::item::TypeParameterKind::Implementation
                                    | syntax_trees::item::TypeParameterKind::Proof { .. }
                                    | syntax_trees::item::TypeParameterKind::Machine { .. }
                                    | syntax_trees::item::TypeParameterKind::Proposition {
                                        ..
                                    }
                                    | syntax_trees::item::TypeParameterKind::SomeType => None,
                                })
                        {
                            if ordinal < owner_parameters.len() && !owner_trait_arguments.is_empty()
                            {
                                let Some(&arg_ref) = owner_trait_arguments.get(ordinal) else {
                                    return Err(unavailable(
                                        "a concrete owner const argument for inherited requirement",
                                    ));
                                };
                                let syntax_trees::types::TypeReferenceNode::ConstExpression(
                                    expr_handle,
                                ) = ast.type_references.type_reference(arg_ref)
                                else {
                                    return Err(unavailable(
                                        "a concrete owner const argument for inherited requirement",
                                    ));
                                };
                                let witness_scope = Scope::new(ScopeKind::Callable(
                                    state,
                                    kind,
                                    files,
                                    public_owner,
                                    &[],
                                    &[],
                                    &[],
                                    &[],
                                ));
                                let (expr, _carrier) = witness_scope.arithmetic_operand(
                                    declarations,
                                    *expr_handle,
                                    0,
                                )?;
                                return Ok((
                                    expr,
                                    comparison_scalar(declarations, type_reference)?,
                                ));
                            }
                            return Ok((
                                Expression::GenericBinder(ordinal as u32),
                                comparison_scalar(declarations, type_reference)?,
                            ));
                        }
                        comparison_binding(declarations, state, kind, receiver)?
                    }
                };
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
                        comparison_scalar(declarations, *referee)?,
                    ));
                }
                while let Some(field) = fields.pop() {
                    if syntax.type_reference_type(reference).is_none() {
                        return Err(unavailable("a checked field receiver"));
                    }
                    let mut owner = reference;
                    for _ in 0..8 {
                        match ast.type_references.type_reference(owner) {
                            TypeReferenceNode::Constrained { base_type, .. } => {
                                owner = *base_type;
                            }
                            TypeReferenceNode::Reference {
                                referee, access, ..
                            } => {
                                if *access == language_core::ReferenceAccess::WriteOnly {
                                    return Err(unavailable("a readable field receiver"));
                                }
                                owner = *referee;
                            }
                            TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => break,
                        }
                    }
                    if field == "length"
                        && fields.is_empty()
                        && matches!(
                            ast.type_references.type_reference(owner),
                            TypeReferenceNode::FixedArray { .. } | TypeReferenceNode::Slice { .. }
                        )
                    {
                        return Ok((
                            Expression::CollectionLength {
                                collection: Box::new(parameter),
                            },
                            OperandType::Integer(LandedIntegerType::U64),
                        ));
                    }
                    let (identity, case_variant, child) = comparison_field(
                        declarations,
                        files,
                        owner,
                        field,
                        self.active_case_for(&parameter),
                    )?;
                    parameter = Expression::Member {
                        receiver: Box::new(parameter),
                        member: identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((parameter, comparison_scalar(declarations, reference)?))
            }
        }
    }
}

pub(super) fn callable_place(
    declarations: &PackageDeclarations,
    state: &State,
    kind: PackageReviewContractKind,
    files: &SourceMap,
    case_guards: &[CaseGuard],
    handle: ExpressionHandle,
) -> Result<(Expression, TypeReferenceHandle), Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let mut root = handle;
    let mut fields = Vec::new();
    while let ExpressionNode::Member(field_handle) = ast.expressions.expression(root) {
        let field = ast.expressions.member(*field_handle);
        if fields.len() >= 64
            || field.qualifier.is_some()
            || field.position.is_some()
            || field.case_variant.is_some()
        {
            return Err(unavailable("a direct field path in a comparison"));
        }
        fields.push(field.member.as_str(ast));
        root = field.receiver;
    }
    let ExpressionNode::Name {
        members,
        application: None,
    } = ast.expressions.expression(root)
    else {
        return Err(unavailable("the parameter of a comparison"));
    };
    let [receiver] = ast.expressions.identifier_path_members(*members) else {
        return Err(unavailable("the parameter of a comparison"));
    };
    let (mut expression, mut reference) =
        comparison_binding(declarations, state, kind, receiver.as_str(ast))?;
    while let Some(field) = fields.pop() {
        let owner = match ast.type_references.type_reference(reference) {
            TypeReferenceNode::Reference {
                referee, access, ..
            } => {
                if *access == language_core::ReferenceAccess::WriteOnly {
                    return Err(unavailable("a readable field receiver"));
                }
                *referee
            }
            TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => reference,
        };
        let active_case = case_guards
            .iter()
            .rev()
            .find_map(|guard| (guard.subject == expression).then_some(&guard.case));
        let (identity, case_variant, child) =
            comparison_field(declarations, files, owner, field, active_case)?;
        expression = Expression::Member {
            receiver: Box::new(expression),
            member: identity,
            case_variant,
        };
        reference = child;
    }
    Ok((expression, reference))
}

pub(super) fn constant_operand(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    public_owner: Option<&str>,
    handle: ExpressionHandle,
) -> Result<Option<(Expression, OperandType)>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let Some(symbol) = syntax
        .resolved
        .expression_symbol(&syntax.dense_index, handle)
    else {
        return Ok(None);
    };
    let mut matches = ast
        .root_item_handles()
        .iter()
        .copied()
        .filter(|&item| syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol));
    let (Some(item_handle), None) = (matches.next(), matches.next()) else {
        return Ok(None);
    };
    let syntax_trees::item::Item::Const(definition) = ast.root_item(item_handle) else {
        return Ok(None);
    };
    let _file = files
        .file_at(definition.declaration.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(|| unavailable("a checked constant declaration"))?;
    let carrier = comparison_scalar(declarations, definition.type_reference)?;
    if let OperandType::Float(format) = carrier {
        use numeric_literals::FloatFormat;
        use review_evidence::record::PackageReviewFloatLiteral;
        let ExpressionNode::Float(spelling) = ast.expressions.expression(definition.value()) else {
            return Err(unavailable("the evaluated constant in a predicate"));
        };
        let literal = spelling
            .literal(ast)
            .ok_or_else(|| unavailable("the floating constant literal"))?;
        let value = match format {
            FloatFormat::F32 => PackageReviewFloatLiteral::F32(literal.f32_bits()),
            FloatFormat::F64 => PackageReviewFloatLiteral::F64(literal.value_f64().to_bits()),
        };
        return Ok(Some((Expression::Float(value), carrier)));
    }
    let canonical = super::super::callables::declared_type(
        declarations,
        files,
        definition.type_reference,
        public_owner,
    )?;
    let meaning = match (ast.expressions.expression(definition.value()), carrier) {
        (ExpressionNode::Integer(literal), OperandType::Integer(landed)) => {
            let number = literal
                .value_bignum()
                .ok_or_else(|| unavailable("an exact constant literal"))?;
            if !landed.admits(&number) {
                return Err(unavailable("a representable constant literal"));
            }
            PackageReviewConstMeaning::Evaluated(number.to_string())
        }
        (ExpressionNode::Boolean(value), OperandType::Boolean) => {
            PackageReviewConstMeaning::Evaluated(value.to_string())
        }
        (_, OperandType::Integer(_)) => {
            if let Some(number) = super::super::extent::evaluate_exact_integer_constant(
                declarations,
                files,
                public_owner,
                definition.value(),
                0,
            ) {
                if !super::super::extent::fixed_integer_admits_i128(&canonical, number) {
                    return Err(unavailable("a representable constant literal"));
                }
                PackageReviewConstMeaning::Evaluated(number.to_string())
            } else {
                let owner_path = public_owner.unwrap_or("");
                let expression = super::super::extent::target_dependent_const_expression(
                    declarations,
                    files,
                    owner_path,
                    definition.value(),
                    0,
                )
                .map_err(|_| unavailable("the evaluated constant in a predicate"))?;
                PackageReviewConstMeaning::TargetDependent(expression)
            }
        }
        _ => {
            let owner_path = public_owner.unwrap_or("");
            let expression = super::super::extent::target_dependent_const_expression(
                declarations,
                files,
                owner_path,
                definition.value(),
                0,
            )
            .map_err(|_| unavailable("the evaluated constant in a predicate"))?;
            PackageReviewConstMeaning::TargetDependent(expression)
        }
    };
    Ok(Some((
        Expression::Constant {
            declared_type: PackageReviewTypeIdentity { canonical },
            meaning: Box::new(meaning),
        },
        carrier,
    )))
}

pub(super) fn comparison_binding(
    declarations: &PackageDeclarations,
    state: &State,
    kind: PackageReviewContractKind,
    receiver: &str,
) -> Result<(Expression, TypeReferenceHandle), Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    Ok(
        if kind == PackageReviewContractKind::Ensures
            && receiver == "result"
            && state.return_type.is_valid()
        {
            (Expression::Result, state.return_type)
        } else {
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
            let (Some((position, reference)), None) = (parameters.next(), parameters.next()) else {
                return Err(unavailable("one matching comparison parameter"));
            };
            (
                Expression::Parameter(
                    position
                        .try_into()
                        .map_err(|_| unavailable("the parameter ordinal"))?,
                ),
                reference,
            )
        },
    )
}

pub(super) fn primitive_operand_type(name: &str) -> Option<OperandType> {
    match name {
        _ if name
            .strip_prefix("bool")
            .and_then(numerics::integer_carrier::positive_decimal_width)
            .is_some() =>
        {
            Some(OperandType::Boolean)
        }
        "address" => Some(OperandType::Address),
        "f32" => Some(OperandType::Float(numeric_literals::FloatFormat::F32)),
        "f64" => Some(OperandType::Float(numeric_literals::FloatFormat::F64)),
        _ => LandedIntegerType::from_name(name).map(OperandType::Integer),
    }
}

pub(super) fn comparison_scalar(
    declarations: &PackageDeclarations,
    reference: TypeReferenceHandle,
) -> Result<OperandType, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;

    // Domain membership is retained by the signature. For comparison
    // require each constraint to preserve the exact checked carrier.
    let mut reference = reference;
    while let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = ast.type_references.type_reference(reference)
    {
        if constraints.is_empty()
            || syntax.type_reference_type(reference).is_none()
            || syntax.type_reference_type(reference) != syntax.type_reference_type(*base_type)
        {
            return Err(unavailable("the constrained comparison carrier"));
        }
        reference = *base_type;
    }
    // The checked signature retains the carrier width. The comparison
    // observes truth for both decimal and applied Boolean spellings.
    let pool = &syntax.typed.type_pool;
    let carrier = syntax.type_reference_type(reference);
    if let Some(row) = carrier.and_then(|ty| pool.row(ty))
        && (row.is_truth_only_boolean() || row.boolean_width().is_some())
    {
        return Ok(OperandType::Boolean);
    }
    let TypeReferenceNode::Named(identifier) = ast.type_references.type_reference(reference) else {
        return Err(unavailable("a scalar comparison carrier"));
    };
    let Some(carrier) = carrier else {
        let name = identifier.as_str(ast);
        let is_unshadowed_builtin = syntax
            .resolved
            .type_symbol(&syntax.dense_index, reference)
            .is_some_and(|symbol| {
                !ast.root_item_handles().iter().any(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol)
                })
            });
        if !is_unshadowed_builtin {
            return Err(unavailable("a typed comparison carrier"));
        }
        return primitive_operand_type(name)
            .ok_or_else(|| unavailable("a typed comparison carrier"));
    };
    if identifier.as_str(ast) == "address" && pool.is_integer(carrier) {
        return Ok(OperandType::Address);
    }
    match pool.scalar_name(carrier).as_deref() {
        Some("f32") => Ok(OperandType::Float(numeric_literals::FloatFormat::F32)),
        Some("f64") => Ok(OperandType::Float(numeric_literals::FloatFormat::F64)),
        Some(name) => LandedIntegerType::from_name(name)
            .map(OperandType::Integer)
            .ok_or_else(|| unavailable("a built-in comparison carrier")),
        None => Err(unavailable("a built-in comparison carrier")),
    }
}

pub(super) fn domain_removal(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    public_owner: Option<&str>,
    handle: ExpressionHandle,
    cast: &syntax_trees::expression::TableCastExpression,
    value: Expression,
    reference: TypeReferenceHandle,
) -> Result<(Expression, OperandType), Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    use language_core::cast_form::{CastEntryKind, CastForm};
    use review_evidence::record::{
        PackageReviewArithmeticDomain, PackageReviewCastForm, PackageReviewTypeIdentity,
    };
    let incomplete = || unavailable("the exact domain removal in a comparison");
    if !matches!(cast.form, CastForm::Entry(entry) if entry.kind == CastEntryKind::Remove)
        || !cast.semantic_domain_arguments.is_empty()
        || cast.domain != numerics::arithmetic::ArithmeticDomain::Exact
    {
        return Err(incomplete());
    }
    if !reference.is_valid() {
        return Err(incomplete());
    }
    let TypeReferenceNode::Constrained { constraints, .. } =
        ast.type_references.type_reference(reference)
    else {
        return Err(incomplete());
    };
    let symbol = syntax
        .resolved
        .expression_symbol(&syntax.dense_index, handle)
        .ok_or_else(incomplete)?;
    if ast.type_references.constraints(*constraints).len() != 1
        || syntax
            .resolved
            .constraint_domain(&syntax.dense_index, reference, 0)
            != Some(symbol)
    {
        return Err(incomplete());
    }
    let mut owners =
        ast.root_item_handles().iter().copied().filter(|&owner| {
            syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
        });
    let (Some(owner), None) = (owners.next(), owners.next()) else {
        return Err(incomplete());
    };
    let syntax_trees::item::Item::Domain(domain) = ast.root_item(owner) else {
        return Err(incomplete());
    };
    let file = files
        .file_at(domain.name.source_span())
        .filter(|file| {
            files.source_is_selected(file.source_id)
                && (file.origin.is_toolchain() || file.package_identity.is_some())
        })
        .ok_or_else(incomplete)?;
    if let Some(owner_name) = public_owner
        && !domain.is_public
        && !file.origin.is_toolchain()
    {
        return Err(unavailable(format!(
            "private declaration `{}` in the public contract of `{owner_name}`",
            domain.name.as_str(ast)
        )));
    }
    let path = format!(
        "{}::{}",
        file.logical_filename().map_err(unavailable)?,
        domain.name.as_str(ast)
    );
    let identity = super::super::declarations::nominal_identity_from_parts(
        file,
        &path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    let carrier = comparison_scalar(declarations, reference)?;
    let OperandType::Integer(integer) = carrier else {
        return Err(incomplete());
    };
    Ok((
        Expression::Cast {
            value: Box::new(value),
            target: PackageReviewTypeIdentity {
                canonical: application_identity::type_identity::compiler_type_identity(
                    &integer.name(),
                ),
            },
            arithmetic_domain: PackageReviewArithmeticDomain::Exact,
            semantic_domain: Some(identity),
            semantic_domain_arguments: Vec::new(),
            form: PackageReviewCastForm::RemoveDomain,
        },
        carrier,
    ))
}

pub(super) fn comparison_field(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    mut owner: TypeReferenceHandle,
    field: &str,
    active_case: Option<&PackageReviewNominalIdentity>,
) -> Result<
    (
        PackageReviewNominalIdentity,
        Option<PackageReviewNominalIdentity>,
        TypeReferenceHandle,
    ),
    Vec<Diagnostic>,
> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || unavailable("the comparison field on its checked owner");
    let mut data = None;
    for _ in 0..16 {
        match ast.type_references.type_reference(owner) {
            TypeReferenceNode::Constrained { base_type, .. } => {
                owner = *base_type;
                continue;
            }
            TypeReferenceNode::Reference {
                referee, access, ..
            } if *access != language_core::ReferenceAccess::WriteOnly => {
                owner = *referee;
                continue;
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
        let symbol = syntax
            .resolved
            .type_symbol(&syntax.dense_index, owner)
            .ok_or_else(incomplete)?;
        let mut owners = ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
        });
        let (Some(handle), None) = (owners.next(), owners.next()) else {
            return Err(incomplete());
        };
        match ast.root_item(handle) {
            syntax_trees::item::Item::TypeAlias(alias) => {
                owner = alias.expansion;
                continue;
            }
            syntax_trees::item::Item::Data(definition) => {
                if definition.supply_mode == language_core::DataSupplyMode::BoundaryOpaque
                    && definition.name.as_str(ast) == "LayoutStorage"
                    && files
                        .file_at(definition.name.source_span())
                        .is_some_and(|file| file.origin.is_toolchain())
                    && let TypeReferenceNode::Generic { arguments, .. } =
                        ast.type_references.type_reference(owner)
                    && let [subject, _policy] =
                        ast.type_references.type_reference_handles(*arguments)
                {
                    owner = *subject;
                    continue;
                }
                data = Some(definition);
                break;
            }
            syntax_trees::item::Item::Capability(_)
            | syntax_trees::item::Item::Conformance(_)
            | syntax_trees::item::Item::Const(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Package(_)
            | syntax_trees::item::Item::Use(_)
            | syntax_trees::item::Item::Machine(_)
            | syntax_trees::item::Item::Trait(_) => return Err(incomplete()),
        }
    }
    let Some(data) = data else {
        return Err(incomplete());
    };
    if data.generic_instance.is_some() {
        return Err(incomplete());
    }
    let file = files
        .file_at(data.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(incomplete)?;
    let data_path = format!(
        "{}::{}",
        file.logical_filename().map_err(unavailable)?,
        data.name.as_str(ast)
    );
    let data_identity = super::super::declarations::nominal_identity_from_parts(
        file,
        &data_path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    let mut fields = ast
        .items
        .data_members(data.members)
        .iter()
        .flat_map(|member| {
            let (case_name, members) = match member {
                DataMember::Field(value) => (None, std::slice::from_ref(value)),
                DataMember::Variant(variant) => {
                    let variant_name = variant.name.as_str(ast);
                    if let Some(expected) = active_case {
                        let mut variant_identity = data_identity.clone();
                        variant_identity.path.push_str("::");
                        variant_identity.path.push_str(variant_name);
                        if variant_identity != *expected {
                            (None, &[][..])
                        } else {
                            (
                                Some(variant_name),
                                ast.items.data_payload_fields(variant.payload),
                            )
                        }
                    } else {
                        (
                            Some(variant_name),
                            ast.items.data_payload_fields(variant.payload),
                        )
                    }
                }
                DataMember::Retired(_) => (None, &[][..]),
            };
            members.iter().map(move |value| (case_name, value))
        })
        .filter(|(_, value)| value.name.as_str(ast) == field && value.mathematical_type.is_none());
    let (Some((case_name, value)), None) = (fields.next(), fields.next()) else {
        return Err(incomplete());
    };
    let case_variant = case_name.map(|variant_name| {
        let mut variant = data_identity.clone();
        variant.path.push_str("::");
        variant.path.push_str(variant_name);
        variant
    });
    let mut identity = case_variant.as_ref().unwrap_or(&data_identity).clone();
    identity.path.push_str("::");
    identity.path.push_str(field);
    let mut field_type = value.type_reference;
    if let TypeReferenceNode::Generic { arguments, .. } = ast.type_references.type_reference(owner)
        && let TypeReferenceNode::Named(param_name) = ast.type_references.type_reference(field_type)
    {
        let type_arguments = ast.type_references.type_reference_handles(*arguments);
        if let Some(position) = ast
            .items
            .type_parameters(data.type_parameters)
            .iter()
            .position(|param| param.name.as_str(ast) == param_name.as_str(ast))
            && let Some(&substituted) = type_arguments.get(position)
        {
            field_type = substituted;
        }
    }
    Ok((identity, case_variant, field_type))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OperandType {
    MathematicalInteger,
    Float(numeric_literals::FloatFormat),
    Address,
    Integer(LandedIntegerType),
    Literal(i128), // Unsuffixed integer literal; joins a peer carrier if representable.
    Boolean,
}

impl OperandType {
    // An untyped literal can join an established carrier. A runtime integer
    // enters a mathematical term only through the resolved embedding.
    pub(super) fn arithmetic_result(self, other: Self) -> Option<Self> {
        let carrier = match (self, other) {
            (Self::Literal(_), carrier) => carrier,
            (carrier, _) => carrier,
        };
        (matches!(carrier, Self::Integer(_) | Self::MathematicalInteger) && self.compatible(other))
            .then_some(carrier)
    }

    pub(super) fn float_format(self) -> Option<numeric_literals::FloatFormat> {
        match self {
            Self::Float(format) => Some(format),
            Self::MathematicalInteger
            | Self::Address
            | Self::Integer(_)
            | Self::Literal(_)
            | Self::Boolean => None,
        }
    }

    pub(super) fn comparable(self, other: Self) -> bool {
        if self.compatible(other) {
            return true;
        }
        let is_integer = |carrier: Self| {
            matches!(
                carrier,
                Self::Integer(_) | Self::Address | Self::MathematicalInteger | Self::Literal(_)
            )
        };
        is_integer(self) && is_integer(other)
    }

    pub(super) fn compatible(self, other: Self) -> bool {
        match (self, other) {
            (Self::Literal(_), Self::MathematicalInteger)
            | (Self::MathematicalInteger, Self::Literal(_)) => true,
            (Self::Literal(value), Self::Address) | (Self::Address, Self::Literal(value)) => {
                u64::try_from(value).is_ok()
            }
            (Self::Literal(value), Self::Integer(carrier))
            | (Self::Integer(carrier), Self::Literal(value)) => carrier.admits_i128(value),
            (Self::Literal(left), Self::Literal(right)) => {
                u64::try_from(left).is_ok() && u64::try_from(right).is_ok()
            }
            _ => self == other,
        }
    }
}

pub(super) fn mathematical_binding(
    declarations: &PackageDeclarations,
    definition: &syntax_trees::item::MathematicalDefinition,
    receiver: &str,
) -> Result<(Expression, TypeReferenceHandle), Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    for (index, &parameter_handle) in ast
        .items
        .mathematical_parameters(definition.parameters)
        .iter()
        .enumerate()
    {
        let parameter = ast.items.mathematical_parameter(parameter_handle);
        if parameter.name.as_str(ast) == receiver {
            let syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref) =
                ast.items.mathematical_type(parameter.ty)
            else {
                return Err(unavailable("a complete public mathematical definition"));
            };
            let parameter_index = u32::try_from(index)
                .map_err(|_| unavailable("a complete public mathematical definition"))?;
            return Ok((Expression::Parameter(parameter_index), *type_ref));
        }
    }
    Err(unavailable("a complete public mathematical definition"))
}
