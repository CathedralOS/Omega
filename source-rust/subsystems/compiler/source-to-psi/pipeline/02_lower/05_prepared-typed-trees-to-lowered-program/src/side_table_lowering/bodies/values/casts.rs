// Support for `bodies`: lowers cast expressions across numeric conversions,
// domain entry/exit/requalification, arithmetic policy casts, and reference
// recasts.

use super::*;

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    pub(super) fn requalify_borrow(
        &mut self,
        mut operand: Expression,
        access: language_core::ReferenceAccess,
        result: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let Some(ValueType::Record(_, qualification, regions)) = result else {
            return Err(self.index_error());
        };
        let backing = operand.result.ok_or_else(|| self.index_error())?;
        let descriptor = self.context.intern_reference_record(
            self.machine_id,
            backing,
            crate::lower::places::borrowed_access(access),
        )?;
        operand.result = Some(ValueType::Record(
            descriptor,
            backing.qualification(),
            regions,
        ));
        let parent = Expression::new(
            ExpressionKind::Requalify(std::sync::Arc::new(operand)),
            Some(ValueType::Record(descriptor, qualification, regions)),
            source,
        );
        if access == language_core::ReferenceAccess::Mutable {
            return Ok(parent);
        }
        let place = Expression::new(
            ExpressionKind::Referent(std::sync::Arc::new(parent)),
            result,
            source,
        );
        Ok(Expression::new(
            ExpressionKind::Borrow {
                access: language_core::ReferenceAccess::Shared,
                place: std::sync::Arc::new(place),
                home: None,
                window: None,
            },
            result,
            source,
        ))
    }

    pub(super) fn lower_cast_expression(
        &mut self,
        handle: ExpressionHandle,
        cast: syntax_trees::expression::TableCastExpression,
        result_type: Option<ValueType>,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if !self.scope.markers.is_empty()
            && !cast.semantic_domain_arguments.is_empty()
            && matches!(
                cast.form,
                language_core::cast_form::CastForm::Entry(entry)
                    if entry.kind == language_core::cast_form::CastEntryKind::Remove
            )
            && self
                .context
                .effective_expression_symbol(self.active_spec, cast.value)
                .and_then(|symbol| self.scope.lookup_symbol(symbol.raw()))
                .is_some_and(|slot| self.scope.markers.iter().any(|(bound, _)| *bound == slot))
        {
            return self.remove_marker(&cast);
        }
        // A bare domain name can be ambiguous until typing fixes the
        // operand's carrier. Use one declaration for literal checks,
        // nominal membership and the predicate attached to the cast.
        let domain_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                let [name] = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(cast.semantic_domain)
                else {
                    return None;
                };
                let definition = self
                    .context
                    .domain_for_subject(name.as_str(self.context.syntax), cast.value)?;
                let subject = self.context.effective_expression_type(None, cast.value)?;
                let carrier = self.context.typed.type_pool.peel_references(subject);
                if self.context.type_reference_type(definition.target_type) != Some(carrier) {
                    return None;
                }
                super::super::access::domain_symbol(&self.context, definition)
                    .and_then(symbol_resolved_trees::side_table::SymbolId::new)
            });
        if let Some(access) = cast.form.recast_access() {
            let mut target = result_type;
            if !cast.semantic_domain.is_empty()
                && let Some(ValueType::Record(carrier, mut qualification, regions)) = target
            {
                let nominal_carrier = match self.context.records.get(carrier).map(|row| &row.shape)
                {
                    Some(StorageShape::Reference { referent, .. }) => *referent,
                    _ => carrier,
                };
                let carrier_for_access =
                    Some(ValueType::Record(nominal_carrier, qualification, regions));
                let path = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(cast.semantic_domain);
                let raw = path
                    .iter()
                    .map(|part| part.as_str(self.context.syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let raw = raw.as_str();
                let definition = domain_symbol
                    .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
                    .and_then(|item| match self.context.syntax.items.item(item) {
                        syntax_trees::item::Item::Domain(domain) => Some(domain),
                        _ => None,
                    })
                    .or_else(|| {
                        let locator = self
                            .context
                            .resolved
                            .product_path(path.first()?.source_span().source_id, raw)?;
                        let selected = locator.source?;
                        let mut candidates =
                            self.context
                                .domain_items
                                .iter()
                                .filter_map(|&(_, _, item)| {
                                    let syntax_trees::item::Item::Domain(domain) =
                                        self.context.syntax.items.item(item)
                                    else {
                                        return None;
                                    };
                                    (domain.name.source_span().source_id == selected
                                        && super::super::contracts::format_domain_qualified_name(
                                            self.context.syntax,
                                            domain,
                                        ) == locator.declaration)
                                        .then_some(domain)
                                });
                        let domain = candidates.next()?;
                        candidates.next().is_none().then_some(domain)
                    })
                    .or_else(|| match carrier_for_access {
                        Some(ty) => super::super::access::carrier_domain(&self.context, ty, raw),
                        None => self.context.domain_definition_by_name(raw),
                    });
                let routed = match definition {
                    Some(definition) => self.context.application_for_definition(
                        self.machine_id,
                        definition,
                        carrier_for_access,
                        true,
                        cast.semantic_domain_arguments,
                        self.spec_type_args,
                    )?,
                    None => crate::body::DomainSet::EMPTY,
                };
                for instance in routed.members() {
                    if !qualification.domains.contains(instance) {
                        qualification.domains = qualification
                            .domains
                            .with(instance)
                            .ok_or_else(|| self.index_error())?;
                    }
                }
                if routed.is_empty()
                    && let Some(domain) = domain_symbol
                    && let Some(instance) = self.context.nominal_instance(
                        self.machine_id,
                        nominal_carrier,
                        domain,
                        cast.semantic_domain_arguments,
                        self.spec_type_args,
                    )?
                    && !qualification.domains.contains(instance)
                {
                    qualification.domains = qualification
                        .domains
                        .with(instance)
                        .ok_or_else(|| self.index_error())?;
                }
                target = Some(ValueType::Record(carrier, qualification, regions));
            }
            return self.recast_reference(cast.value, target, access, source);
        }
        if cast.semantic_domain.is_empty()
            && cast.domain == numerics::arithmetic::ArithmeticDomain::Exact
            && let Some(target_ty @ ValueType::Scalar(ScalarType::Integer(target_int), _)) =
                result_type
        {
            fn eval_anonymous_rational(
                syntax: &syntax_trees::SyntaxTrees,
                handle: ExpressionHandle,
            ) -> Option<bignum::BigRational> {
                match syntax.expressions.expression(handle) {
                    ExpressionNode::Integer(literal) => {
                        if literal.landing().is_some() {
                            return None;
                        }
                        Some(bignum::BigRational::from_integer(literal.value_bignum()?))
                    }
                    ExpressionNode::Float(spelling) => {
                        let literal = spelling.literal(syntax)?;
                        if literal.landing().is_some() {
                            return None;
                        }
                        bignum::BigRational::from_decimal_str(literal.text())
                    }
                    ExpressionNode::Binary(binary) => {
                        let left = eval_anonymous_rational(syntax, binary.left)?;
                        let right = eval_anonymous_rational(syntax, binary.right)?;
                        match binary.operator {
                            BinaryOperator::Add => Some(left.add(&right)),
                            BinaryOperator::Subtract => Some(left.sub(&right)),
                            BinaryOperator::Multiply => Some(left.mul(&right)),
                            BinaryOperator::Divide => left.div(&right),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            if matches!(
                self.context.syntax.expressions.expression(cast.value),
                ExpressionNode::Binary(_) | ExpressionNode::Float(_)
            ) && let Some(rational) = eval_anonymous_rational(self.context.syntax, cast.value)
            {
                let target_name = if target_int.is_address() {
                    "address".to_owned()
                } else {
                    let prefix = if target_int.sign() == IntegerSign::Signed {
                        "i"
                    } else {
                        "u"
                    };
                    match target_int.bits() {
                        Some(bits) => format!("{prefix}{bits}"),
                        None => prefix.to_owned(),
                    }
                };
                let Some(exact_int) = rational.to_integer_exact() else {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        format!(
                            "this anonymous calculation has the exact value {}/{} and lands in `{target_name}`",
                            rational.numerator(),
                            rational.denominator(),
                        ),
                    ));
                };
                if ScalarTerm::integer_literal(target_int, exact_int.clone()).is_err() {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        format!(
                            "this anonymous calculation has the exact value {exact_int}, which does not fit in `{target_name}`",
                        ),
                    ));
                }
                let kind = if target_int.sign() == IntegerSign::Signed {
                    exact_int
                        .to_i128()
                        .map(|value| ExpressionKind::Integer(IntegerValue::Signed(value)))
                        .unwrap_or_else(|| {
                            ExpressionKind::WideInteger(std::sync::Arc::new(exact_int))
                        })
                } else if !exact_int.is_negative() {
                    exact_int
                        .to_u128()
                        .map(|value| ExpressionKind::Integer(IntegerValue::Unsigned(value)))
                        .unwrap_or_else(|| {
                            ExpressionKind::WideInteger(std::sync::Arc::new(exact_int))
                        })
                } else {
                    ExpressionKind::WideInteger(std::sync::Arc::new(exact_int))
                };
                return Ok(Expression::new(kind, Some(target_ty), source));
            }
        }
        // The syntax node still holds the decoded bytes. Lowering an
        // owned array expands it into individual integer expressions.
        if let ExpressionNode::String(bytes) =
            self.context.syntax.expressions.expression(cast.value)
            && cast
                .form
                .entry()
                .is_some_and(|entry| entry.kind == language_core::cast_form::CastEntryKind::Add)
            && let Some(domain) = domain_symbol
            && let Some(predicate) = self.context.whole_byte_predicate(self.machine_id, domain)?
            && !predicate.holds_for(bytes)
        {
            let predicate_name = match predicate {
                semantic_vocabulary::ByteSequencePredicate::ValidUtf8 => "valid_utf8",
                semantic_vocabulary::ByteSequencePredicate::NoNul => "no_nul",
                semantic_vocabulary::ByteSequencePredicate::AsciiOnly => "ascii_only",
                semantic_vocabulary::ByteSequencePredicate::NonEmpty => "non_empty",
            };
            return Err(crate::reject(
                self.machine_id,
                source,
                format!(
                    "cannot prove the value of this cast is in the domain it adds: a byte literal's contents do not establish its primitive byte-domain qualifications ({predicate_name})"
                ),
            ));
        }
        let operand_expected = if matches!(cast.form, language_core::cast_form::CastForm::Entry(_))
        {
            expected.and_then(ValueType::scalar).map(ValueType::plain)
        } else {
            None
        };
        let mut operand = self.lower_expression_into(
            cast.value,
            syntax_trees::types::TypeReferenceHandle::default(),
            operand_expected,
            false,
        )?;
        // Removing a policy from a call constrains the overload before
        // erasure. Rebind only within the same group and parameter signature.
        if cast
            .form
            .entry()
            .is_some_and(|entry| entry.kind == language_core::cast_form::CastEntryKind::Remove)
            && matches!(operand.kind, ExpressionKind::Call { .. })
            && let Some(policy) =
                domain_symbol.and_then(|symbol| self.context.policy_for_symbol(symbol.raw()))
            && let Some(required) = operand
                .result
                .and_then(|ty| ty.qualified(crate::body::Qualification::of_policy(policy)))
        {
            self.coerce_literal_expression(cast.value, &mut operand, required);
        }
        if !matches!(cast.form, language_core::cast_form::CastForm::Entry(_))
            && cast.semantic_domain.is_empty()
            && let Some(ValueType::Record(operand_record, _, _)) = operand.result
            && let Some(ValueType::Record(target_record, _, _)) = result_type
            && operand_record == target_record
        {
            return Ok(operand);
        }
        if let language_core::cast_form::CastForm::Entry(entry) = cast.form
            && entry.slice_element
        {
            return self.lower_slice_element_cast(
                handle,
                &cast,
                entry,
                domain_symbol,
                operand,
                source,
            );
        }
        if let language_core::cast_form::CastForm::Entry(entry) = cast.form
            && let Some(ValueType::Scalar(scalar, mut qualification)) = operand.result
            && let Some(domain) = domain_symbol
            && let instances = self.context.scalar_nominal_with_ancestors(
                self.machine_id,
                scalar,
                domain,
                cast.semantic_domain_arguments,
            )?
            && let Some(&instance) = instances.last()
        {
            match entry.kind {
                language_core::cast_form::CastEntryKind::Add => {
                    for &ancestor in &instances[..instances.len() - 1] {
                        if !qualification.domains.contains(ancestor) {
                            qualification.domains = qualification
                                .domains
                                .with(ancestor)
                                .ok_or_else(|| self.index_error())?;
                        }
                    }
                    qualification.domains = qualification
                        .domains
                        .with(instance)
                        .ok_or_else(|| self.index_error())?;
                }
                language_core::cast_form::CastEntryKind::Remove => {
                    qualification.domains = qualification
                        .domains
                        .without(instance)
                        .ok_or_else(|| self.index_error())?;
                }
                language_core::cast_form::CastEntryKind::Keep => {
                    if !qualification.domains.contains(instance) {
                        return Err(self.index_error());
                    }
                    return Ok(operand);
                }
            }
            let is_deref = matches!(
                self.context.syntax.expressions.expression(cast.value),
                ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference
            );
            let borrowed_access = match operand.kind {
                ExpressionKind::Borrow { access, .. } => Some(access),
                ExpressionKind::Slot(slot)
                    if !is_deref
                        && entry.kind == language_core::cast_form::CastEntryKind::Remove =>
                {
                    self.scope.borrowed_access(slot)
                }
                _ => None,
            };
            let result = if let Some(access) = borrowed_access {
                let backing = operand.result.ok_or_else(|| self.index_error())?;
                let plain = ValueType::plain(scalar);
                let carrier = self
                    .context
                    .intern_scalar_element_record(scalar, crate::body::Qualification::NONE);
                match self.context.has_scalar_borrowed_carrier(instance, carrier) {
                    Some(true) => {}
                    Some(false) => {
                        let Some(application) = self
                            .context
                            .as_mut_or_defer(self.machine_id)?
                            .scalar_applications
                            .iter_mut()
                            .find(|application| application.instance == instance)
                        else {
                            return Err(self.index_error());
                        };
                        if !application.borrowed_carriers.contains(&carrier) {
                            application.borrowed_carriers.push(carrier);
                        }
                    }
                    None => return Err(self.index_error()),
                }
                let descriptor = self.context.intern_reference_record(
                    self.machine_id,
                    plain,
                    crate::lower::places::borrowed_access(access),
                )?;
                let held =
                    ValueType::Record(descriptor, backing.qualification(), Default::default());
                if matches!(operand.kind, ExpressionKind::Borrow { .. }) {
                    operand.result = Some(held);
                } else if !self.coerce_reference_field_value(&mut operand, held, source) {
                    return Err(self.index_error());
                }
                ValueType::Record(descriptor, qualification, Default::default())
            } else {
                ValueType::Scalar(scalar, qualification)
            };
            return Ok(Expression::new(
                ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                Some(result),
                source,
            ));
        }
        if let language_core::cast_form::CastForm::Entry(entry) = cast.form
            && let Some(ValueType::Record(carrier, mut qualification, regions)) = operand.result
            && let Some(domain) = domain_symbol
            && let Some(instance) = {
                let nominal_carrier = match self.context.records.get(carrier).map(|row| &row.shape)
                {
                    Some(StorageShape::Reference { referent, .. }) => *referent,
                    _ => carrier,
                };
                self.context.nominal_instance(
                    self.machine_id,
                    nominal_carrier,
                    domain,
                    cast.semantic_domain_arguments,
                    self.spec_type_args,
                )?
            }
        {
            if entry.kind == language_core::cast_form::CastEntryKind::Keep {
                if !qualification.domains.contains(instance) {
                    return Err(self.index_error());
                }
                return Ok(operand);
            }
            qualification.domains = match entry.kind {
                language_core::cast_form::CastEntryKind::Add => {
                    qualification.domains.with(instance)
                }
                language_core::cast_form::CastEntryKind::Remove => {
                    qualification.domains.without(instance)
                }
                language_core::cast_form::CastEntryKind::Keep => unreachable!(),
            }
            .ok_or_else(|| self.index_error())?;
            let result = Some(ValueType::Record(carrier, qualification, regions));
            if entry.kind == language_core::cast_form::CastEntryKind::Remove
                // A typed destination needs a requalified argument with its own domain set.
                // Only a standalone view can reuse the original place directly.
                && expected.is_none()
                && self
                    .context
                    .whole_byte_predicate(self.machine_id, domain)?
                    .is_some()
            {
                // Keep the original place under the view. Indexing through a
                // borrowed parameter must retain its storage and restoration debt.
                if let ExpressionKind::Slot(slot) = operand.kind
                    && let Some(access) = self.scope.borrowed_access(slot)
                {
                    return Ok(Expression::new(
                        ExpressionKind::Borrow {
                            access,
                            place: std::sync::Arc::new(operand),
                            home: None,
                            window: None,
                        },
                        result,
                        source,
                    ));
                }
                if matches!(operand.kind, ExpressionKind::Borrow { .. }) {
                    operand.result = result;
                    return Ok(operand);
                }
            }
            if let ExpressionKind::Borrow { access, .. } = &operand.kind {
                let access = *access;
                if entry.kind != language_core::cast_form::CastEntryKind::Remove
                    || !matches!(
                        access,
                        language_core::ReferenceAccess::Shared
                            | language_core::ReferenceAccess::Mutable
                    )
                {
                    return Err(self.index_error());
                }
                return self.requalify_borrow(operand, access, result, source);
            }
            if let ExpressionKind::Slot(slot) = operand.kind
                && entry.kind == language_core::cast_form::CastEntryKind::Remove
                && let Some(access) = self.scope.borrowed_access(slot)
                && !matches!(
                    self.context.records.get(carrier).map(|row| &row.shape),
                    Some(
                        StorageShape::Reference { .. }
                            | StorageShape::ElementView { .. }
                            | StorageShape::ByteSequence(_)
                    )
                )
            {
                let backing = operand.result.ok_or_else(|| self.index_error())?;
                let descriptor = self.context.intern_reference_record(
                    self.machine_id,
                    backing,
                    crate::lower::places::borrowed_access(access),
                )?;
                let held = ValueType::Record(descriptor, backing.qualification(), regions);
                if !self.coerce_reference_field_value(&mut operand, held, source) {
                    return Err(self.index_error());
                }
                return Ok(Expression::new(
                    ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                    Some(ValueType::Record(descriptor, qualification, regions)),
                    source,
                ));
            }
            return Ok(Expression::new(
                ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                result,
                source,
            ));
        }
        let target_type = match result_type {
            Some(ty) => Some(ty),
            None => {
                if let Some(ty) = self.context.type_reference_type(cast.target_type) {
                    let concrete =
                        substitute_generic_param_type(&self.context, ty, self.spec_type_args);
                    self.context
                        .lower_type(self.machine_id, concrete, self.spec_type_args)?
                } else {
                    None
                }
            }
        };
        if let (
            Some(ValueType::Scalar(src_scalar, src_qual)),
            Some(ValueType::Scalar(dst_scalar, dst_qual)),
        ) = (operand.result, target_type)
            && src_qual.secrecy != dst_qual.secrecy
        {
            if src_qual.secrecy.is_secret() && dst_qual.secrecy.is_public() {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "cannot strip secrecy with `as`; use `|secret|::declassify`",
                ));
            }
            if src_scalar == dst_scalar
                && src_qual.policy == dst_qual.policy
                && src_qual.domains == dst_qual.domains
            {
                return Ok(Expression::new(
                    ExpressionKind::ScalarClassify(std::sync::Arc::new(operand)),
                    target_type,
                    source,
                ));
            }
            // Different carrier (e.g. `u8 as Secret<u32>`): perform the public carrier
            // conversion first and then classify the converted scalar.
            let public_target = ValueType::Scalar(
                dst_scalar,
                dst_qual.with_secrecy(semantic_vocabulary::ScalarSecrecy::Public),
            );
            let converted = Expression::new(
                ExpressionKind::Cast(std::sync::Arc::new(operand)),
                Some(public_target),
                source,
            );
            return Ok(Expression::new(
                ExpressionKind::ScalarClassify(std::sync::Arc::new(converted)),
                target_type,
                source,
            ));
        }
        if let (Some(ValueType::Record(src_rec, ..)), Some(ValueType::Record(dst_rec, ..))) =
            (operand.result, target_type)
            && src_rec != dst_rec
            && let (
                Some(StorageShape::FixedArray {
                    element: src_elem,
                    length: src_len,
                    ..
                }),
                Some(StorageShape::FixedArray {
                    element: dst_elem,
                    length: dst_len,
                    ..
                }),
            ) = (
                self.context.records.get(src_rec).map(|r| &r.shape),
                self.context.records.get(dst_rec).map(|r| &r.shape),
            )
            && src_len == dst_len
            && let (
                Some(StorageShape::PrimitiveScalar {
                    scalar_type: s1,
                    qualification: q1,
                }),
                Some(StorageShape::PrimitiveScalar {
                    scalar_type: s2,
                    qualification: q2,
                }),
            ) = (
                self.context.records.get(*src_elem).map(|r| &r.shape),
                self.context.records.get(*dst_elem).map(|r| &r.shape),
            )
            && s1 == s2
            && q1.policy == q2.policy
            && q1.domains == q2.domains
            && q1.secrecy != q2.secrecy
        {
            if q1.secrecy.is_secret() {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "cannot strip secrecy from an array with `as`",
                ));
            }
            return Ok(Expression::new(
                ExpressionKind::ReclassifyStorage(std::sync::Arc::new(operand)),
                target_type,
                source,
            ));
        }
        let operand_scalar = operand.result.and_then(ValueType::scalar);
        let operand_is_byte_bool = operand_scalar
            == Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ));
        let operand_is_fresh_unsized_truth = operand_scalar == Some(ScalarType::UnsizedBoolean)
            && matches!(
                self.context.syntax.expressions.expression(cast.value),
                syntax_trees::expression::ExpressionNode::Boolean(_)
                    | syntax_trees::expression::ExpressionNode::Membership(_)
                    | syntax_trees::expression::ExpressionNode::Unary(
                        syntax_trees::expression::TableUnaryExpression {
                            operator: syntax_trees::expression::UnaryOperator::LogicalNot,
                            ..
                        }
                    )
                    | syntax_trees::expression::ExpressionNode::Binary(
                        syntax_trees::expression::TableBinaryExpression {
                            operator: syntax_trees::expression::BinaryOperator::And
                                | syntax_trees::expression::BinaryOperator::Or
                                | syntax_trees::expression::BinaryOperator::Equal
                                | syntax_trees::expression::BinaryOperator::NotEqual
                                | syntax_trees::expression::BinaryOperator::Less
                                | syntax_trees::expression::BinaryOperator::LessOrEqual
                                | syntax_trees::expression::BinaryOperator::Greater
                                | syntax_trees::expression::BinaryOperator::GreaterOrEqual,
                            ..
                        }
                    )
            );
        if (operand_is_byte_bool || operand_is_fresh_unsized_truth)
            && matches!(
                target_type.and_then(ValueType::scalar),
                Some(ScalarType::Integer(_))
            )
        {
            // A single guard evaluates even an effectful operand once. The resulting
            // u1 goes through ordinary widening or checked conversion (including i1).
            let bit = ValueType::plain(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 1).expect("u1"),
            ));
            let literal = |value| {
                Expression::new(
                    ExpressionKind::Integer(IntegerValue::Unsigned(value)),
                    Some(bit),
                    source,
                )
            };
            operand = Expression::new(
                ExpressionKind::Match {
                    subjects: std::sync::Arc::from([]),
                    arms: std::sync::Arc::from([(Selector::Guard(operand), literal(1))]),
                    default: Some(std::sync::Arc::new(literal(0))),
                },
                Some(bit),
                source,
            );
        }
        let (kind, effective_result) = if let Some(policy) = Policy::of_domain(cast.domain) {
            let qualified_result = target_type
                .or(operand.result)
                .and_then(|ty| ty.qualified(crate::body::Qualification::of_policy(policy)));
            if let Some(ValueType::Scalar(target_scalar, _)) = qualified_result
                && operand.result.and_then(ValueType::scalar) != Some(target_scalar)
            {
                self.coerce_literal_expression(
                    cast.value,
                    &mut operand,
                    ValueType::plain(target_scalar),
                );
                if operand.result.and_then(ValueType::scalar) != Some(target_scalar) {
                    operand = Expression::new(
                        ExpressionKind::Cast(std::sync::Arc::new(operand)),
                        Some(ValueType::plain(target_scalar)),
                        source,
                    );
                }
            }
            (
                ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                qualified_result,
            )
        } else if !cast.target_type.is_valid()
            || !cast.semantic_domain.is_empty()
            || target_type == operand.result
        {
            if let Some(entry) = cast.form.entry()
                && !cast.semantic_domain.is_empty()
            {
                use language_core::cast_form::CastEntryKind;
                let path = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(cast.semantic_domain);
                let raw = path
                    .iter()
                    .map(|part| part.as_str(self.context.syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let raw = raw.as_str();
                let carrier_for_access = operand.result.map(|ty| match ty {
                    ValueType::Record(record, qual, regions) => {
                        if let Some(StorageShape::Reference { referent, .. }) =
                            self.context.records.get(record).map(|row| &row.shape)
                        {
                            ValueType::Record(*referent, qual, regions)
                        } else {
                            ty
                        }
                    }
                    other => other,
                });
                let definition = domain_symbol
                    .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
                    .and_then(|item| match self.context.syntax.items.item(item) {
                        syntax_trees::item::Item::Domain(domain) => Some(domain),
                        _ => None,
                    })
                    .or_else(|| {
                        let locator = self
                            .context
                            .resolved
                            .product_path(path.first()?.source_span().source_id, raw)?;
                        let selected = locator.source?;
                        let mut candidates =
                            self.context
                                .domain_items
                                .iter()
                                .filter_map(|&(_, _, item)| {
                                    let syntax_trees::item::Item::Domain(domain) =
                                        self.context.syntax.items.item(item)
                                    else {
                                        return None;
                                    };
                                    (domain.name.source_span().source_id == selected
                                        && super::super::contracts::format_domain_qualified_name(
                                            self.context.syntax,
                                            domain,
                                        ) == locator.declaration)
                                        .then_some(domain)
                                });
                        let domain = candidates.next()?;
                        candidates.next().is_none().then_some(domain)
                    })
                    .or_else(|| match carrier_for_access {
                        Some(ty) => super::super::access::carrier_domain(&self.context, ty, raw),
                        None => self.context.domain_definition_by_name(raw),
                    });
                let name = definition.map_or(raw, |definition| {
                    definition.name.as_str(self.context.syntax)
                });
                let routed = match definition {
                    Some(definition) => {
                        let ctx = self.context.as_mut_or_defer(self.machine_id)?;
                        super::super::access::application_for_definition(
                            ctx,
                            self.machine_id,
                            definition,
                            carrier_for_access,
                            entry.kind != CastEntryKind::Remove,
                            cast.semantic_domain_arguments,
                            self.spec_type_args,
                        )?
                    }
                    None => crate::body::DomainSet::EMPTY,
                };
                // A structural predicate can constrain a value without an
                // issuance route. It still needs a checked arrival.
                if routed.is_empty()
                    && entry.kind == CastEntryKind::Add
                    && let Some(domain) = definition
                    && !domain.facts.is_empty()
                    && domain.type_parameters.is_empty()
                    && let Some(carrier @ ValueType::Record(record, ..)) = operand.result
                    && matches!(
                        self.context.records.get(record).map(|row| &row.shape),
                        Some(StorageShape::FixedArray { .. } | StorageShape::Record(_))
                    )
                {
                    let carrier = if let ExpressionKind::Borrow { access, .. } = operand.kind {
                        let descriptor = self.context.intern_reference_record(
                            self.machine_id,
                            carrier,
                            crate::lower::places::borrowed_access(access),
                        )?;
                        let ValueType::Record(_, qualification, regions) = carrier else {
                            unreachable!()
                        };
                        let held = ValueType::Record(descriptor, qualification, regions);
                        operand.result = Some(held);
                        held
                    } else {
                        carrier
                    };
                    let predicate = super::super::contracts::domain_predicate(
                        &self.context,
                        self.machine_id,
                        domain,
                        carrier,
                    )?;
                    let label = match (
                        self.context.records.get(record).map(|row| &row.shape),
                        self.context
                            .syntax
                            .type_references
                            .type_reference(domain.target_type),
                    ) {
                        (
                            Some(StorageShape::FixedArray {
                                length: terminal_psi::ArrayExtent::Literal(length),
                                ..
                            }),
                            syntax_trees::types::TypeReferenceNode::FixedArray {
                                element_type, ..
                            },
                        ) => format!(
                            "[{}; {length}]",
                            self.context.format_schema_type_reference(*element_type)
                        ),
                        _ => self
                            .context
                            .format_schema_type_reference(domain.target_type),
                    };
                    let statement = super::super::contracts::format_domain_membership_statement(
                        &self.context,
                        Some(domain),
                        Some(&label),
                        None,
                        name,
                        &[],
                    );
                    return Ok(Expression::new(ExpressionKind::Establish {
                                    operand: std::sync::Arc::new(operand),
                                    clauses: std::sync::Arc::from([predicate]),
                                    const_values: std::sync::Arc::from([]),
                                    stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(statement.into_boxed_str()),
                                }, Some(carrier), source));
                }
                if !routed.is_empty() {
                    if !cast.semantic_domain_arguments.is_empty()
                        && !definition.is_some_and(|definition| {
                            super::super::access::generic_type_domain_matches(
                                &self.context,
                                definition,
                                cast.semantic_domain_arguments.len(),
                            )
                        })
                    {
                        return Err(super::super::access::unsupported(self.machine_id));
                    }
                    let carrier = operand
                        .result
                        .ok_or_else(|| super::super::access::unsupported(self.machine_id))?;
                    if entry.kind == CastEntryKind::Remove
                        && let Some(definition) = definition
                    {
                        let is_borrow = matches!(operand.kind, ExpressionKind::Borrow { .. })
                            || matches!(
                                carrier,
                                ValueType::Record(rec, ..)
                                    if matches!(
                                        self.context.records.get(rec).map(|row| &row.shape),
                                        Some(
                                            StorageShape::Reference { .. }
                                                | StorageShape::ElementView { .. }
                                                | StorageShape::ByteSequence(_)
                                        )
                                    )
                            );
                        super::super::access::authorize_domain_removal(
                            &self.context,
                            self.machine_id,
                            definition,
                            is_borrow,
                            source,
                        )?;
                    }
                    // Removing a scalar domain observes its protected value.
                    // Scalar operation policies cannot yet be published.
                    // Report the unsupported removal at the consuming cast.
                    if entry.kind == CastEntryKind::Remove
                        && matches!(carrier, ValueType::Scalar(..))
                        && let Some(plan) = definition.and_then(|definition| {
                            super::super::access::domain_policy_plan(&self.context, definition)
                        })
                        && !plan.readers.is_empty()
                    {
                        let namespace = self
                            .context
                            .sources
                            .and_then(|files| files.get(path.first()?.source_span().source_id))
                            .and_then(|file| {
                                file.path.strip_prefix(&file.package_root).ok()?.parent()
                            })
                            .map(|directory| {
                                directory
                                    .iter()
                                    .map(|part| part.to_string_lossy())
                                    .collect::<Vec<_>>()
                                    .join("::")
                            })
                            .filter(|name| !name.is_empty())
                            .map_or_else(String::new, |name| format!("{name}::"));
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            format!(
                                "cannot verify removal of a domain governed by an access policy in the body of `{namespace}{}`",
                                self.names.machine
                            ),
                        ));
                    }
                    let mut qualification = carrier.qualification();
                    let refinement = if entry.kind == CastEntryKind::Add
                        && let Some(child) = definition
                        && super::super::access::refinement_parent(
                            &self.context,
                            self.machine_id,
                            child,
                        )?
                        .is_some()
                    {
                        Some(child)
                    } else {
                        None
                    };
                    for domain in routed.members() {
                        qualification.domains = match entry.kind {
                            CastEntryKind::Keep if qualification.domains.contains(domain) => {
                                Some(qualification.domains)
                            }
                            CastEntryKind::Keep => None,
                            CastEntryKind::Remove => qualification.domains.without(domain),
                            CastEntryKind::Add
                                if matches!(carrier, ValueType::Record(..))
                                    && !qualification.domains.contains(domain)
                                    && super::super::access::has_no_issuers(
                                        &self.context,
                                        domain,
                                    ) =>
                            {
                                let machine_name = self
                                    .context
                                    .machine_decl(self.source)
                                    .map(|decl| decl.name.as_str(self.context.syntax))
                                    .unwrap_or("<machine>");
                                return Err(crate::reject(
                                    self.machine_id,
                                    source,
                                    format!(
                                        "this cast adds `{name}` in a machine that is not one of the domain's establishment routes (domain `{name}` access policy permits no source issuer) in machine `{machine_name}`"
                                    ),
                                ));
                            }
                            // Adding a child can retain an existing ancestor.
                            // A duplicate direct addition still fails closed.
                            CastEntryKind::Add
                                if qualification.domains.contains(domain)
                                    && refinement.is_some_and(|child| {
                                        super::super::access::domain_symbol(&self.context, child)
                                            .is_some_and(|symbol| symbol != domain.identity.0)
                                    }) =>
                            {
                                Some(qualification.domains)
                            }
                            CastEntryKind::Add => qualification.domains.with(domain),
                        }
                        .ok_or_else(|| super::super::access::unsupported(self.machine_id))?;
                    }
                    let result = carrier
                        .qualified(qualification)
                        .ok_or_else(|| super::super::access::unsupported(self.machine_id))?;
                    if result == carrier && refinement.is_none() {
                        return Ok(operand);
                    }
                    let mut effective_result = result;
                    // Domain casts on borrowed slots reborrow the descriptor, never read the backing.
                    let is_deref = matches!(
                        self.context.syntax.expressions.expression(cast.value),
                        ExpressionNode::Unary(unary)
                            if unary.operator == UnaryOperator::Dereference
                    );
                    let access = match operand.kind {
                        ExpressionKind::Slot(slot)
                            if !is_deref && entry.kind == CastEntryKind::Remove =>
                        {
                            self.scope.borrowed_access(slot)
                        }
                        ExpressionKind::Borrow {
                            access: language_core::ReferenceAccess::Shared,
                            ..
                        } => Some(language_core::ReferenceAccess::Shared),
                        ExpressionKind::Borrow {
                            access: language_core::ReferenceAccess::Mutable,
                            ..
                        } if entry.kind == CastEntryKind::Remove => {
                            Some(language_core::ReferenceAccess::Mutable)
                        }
                        ExpressionKind::Borrow { .. } => {
                            return Err(Unserved::Contract(
                                    "a shared requalification must preserve the referent's issued domains",
                                ).at_machine(self.machine_id));
                        }
                        _ => None,
                    };
                    if let Some(access) = access {
                        match carrier {
                            ValueType::Record(carrier_record, _, regions)
                                if !matches!(
                                    self.context
                                        .records
                                        .get(carrier_record)
                                        .map(|row| &row.shape),
                                    Some(StorageShape::Reference { .. })
                                ) =>
                            {
                                let descriptor = self.context.intern_reference_record(
                                    self.machine_id,
                                    carrier,
                                    crate::lower::places::borrowed_access(access),
                                )?;
                                let held =
                                    ValueType::Record(descriptor, carrier.qualification(), regions);
                                if matches!(operand.kind, ExpressionKind::Borrow { .. }) {
                                    operand.result = Some(held);
                                } else if !self.coerce_reference_field_value(
                                    &mut operand,
                                    held,
                                    source,
                                ) {
                                    return Err(super::super::access::unsupported(self.machine_id));
                                }
                                effective_result =
                                    ValueType::Record(descriptor, qualification, regions);
                            }
                            ValueType::Scalar(scalar, _) => {
                                let descriptor = self.context.intern_reference_record(
                                    self.machine_id,
                                    ValueType::plain(scalar),
                                    crate::lower::places::borrowed_access(access),
                                )?;
                                let held = ValueType::Record(
                                    descriptor,
                                    carrier.qualification(),
                                    Default::default(),
                                );
                                if matches!(operand.kind, ExpressionKind::Borrow { .. }) {
                                    operand.result = Some(held);
                                } else if !self.coerce_reference_field_value(
                                    &mut operand,
                                    held,
                                    source,
                                ) {
                                    return Err(super::super::access::unsupported(self.machine_id));
                                }
                                effective_result = ValueType::Record(
                                    descriptor,
                                    qualification,
                                    Default::default(),
                                );
                            }
                            ValueType::Record(..) => {}
                        }
                    }
                    let enclosing_type_params = self
                        .context
                        .machine_decl(self.source)
                        .map(|decl| decl.type_parameters);
                    let clauses = match (entry.kind, carrier) {
                        (CastEntryKind::Add, _) if let Some(child) = refinement => {
                            let predicate_carrier = if matches!(carrier, ValueType::Record(..)) {
                                effective_result
                            } else {
                                result
                            };
                            let predicate =
                                super::super::contracts::domain_predicate_with_arguments(
                                    &self.context,
                                    self.machine_id,
                                    child,
                                    predicate_carrier,
                                    cast.semantic_domain_arguments,
                                    self.spec_type_args,
                                    enclosing_type_params,
                                )?;
                            (predicate != semantic_vocabulary::Proposition::Truth)
                                .then_some(vec![predicate])
                        }
                        (CastEntryKind::Add, ValueType::Scalar(scalar, _)) => {
                            self.lower_domain_entry_clauses_for_cast(&cast, scalar, definition)?
                        }
                        (CastEntryKind::Add, ValueType::Record(_, _, _)) => {
                            let mut structural_clauses = Vec::new();
                            for domain in routed.members() {
                                if let Some(item_handle) = self
                                    .context
                                    .item_for_symbol(domain.declaration.arena_index())
                                    && let syntax_trees::item::Item::Domain(definition) =
                                        self.context.syntax.items.item(item_handle)
                                {
                                    let predicate =
                                        super::super::contracts::domain_predicate_with_arguments(
                                            &self.context,
                                            self.machine_id,
                                            definition,
                                            effective_result.erased(),
                                            cast.semantic_domain_arguments,
                                            self.spec_type_args,
                                            enclosing_type_params,
                                        )?;
                                    if predicate != semantic_vocabulary::Proposition::Truth {
                                        structural_clauses.push(predicate);
                                    }
                                }
                            }
                            (!structural_clauses.is_empty()).then_some(structural_clauses)
                        }
                        _ => None,
                    };
                    let kind = match clauses {
                        Some(clauses) => {
                            let carrier_label = match carrier {
                                ValueType::Scalar(scalar, _) => Some(
                                    super::super::contracts::format_scalar_carrier_name(scalar),
                                ),
                                _ => None,
                            };
                            let const_args = self
                                .context
                                .literal_arguments(cast.semantic_domain_arguments)
                                .map(|args| {
                                    args.into_iter()
                                        .map(|argument| argument.to_string())
                                        .collect::<Vec<_>>()
                                })
                                .unwrap_or_default();
                            let stated_domain =
                                super::super::contracts::format_domain_membership_statement(
                                    &self.context,
                                    definition,
                                    carrier_label.as_deref(),
                                    carrier
                                        .scalar()
                                        .and_then(super::super::contracts::integer_carrier_width),
                                    name,
                                    &const_args,
                                );
                            ExpressionKind::Establish {
                                        operand: std::sync::Arc::new(operand),
                                        clauses: std::sync::Arc::from(clauses),
                                        const_values: std::sync::Arc::from([]),
                                        stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(
                                            stated_domain.into_boxed_str(),
                                        ),
                                    }
                        }
                        None => ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                    };
                    return Ok(Expression::new(kind, Some(effective_result), source));
                }
            }
            // Domain entry cast (`as +Domain`) must establish the domain's predicates
            // on the operand so Stage 06 proves or refuses membership (wiki/spec/language/domains.md).
            if matches!(
                cast.form,
                language_core::cast_form::CastForm::Entry(entry)
                    if entry.kind == language_core::cast_form::CastEntryKind::Add
            ) && !cast.semantic_domain.is_empty()
            {
                let selected = self
                    .context
                    .dense_index
                    .expression_slot(handle)
                    .and_then(|slot| self.context.typed.carrier_domain(slot))
                    .or_else(|| domain_symbol.map(symbol_resolved_trees::side_table::SymbolId::raw))
                    .and_then(|symbol| self.context.item_for_symbol(symbol))
                    .and_then(|item| match self.context.syntax.items.item(item) {
                        syntax_trees::item::Item::Domain(domain) => Some(domain),
                        _ => None,
                    });
                let desired_scalar = target_type.and_then(ValueType::scalar).or_else(|| {
                    let domain = selected?;
                    let ty = self.context.type_reference_type(domain.target_type)?;
                    self.context.domain_scalar(ty)
                });
                if let Some(target_scalar) = desired_scalar
                    && operand.result.and_then(ValueType::scalar) != Some(target_scalar)
                {
                    self.coerce_literal_expression(
                        cast.value,
                        &mut operand,
                        ValueType::plain(target_scalar),
                    );
                }
                if let Some(scalar_type) = operand.result.and_then(ValueType::scalar)
                    && let Some(clauses) =
                        self.lower_domain_entry_clauses_for_cast(&cast, scalar_type, selected)?
                {
                    let domain_name = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(cast.semantic_domain)
                        .last()
                        .map(|ident| ident.as_str(self.context.syntax))
                        .unwrap_or_default();
                    let domain_def = selected.or_else(|| {
                        operand
                            .result
                            .and_then(|carrier| {
                                super::super::access::carrier_domain(
                                    &self.context,
                                    carrier,
                                    domain_name,
                                )
                            })
                            .or_else(|| self.context.domain_definition_by_name(domain_name))
                    });
                    let effective = if let Some(application) =
                        self.cast_application(&cast, scalar_type)
                    {
                        let Some(ValueType::Scalar(_, mut qualification)) = operand.result else {
                            unreachable!()
                        };
                        qualification.domains = qualification
                            .domains
                            .with(application.instance)
                            .ok_or_else(|| {
                                crate::reject(self.machine_id, source, "invalid domain addition")
                            })?;
                        Some(ValueType::Scalar(scalar_type, qualification))
                    } else {
                        operand.result
                    };
                    let carrier_label =
                        super::super::contracts::format_scalar_carrier_name(scalar_type);
                    let const_args = self
                        .context
                        .literal_arguments(cast.semantic_domain_arguments)
                        .map(|args| {
                            args.into_iter()
                                .map(|argument| argument.to_string())
                                .collect::<Vec<_>>()
                        })
                        .unwrap_or_default();
                    let stated_domain = super::super::contracts::format_domain_membership_statement(
                        &self.context,
                        domain_def,
                        Some(&carrier_label),
                        super::super::contracts::integer_carrier_width(scalar_type),
                        domain_name,
                        &const_args,
                    );
                    return Ok(Expression::new(ExpressionKind::Establish {
                                    operand: std::sync::Arc::new(operand),
                                    clauses: std::sync::Arc::from(clauses),
                                    const_values: std::sync::Arc::from([]),
                                    stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(
                                        stated_domain.into_boxed_str(),
                                    ),
                                }, effective, source));
                } else if let Some(ValueType::Record(..)) = operand.result
                    && let Some(domain_name) = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(cast.semantic_domain)
                        .last()
                        .map(|ident| ident.as_str(self.context.syntax))
                    && let Some(definition) = selected.or_else(|| {
                        operand
                            .result
                            .and_then(|carrier| {
                                super::super::access::carrier_domain(
                                    &self.context,
                                    carrier,
                                    domain_name,
                                )
                            })
                            .or_else(|| self.context.domain_definition_by_name(domain_name))
                    })
                    && !definition.facts.is_empty()
                {
                    let carrier = operand.result.expect("record operand");
                    let enclosing_type_params = self
                        .context
                        .machine_decl(self.source)
                        .map(|decl| decl.type_parameters);
                    let predicate = super::super::contracts::domain_predicate_with_arguments(
                        &self.context,
                        self.machine_id,
                        definition,
                        carrier.erased(),
                        cast.semantic_domain_arguments,
                        self.spec_type_args,
                        enclosing_type_params,
                    )?;
                    if predicate != semantic_vocabulary::Proposition::Truth {
                        let stated_domain =
                            super::super::contracts::format_domain_membership_statement(
                                &self.context,
                                Some(definition),
                                None,
                                None,
                                domain_name,
                                &[],
                            );
                        return Ok(Expression::new(ExpressionKind::Establish {
                                operand: std::sync::Arc::new(operand),
                                clauses: std::sync::Arc::from([predicate]),
                                const_values: std::sync::Arc::from([]),
                                stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(
                                    stated_domain.into_boxed_str(),
                                ),
                            }, target_type.or(Some(carrier)), source));
                    }
                }
            }
            // Policy domain entry/exit (`as +Wrapping`, `as -Wrapping`, etc.) requalifies
            // the integer carrier with the matching arithmetic policy.
            if !cast.semantic_domain.is_empty() {
                let semantic_policy =
                    domain_symbol.and_then(|symbol| self.context.policy_for_symbol(symbol.raw()));
                if let Some(pol) = semantic_policy {
                    let new_qual = match cast.form {
                        language_core::cast_form::CastForm::Entry(entry)
                            if entry.kind == language_core::cast_form::CastEntryKind::Add =>
                        {
                            crate::body::Qualification::of_policy(pol)
                        }
                        _ => crate::body::Qualification::NONE,
                    };
                    let qualified = target_type
                        .or(operand.result)
                        .and_then(|ty| ty.qualified(new_qual));
                    if let Some(ValueType::Scalar(target_scalar, _)) = qualified
                        && operand.result.and_then(ValueType::scalar) != Some(target_scalar)
                    {
                        self.coerce_literal_expression(
                            cast.value,
                            &mut operand,
                            ValueType::plain(target_scalar),
                        );
                        if operand.result.and_then(ValueType::scalar) != Some(target_scalar) {
                            operand = Expression::new(
                                ExpressionKind::Cast(std::sync::Arc::new(operand)),
                                Some(ValueType::plain(target_scalar)),
                                source,
                            );
                        }
                    }
                    return Ok(Expression::new(
                        ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                        qualified,
                        source,
                    ));
                }
            }
            if let language_core::cast_form::CastForm::Entry(entry) = cast.form
                && matches!(
                    entry.kind,
                    language_core::cast_form::CastEntryKind::Remove
                        | language_core::cast_form::CastEntryKind::Keep
                )
                && let Some(ValueType::Record(descriptor, mut qualification, regions)) =
                    operand.result
                && !qualification.domains.is_empty()
                && let Some(StorageShape::Reference { referent, .. }) =
                    self.context.records.get(descriptor).map(|row| &row.shape)
                && let referent = *referent
                && let Some(StorageShape::PrimitiveScalar {
                    scalar_type: scalar,
                    ..
                }) = self.context.records.get(referent).map(|row| &row.shape)
                && let scalar = *scalar
                && let Some(application) = self.cast_application(&cast, scalar)
            {
                let instance = application.instance;
                if entry.kind == language_core::cast_form::CastEntryKind::Keep {
                    if !qualification.domains.contains(instance) {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            "domain keep must match the exact application",
                        ));
                    }
                    return Ok(operand);
                }
                qualification.domains =
                    qualification.domains.without(instance).ok_or_else(|| {
                        crate::reject(
                            self.machine_id,
                            source,
                            "domain removal must match the exact application",
                        )
                    })?;
                if let Some(application) = self
                    .context
                    .as_mut_or_defer(self.machine_id)?
                    .scalar_applications
                    .iter_mut()
                    .find(|application| application.instance == instance)
                    && !application.borrowed_carriers.contains(&referent)
                {
                    application.borrowed_carriers.push(referent);
                }
                return Ok(Expression::new(
                    ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                    Some(ValueType::Record(descriptor, qualification, regions)),
                    source,
                ));
            }
            if let language_core::cast_form::CastForm::Entry(entry) = cast.form
                && entry.kind == language_core::cast_form::CastEntryKind::Keep
                && let Some(ValueType::Scalar(scalar, qualification)) = operand.result
                && !qualification.domains.is_empty()
                && let Some(application) = self.cast_application(&cast, scalar)
            {
                if !qualification.domains.contains(application.instance) {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        "domain keep must match the exact application",
                    ));
                }
                return Ok(operand);
            }
            if let language_core::cast_form::CastForm::Entry(entry) = cast.form
                && entry.kind == language_core::cast_form::CastEntryKind::Remove
                && let Some(ValueType::Scalar(scalar, mut qualification)) = operand.result
                && !qualification.domains.is_empty()
            {
                let updated = if let Some(application) = self.cast_application(&cast, scalar) {
                    qualification.domains.without(application.instance)
                } else {
                    let mut domains = qualification.domains;
                    let cast_name = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(cast.semantic_domain)
                        .last()
                        .map(|segment| segment.as_str(self.context.syntax))
                        .unwrap_or("");
                    let mut removed_any = false;
                    let mut failed = false;
                    let cast_def = self
                        .context
                        .dense_index
                        .expression_slot(handle)
                        .and_then(|slot| self.context.typed.carrier_domain(slot))
                        .or_else(|| {
                            domain_symbol.map(symbol_resolved_trees::side_table::SymbolId::raw)
                        })
                        .and_then(|symbol| self.context.item_for_symbol(symbol))
                        .and_then(|item| match self.context.syntax.items.item(item) {
                            syntax_trees::item::Item::Domain(domain) => Some(domain),
                            _ => None,
                        })
                        .or_else(|| self.context.domain_definition_by_name(cast_name));
                    if let Some(def) = cast_def
                        && def.alias.is_none()
                        && !def.facts.is_empty()
                    {
                        removed_any = true;
                    } else if let Some(def) = cast_def
                        && def.alias.is_some()
                    {
                        let mut queue = vec![def];
                        let mut seen = Vec::new();
                        while let Some(current) = queue.pop() {
                            if seen.contains(&current.name.source_span()) {
                                continue;
                            }
                            seen.push(current.name.source_span());
                            if let Some(alias) = current.alias.as_ref() {
                                for constituent in &alias.constituents {
                                    let parts = self
                                        .context
                                        .syntax
                                        .items
                                        .identifier_path_members(*constituent);
                                    let joined = parts
                                        .iter()
                                        .map(|segment| segment.as_str(self.context.syntax))
                                        .collect::<Vec<_>>()
                                        .join("::");
                                    if let Some(next_def) = self.context.domain_for_type(
                                        &joined,
                                        self.context.type_reference_type(current.target_type),
                                    ) {
                                        queue.push(next_def);
                                    } else {
                                        failed = true;
                                        break;
                                    }
                                }
                                if failed {
                                    break;
                                }
                            } else {
                                let selected =
                                    super::super::access::domain_symbol(&self.context, current);
                                if let Some(app) =
                                    self.context.scalar_applications.iter().find(|app| {
                                        Some(app.declaration_symbol().raw()) == selected
                                            && app.carrier == scalar
                                            && app.arguments.is_empty()
                                    })
                                    && let Some(next_domains) = domains.without(app.instance)
                                {
                                    domains = next_domains;
                                    removed_any = true;
                                } else if !current.facts.is_empty() {
                                    removed_any = true;
                                } else {
                                    failed = true;
                                    break;
                                }
                            }
                        }
                    }
                    (removed_any && !failed).then_some(domains)
                };
                let removed_instance = self
                    .cast_application(&cast, scalar)
                    .map(|application| application.instance);
                qualification.domains = updated.ok_or_else(|| {
                    crate::reject(
                        self.machine_id,
                        source,
                        "domain removal must match the exact application",
                    )
                })?;
                let is_deref = matches!(
                    self.context.syntax.expressions.expression(cast.value),
                    ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference
                );
                let borrowed_access = match operand.kind {
                    ExpressionKind::Borrow { access, .. } => Some(access),
                    ExpressionKind::Slot(slot) if !is_deref => self.scope.borrowed_access(slot),
                    _ => None,
                };
                let result = if let Some(access) = borrowed_access {
                    let backing = operand.result.ok_or_else(|| self.index_error())?;
                    let carrier = self
                        .context
                        .intern_scalar_element_record(scalar, crate::body::Qualification::NONE);
                    if let Some(instance) = removed_instance
                        && let Some(application) = self
                            .context
                            .as_mut_or_defer(self.machine_id)?
                            .scalar_applications
                            .iter_mut()
                            .find(|application| application.instance == instance)
                        && !application.borrowed_carriers.contains(&carrier)
                    {
                        application.borrowed_carriers.push(carrier);
                    }
                    let descriptor = self.context.intern_reference_record(
                        self.machine_id,
                        ValueType::plain(scalar),
                        crate::lower::places::borrowed_access(access),
                    )?;
                    let held =
                        ValueType::Record(descriptor, backing.qualification(), Default::default());
                    if matches!(operand.kind, ExpressionKind::Borrow { .. }) {
                        operand.result = Some(held);
                    } else if !self.coerce_reference_field_value(&mut operand, held, source) {
                        return Err(self.index_error());
                    }
                    ValueType::Record(descriptor, qualification, Default::default())
                } else {
                    ValueType::Scalar(scalar, qualification)
                };
                return Ok(Expression::new(
                    ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                    Some(result),
                    source,
                ));
            }
            // Domain exit cast (`as -Domain`), predicate-free domain entry, or identity
            // carrier cast preserves the carrier value.
            return Ok(operand);
        } else if let (Some(from_scalar), Some(to_scalar)) = (
            operand.result.and_then(ValueType::scalar),
            target_type.and_then(ValueType::scalar),
        ) && from_scalar == to_scalar
        {
            // Same scalar carrier with different qualification (e.g. `x as u64` where
            // `x: u64 in Wrapping`) requalifies without an integer width conversion.
            (
                ExpressionKind::Requalify(std::sync::Arc::new(operand)),
                target_type,
            )
        } else if let (Some(from_scalar), Some(to_scalar)) = (
            operand.result.and_then(ValueType::scalar),
            target_type.and_then(ValueType::scalar),
        ) && (matches!(from_scalar, ScalarType::IeeeFloat(_))
            || matches!(to_scalar, ScalarType::IeeeFloat(_)))
        {
            use numerics::arithmetic::ArithmeticDomain;
            use numerics::intrinsics::{NumericIntrinsic, NumericType};
            let float_num_ty = |fmt: IeeeFloatFormat| match fmt {
                IeeeFloatFormat::Binary32 => NumericType::F32,
                IeeeFloatFormat::Binary64 => NumericType::F64,
            };
            let (meaning, established_operand) = match (from_scalar, to_scalar) {
                (ScalarType::Integer(from_int), ScalarType::IeeeFloat(to_fmt)) => {
                    let carrier = semantic_vocabulary::fixed_integer_type(from_int).ok();
                    let meaning = carrier.map(|int_carrier| NumericIntrinsic::Conversion {
                        source: NumericType::Integer(int_carrier),
                        target: float_num_ty(to_fmt),
                        domain: ArithmeticDomain::Exact,
                    });
                    let source_term = ScalarTerm::value(
                        semantic_vocabulary::ValueId::new(1).expect("fixed predicate formal"),
                        ScalarType::Integer(from_int),
                    );
                    let established = Expression::new(ExpressionKind::Establish {
                                    operand: std::sync::Arc::new(operand),
                                    clauses: std::sync::Arc::from([Proposition::IntegerIeeeFloatExact {
                                        source: source_term,
                                        target: to_fmt,
                                    }]),
                                    const_values: std::sync::Arc::from([]),
                                    stated: terminal_check_tables::program::EstablishedCondition::ExactRepresentation(
                                        format!(
                                            "the integer value is exactly representable in {}",
                                            match to_fmt {
                                                IeeeFloatFormat::Binary32 => "f32",
                                                IeeeFloatFormat::Binary64 => "f64",
                                            }
                                        )
                                        .into_boxed_str(),
                                    ),
                                }, Some(ValueType::plain(from_scalar)), source);
                    (meaning, established)
                }
                (ScalarType::IeeeFloat(from_fmt), ScalarType::Integer(to_int)) => {
                    let carrier = semantic_vocabulary::fixed_integer_type(to_int).ok();
                    let meaning = carrier.map(|int_carrier| NumericIntrinsic::Conversion {
                        source: float_num_ty(from_fmt),
                        target: NumericType::Integer(int_carrier),
                        domain: ArithmeticDomain::Exact,
                    });
                    let source_term = ScalarTerm::value(
                        semantic_vocabulary::ValueId::new(1).expect("fixed predicate formal"),
                        ScalarType::IeeeFloat(from_fmt),
                    );
                    let established = Expression::new(ExpressionKind::Establish {
                                    operand: std::sync::Arc::new(operand),
                                    clauses: std::sync::Arc::from([Proposition::IeeeFloatIntegerExact {
                                        source: source_term,
                                        target: to_int,
                                    }]),
                                    const_values: std::sync::Arc::from([]),
                                    stated: terminal_check_tables::program::EstablishedCondition::ExactRepresentation(
                                        Box::from(
                                            "the float value is exactly representable in the target integer",
                                        ),
                                    ),
                                }, Some(ValueType::plain(from_scalar)), source);
                    (meaning, established)
                }
                (ScalarType::IeeeFloat(from_fmt), ScalarType::IeeeFloat(to_fmt)) => {
                    let meaning = Some(NumericIntrinsic::Conversion {
                        source: float_num_ty(from_fmt),
                        target: float_num_ty(to_fmt),
                        domain: ArithmeticDomain::Exact,
                    });
                    (meaning, operand)
                }
                _ => (None, operand),
            };
            let Some(intrinsic) = meaning else {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "unsupported carrier for an exact floating-point cast",
                ));
            };
            let declaration = terminal_semantics::numeric_primitives::float_declaration(intrinsic)
                .map_err(|detail| crate::reject(self.machine_id, source, detail))?;
            // Call obligations are minted before publication fills in the
            // canonical contract. Keep the stronger exactness proof on the
            // operand and give the call its finite and range requirements.
            let requires = terminal_semantics::numeric_primitives::requires(intrinsic)
                .map_err(|detail| crate::reject(self.machine_id, source, detail))?;
            let boundary = self.context.intern_float_operator_boundary(
                declaration,
                vec![ValueType::plain(from_scalar)],
                ValueType::plain(to_scalar),
                requires,
            );
            (
                ExpressionKind::Call {
                    callee: CallTarget::Boundary {
                        boundary,
                        installed_interrupt: None,
                    },
                    arguments: std::sync::Arc::from([established_operand]),
                    proof_arguments: std::sync::Arc::from([]),
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: std::sync::Arc::from([]),
                    forwarded_binders: std::sync::Arc::from([]),
                    designated: None,
                },
                target_type,
            )
        } else {
            (
                ExpressionKind::Cast(std::sync::Arc::new(operand)),
                target_type,
            )
        };
        Ok(Expression::new(kind, effective_result, source))
    }

    fn lower_slice_element_cast(
        &mut self,
        handle: ExpressionHandle,
        cast: &syntax_trees::expression::TableCastExpression,
        entry: language_core::cast_form::CastEntry,
        domain_symbol: Option<symbol_resolved_trees::side_table::SymbolId>,
        mut operand: Expression,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use language_core::cast_form::CastEntryKind;

        // Unwrap a mutable borrow around an already-mutable `CollectionView`/`CollectionSubslice`
        // so `requalify` operates directly on the `ElementView` descriptor.
        if let ExpressionKind::Borrow { place, .. } = operand.kind {
            if let Some(ValueType::Record(view_id, _, _)) = place.result
                && matches!(
                    self.context.records.get(view_id).map(|row| &row.shape),
                    Some(StorageShape::ElementView {
                        access: Some(_),
                        ..
                    })
                )
            {
                operand = std::sync::Arc::unwrap_or_clone(place);
            } else {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "slice-element domain cast requires a borrowed slice",
                ));
            }
        }
        let Some(ValueType::Record(view_record, whole_qual, regions)) = operand.result else {
            return Err(crate::reject(
                self.machine_id,
                source,
                "slice-element domain cast requires a borrowed slice",
            ));
        };
        let Some((element, before_elem_qual, access)) = self
            .context
            .records
            .get(view_record)
            .and_then(|row| match row.shape {
                StorageShape::ElementView {
                    element,
                    qualification,
                    access,
                } => Some((element, qualification, access)),
                _ => None,
            })
        else {
            return Err(crate::reject(
                self.machine_id,
                source,
                "slice-element domain cast requires a borrowed slice",
            ));
        };
        let path = self
            .context
            .syntax
            .expressions
            .identifier_path_members(cast.semantic_domain);
        let raw = path
            .iter()
            .map(|part| part.as_str(self.context.syntax))
            .collect::<Vec<_>>()
            .join("::");
        let elem_scalar = self
            .context
            .records
            .get(element)
            .and_then(|row| match row.shape {
                StorageShape::PrimitiveScalar { scalar_type, .. } => Some(scalar_type),
                _ => None,
            });
        let elem_carrier = match elem_scalar {
            Some(scalar) => ValueType::plain(scalar),
            None => ValueType::record(element),
        };
        let direct_symbol = domain_symbol.or_else(|| {
            self.context
                .dense_index
                .expression_slot(handle)
                .and_then(|slot| self.context.typed.carrier_domain(slot))
                .and_then(symbol_resolved_trees::side_table::SymbolId::new)
        });
        let (resolved_symbol, definition) = if let Some(symbol) = direct_symbol
            && let Some(item) = self.context.item_for_symbol(symbol.raw())
            && let syntax_trees::item::Item::Domain(domain) = self.context.syntax.items.item(item)
        {
            (Some(symbol), Some(domain))
        } else if let Some(def) =
            super::super::access::carrier_domain(&self.context, elem_carrier, &raw)
                .or_else(|| self.context.domain_definition_by_name(&raw))
        {
            let symbol = direct_symbol.or_else(|| {
                super::super::access::domain_symbol(&self.context, def)
                    .and_then(symbol_resolved_trees::side_table::SymbolId::new)
            });
            (symbol, Some(def))
        } else {
            (direct_symbol, None)
        };
        let Some(definition) = definition else {
            return Err(crate::reject(
                self.machine_id,
                source,
                format!("undeclared domain `{raw}` in slice-element cast"),
            ));
        };
        if entry.kind == CastEntryKind::Remove
            && definition
                .access_policy
                .as_deref()
                .and_then(|policy| super::super::access::policy_plan(&self.context, policy))
                .is_some_and(|plan| plan.auto_cleanup.is_some() || !plan.consumers.is_empty())
        {
            return Err(crate::reject(
                self.machine_id,
                source,
                "cannot remove a consumer-restricted or cleanup domain from a slice element",
            ));
        }

        let mut elem_qual = before_elem_qual;

        // Resolve the exact element domain instance(s) on the element carrier.
        let mut instances: Vec<crate::body::DomainInstance> = Vec::new();
        let routed = {
            let ctx = self.context.as_mut_or_defer(self.machine_id)?;
            super::super::access::application_for_definition(
                ctx,
                self.machine_id,
                definition,
                Some(elem_carrier),
                entry.kind != CastEntryKind::Remove,
                cast.semantic_domain_arguments,
                self.spec_type_args,
            )?
        };
        if !routed.is_empty() {
            instances.extend(routed.members());
        } else if let Some(scalar) = elem_scalar {
            if let Some(symbol) = resolved_symbol {
                let nominal = self.context.scalar_nominal_with_ancestors(
                    self.machine_id,
                    scalar,
                    symbol,
                    cast.semantic_domain_arguments,
                )?;
                if !nominal.is_empty() {
                    instances.extend(nominal);
                }
            }
            if instances.is_empty() {
                if let Some(app) = self.cast_application(cast, scalar) {
                    instances.push(app.instance);
                } else if !definition.facts.is_empty()
                    && definition.access_policy.is_none()
                    && definition.alias.is_none()
                    && let Some(symbol) =
                        super::super::access::domain_symbol(&self.context, definition)
                    && self
                        .context
                        .domain_target_matches_scalar(definition, symbol, scalar)
                    && let Some(arguments) = self
                        .context
                        .literal_arguments(cast.semantic_domain_arguments)
                {
                    let clauses = super::super::contracts::lower_domain_entry_clauses(
                        &self.context,
                        self.machine_id,
                        self.spec_type_args,
                        definition,
                        scalar,
                        Vec::new(),
                    )?;
                    if !clauses.is_empty() {
                        let declaration =
                            symbols::SymbolHandle::from_arena_index(symbol.saturating_sub(1));
                        let name = super::super::contracts::format_domain_qualified_name(
                            self.context.syntax,
                            definition,
                        );
                        let instance = if let Some(existing) =
                            self.context.scalar_applications.iter().find(|app| {
                                app.instance.declaration == declaration
                                    && app.name.as_ref() == name.as_str()
                                    && app.arguments == arguments
                                    && app.carrier == scalar
                            }) {
                            existing.instance
                        } else {
                            let ordinal = u32::try_from(self.context.scalar_applications.len() + 1)
                                .map_err(|_| super::super::access::unsupported(self.machine_id))?;
                            let instance = crate::body::DomainInstance {
                                declaration,
                                identity: semantic_vocabulary::SemanticDomainId(ordinal),
                            };
                            self.context
                                .as_mut_or_defer(self.machine_id)?
                                .scalar_applications
                                .push(crate::qualifications::ScalarApplication {
                                    borrowed_carriers: Vec::new(),
                                    instance,
                                    name: std::sync::Arc::from(name),
                                    arguments,
                                    carrier: scalar,
                                    clauses,
                                });
                            instance
                        };
                        instances.push(instance);
                    }
                }
            }
        } else if let Some(symbol) = resolved_symbol
            && let Some(instance) = self.context.nominal_instance(
                self.machine_id,
                element,
                symbol,
                cast.semantic_domain_arguments,
                self.spec_type_args,
            )?
        {
            instances.push(instance);
        }

        if instances.is_empty() {
            return Err(crate::reject(
                self.machine_id,
                source,
                format!("unsupported slice-element domain cast `{raw}`"),
            ));
        }

        match entry.kind {
            CastEntryKind::Keep => {
                if !instances
                    .iter()
                    .all(|&instance| elem_qual.domains.contains(instance))
                {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        "slice-element keep must match an active element domain",
                    ));
                }
                return Ok(operand);
            }
            CastEntryKind::Remove => {
                for instance in instances {
                    elem_qual.domains = elem_qual.domains.without(instance).ok_or_else(|| {
                        crate::reject(
                            self.machine_id,
                            source,
                            "slice-element removal must match an active element domain",
                        )
                    })?;
                }
            }
            CastEntryKind::Add => {
                let leaf = *instances.last().expect("non-empty instances");
                for &ancestor in &instances[..instances.len() - 1] {
                    if !elem_qual.domains.contains(ancestor) {
                        elem_qual.domains = elem_qual.domains.with(ancestor).ok_or_else(|| {
                            crate::reject(
                                self.machine_id,
                                source,
                                "invalid slice-element domain addition",
                            )
                        })?;
                    }
                }
                elem_qual.domains = elem_qual.domains.with(leaf).ok_or_else(|| {
                    crate::reject(
                        self.machine_id,
                        source,
                        "invalid slice-element domain addition",
                    )
                })?;
            }
        }

        let slot_borrow_access = if access.is_none()
            && let ExpressionKind::Slot(slot) = operand.kind
        {
            self.scope.borrowed_access(slot)
        } else {
            None
        };
        if let Some(ref_access) = slot_borrow_access {
            let structural_access = crate::lower::places::borrowed_access(ref_access);
            let before_view = self.context.intern_collection_view_record(
                element,
                before_elem_qual,
                structural_access,
            );
            operand = Expression::new(
                ExpressionKind::CollectionView {
                    base: std::sync::Arc::new(operand),
                    access: ref_access,
                    element,
                    contract: None,
                },
                Some(ValueType::Record(before_view, whole_qual, regions)),
                source,
            );
        }
        let effective_access =
            access.or_else(|| slot_borrow_access.map(crate::lower::places::borrowed_access));
        let new_view = if let Some(structural_access) = effective_access {
            self.context
                .intern_collection_view_record(element, elem_qual, structural_access)
        } else {
            self.context
                .intern_unborrowed_slice_record(element, elem_qual)
        };

        Ok(Expression::new(
            ExpressionKind::Requalify(std::sync::Arc::new(operand)),
            Some(ValueType::Record(new_view, whole_qual, regions)),
            source,
        ))
    }
}
