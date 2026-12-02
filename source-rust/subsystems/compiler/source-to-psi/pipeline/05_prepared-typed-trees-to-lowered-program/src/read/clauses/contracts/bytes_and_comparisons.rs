use super::*;

impl Program<'_> {
    /// A primitive byte predicate of a byte view (`no_nul(self)`,
    /// `valid_utf8(text)`) is decided by the bytes the view shows, so a
    /// clause states the term the checker reconstructs for those bytes:
    /// `ByteSequencePredicate { root, path } == true` over the storage the
    /// argument names (byte_views.md: "An ordinary or boundary shared-byte
    /// argument may satisfy its formal's primitive byte domains from these
    /// reconstructed predicates"). A domain `[u8]::Path requires
    /// no_nul(self)` on a formal `path: @[u8] in Path` is then an entry
    /// requirement over that formal's bytes, which every caller proves under
    /// the exact argument substitution. An argument that names no byte
    /// view's storage is refused.
    pub(super) fn byte_predicate_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        predicate: crate::source_state::byte_predicates::ByteSequencePredicate,
        argument: ExpressionHandle,
    ) -> Checked<Proposition> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let (root, path, value_type) = self.byte_predicate_subject(id, scope, argument)?;
        let ValueType::Record(row, _, _) = value_type else {
            unreachable!("validated byte carrier")
        };
        match self.data_type(id, row)?.shape {
            StorageShape::ByteSequence(_) => {}
            // A fixed array's length is in its type, so the predicate is a
            // statement about its bytes (`fixed_bytes`).
            StorageShape::FixedArray { .. } => {
                return self.fixed_byte_predicate_clause(id, root, path, value_type, predicate);
            }
            _ => {
                return Err(unserved(
                    "byte predicate of something that is not a byte view or a byte array",
                ));
            }
        }
        canonical::equal(
            ScalarTerm::byte_sequence_predicate(predicate, root, path),
            ScalarTerm::Boolean(true),
            id,
        )
    }

    pub(in crate::read) fn byte_predicate_subject(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        argument: ExpressionHandle,
    ) -> Checked<(PlaceId, Vec<CanonicalStructuralPathSegment>, ValueType)> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let subject = crate::source_state::byte_predicates::whole_byte_observation_subject(
            self.typed, argument,
        )
        .ok_or_else(|| unserved("logical byte observation requires a shared exact whole view"))?;
        let Some((root, path, value_type)) = self.projected(id, scope, subject)? else {
            return Err(unserved("byte predicate of something that is not storage"));
        };
        let ValueType::Record(row, _, _) = value_type else {
            return Err(unserved(
                "byte predicate of something that is not a byte carrier",
            ));
        };
        let explicit_loan = matches!(
            self.typed.expression_table.expression(argument),
            ExpressionNode::Borrow(_)
        ) || matches!(
            self.typed.expression_table.expression(argument),
            ExpressionNode::Name(path)
                if scope.slots.iter().any(|slot| {
                    slot.symbol == path.symbol
                        && slot.borrowed == Some(language_core::ReferenceAccess::Shared)
                })
        );
        let valid = match self.data_type(id, row)?.shape {
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
            }) => true,
            StorageShape::ByteSequence(_) if explicit_loan => true,
            StorageShape::FixedArray { .. } if explicit_loan => {
                let Some(array) = self.opened(id, Some(value_type), Access::Read)? else {
                    return Err(unserved("byte array is not readable"));
                };
                let (element, qualification, _) = self.array_element(id, array)?;
                matches!(self.storage_value_type(id, element, qualification)?,
                    ValueType::Scalar(ScalarType::Integer(integer), _) if integer.bits() == Some(8)
                    && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && !integer.is_address())
            }
            _ => false,
        };
        if !valid {
            return Err(unserved(
                "byte predicate requires a byte view or fixed u8 array",
            ));
        }
        self.complete_clause_slice_range(id, scope, argument, value_type)?;
        Ok((root, path, value_type))
    }

    pub(in crate::read) fn complete_clause_slice_range(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        argument: ExpressionHandle,
        value_type: ValueType,
    ) -> Checked<()> {
        let collection = if let ExpressionNode::Borrow(borrow) =
            self.typed.expression_table.expression(argument)
            && let ExpressionNode::Indexed(indexed) =
                self.typed.expression_table.expression(borrow.target)
        {
            // A domain's `self` names the declared logical carrier, which
            // may be unsized. Its actual source type is retained by that
            // declaration; reading it is not executable slice materialization.
            if let Some(subject) = scope.subject
                && let Some(definition) = self.typed.domain_definition(scope.owner)
                && subject.symbol == definition.subject_symbol
                && self
                    .typed
                    .type_reference_table
                    .contains_type_reference(definition.target_type)
                && matches!(
                    self.typed
                        .type_reference_table
                        .type_reference(definition.target_type),
                    crate::source_state::types::TypeReferenceNode::Slice { .. }
                )
                && crate::source_state::domain::domain_subject_reference(
                    self.typed,
                    definition,
                    indexed.collection,
                )
            {
                Some(definition.target_type)
            } else {
                self.structural_operator_operand_reference(id, indexed.collection, value_type)?
            }
        } else {
            None
        };
        let owner = self.contract_operator_owner(id, scope)?;
        self.complete_byte_observation_range(id, owner, argument, collection)
    }

    /// Form the source range of a logical byte observation. The declaration
    /// reader supplies its exact logical carrier; instantiated clauses supply
    /// the actual checked structural operand. Neither call grants membership.
    pub(in crate::read) fn complete_byte_observation_range(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        argument: ExpressionHandle,
        collection: Option<TypeReferenceHandle>,
    ) -> Checked<()> {
        if let ExpressionNode::Borrow(borrow) = self.typed.expression_table.expression(argument)
            && let ExpressionNode::Indexed(indexed) =
                self.typed.expression_table.expression(borrow.target)
            && matches!(
                self.typed.expression_table.expression(indexed.index),
                ExpressionNode::Range(_)
            )
        {
            return self.complete_collection_range_operator(id, owner, borrow.target, collection);
        }
        Ok(())
    }

    /// A selected pure comparison denotes its canonical IEEE predicate. Its
    /// full result contract states equivalence, so this is the same Boolean
    /// meaning rather than a consequence guessed from an operator token.
    pub(super) fn numeric_comparison_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<Option<Proposition>> {
        if self.typed.symbols.sealed_intrinsic(call.target_symbol)
            != Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement)
        {
            return Ok(None);
        }
        let unavailable = |what| refuse_at(id, Unserved::Contract(what));
        self.direct_selection(
            id,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        self.applies_nothing(
            id,
            call.target_symbol,
            call.authored_machine_application,
            &call.machine_arguments,
        )?;
        if call.receiver.is_valid()
            || !call.evidence_arguments.is_empty()
            || call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.build_selection.is_valid()
            || call.static_machine_parameter.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
            || call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Err(unavailable(
                "float comparison in a contract cannot use a receiver, evidence arguments or another call selection",
            ));
        }
        let meaning = self
            .typed
            .numeric_intrinsic_execution(call.target_symbol)
            .ok_or_else(|| unavailable("numeric predicate lost its exact declaration meaning"))?;
        let signature = meaning
            .signature()
            .ok_or_else(|| unavailable("numeric predicate has no complete scalar signature"))?;
        let operand = ScalarType::from_numeric_type(signature.operand)
            .filter(|operand| matches!(operand, ScalarType::IeeeFloat(_)))
            .ok_or_else(|| unavailable("numeric predicate has no permanent float format"))?;
        let arguments = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        let [left, right] = arguments else {
            return Err(unavailable("float comparison needs exactly two arguments"));
        };
        let (left, left_type) = self
            .clause_term(id, scope, *left, ClauseUse::Scalar(Some(operand)))?
            .scalar(id)?;
        let (right, right_type) = self
            .clause_term(id, scope, *right, ClauseUse::Scalar(Some(operand)))?
            .scalar(id)?;
        if left_type != ValueType::plain(operand) || right_type != ValueType::plain(operand) {
            return Err(unavailable(
                "numeric predicate changes its selected carrier or qualification",
            ));
        }
        terminal_semantics::numeric_primitives::comparison_predicate(meaning, left, right)
            .map(Some)
            .map_err(unavailable)
    }

    /// A clause's authored text, each formal left open by position, for
    /// diagnostics. Rendering preserves the authored operation and permits
    /// substitution of the caller's actuals without re-reading source text.
    pub(in crate::read) fn clause_text(
        &self,
        slots: &[Slot],
        expression: ExpressionHandle,
    ) -> ClauseText {
        let mut text = ClauseText {
            source: expression
                .is_valid()
                .then(|| self.typed.expression_table.source_span(expression)),
            ..Default::default()
        };
        self.write_clause_text(slots, expression, &mut text);
        text
    }

    pub(super) fn write_clause_text(
        &self,
        slots: &[Slot],
        expression: ExpressionHandle,
        text: &mut ClauseText,
    ) {
        let table = &self.typed.expression_table;
        if !expression.is_valid() {
            return;
        }
        match table.expression(expression) {
            ExpressionNode::Binary(binary) => {
                self.write_clause_text(slots, binary.left, text);
                text.push_text(" ");
                text.push_text(binary.operator.display_name());
                text.push_text(" ");
                self.write_clause_text(slots, binary.right, text);
            }
            ExpressionNode::Unary(unary) => {
                text.push_text(unary.operator.display_name());
                let grouped = matches!(
                    table.expression(unary.operand),
                    ExpressionNode::Binary(_)
                );
                if grouped { text.push_text("("); }
                self.write_clause_text(slots, unary.operand, text);
                if grouped { text.push_text(")"); }
            }
            ExpressionNode::Member(member) => {
                self.write_clause_text(slots, member.receiver, text);
                text.push_text(&language_core::PLACE_MEMBER_SEPARATOR.to_string());
                text.push_text(member.member.as_str());
            }
            // Retain the type argument and static receiver in the diagnostic.
            // The callee display shared with runtime calls prints receiver
            // methods with a dot and package-qualified targets with "::".
            ExpressionNode::Call(call) if self.typed.symbols.fixed_core_declaration_for_symbol(call.target_symbol)
                    == Some(symbols::FixedCoreDeclaration::Identity)
                || table.name_path_node(call.receiver).is_some_and(|name|
                    self.typed.symbols.symbols().nodes().is_valid(name.symbol)
                    && self.typed.symbols.get(name.symbol).kind == symbols::SymbolKind::TypeParameter) => {
                if call.receiver.is_valid() {
                    self.write_clause_text(slots, call.receiver, text);
                    text.push_text("::");
                }
                text.push_text(call.target.as_str());
                if !call.machine_arguments.is_empty() {
                    text.push_text("::<");
                    for (position, argument) in call.machine_arguments.iter().enumerate() {
                        if position != 0 { text.push_text(", "); }
                        text.push_text(&argument.display_name_in(table));
                    }
                    text.push_text(">");
                }
                text.push_text("(");
                for (position, &argument) in table.expression_handles(call.arguments).iter().enumerate() {
                    if position != 0 { text.push_text(", "); }
                    self.write_clause_text(slots, argument, text);
                }
                text.push_text(")");
            }
            // Proof projections keep the formal inside open, so a call's
            // statement of the clause names its own argument there.
            ExpressionNode::Call(call)
                if self.embeds(call)
                    || self.builtin_call(call, symbols::BuiltinFunction::ContentOld)
                    || self.typed.symbols.sealed_intrinsic(call.target_symbol)
                        == Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement) =>
            {
                text.push_text(call.target.as_str());
                text.push_text("(");
                for (position, argument) in table.expression_handles(call.arguments).iter().enumerate() {
                    if position != 0 { text.push_text(", "); }
                    self.write_clause_text(slots, *argument, text);
                }
                text.push_text(")");
            }
            ExpressionNode::Name(path)
                if path.symbol.is_valid()
                    && !path.reserved_result_of.is_valid()
                    && table.name_path_members(path.members).len() == 1 =>
            {
                match slots.iter().position(|slot| slot.symbol == path.symbol) {
                    Some(position) => text.pieces.push(Piece::Formal(position)),
                    None => text.push_text(&table.display_name(expression)),
                }
            }
            // A case of data as written: `Nat::Succ { prev: n }`.
            ExpressionNode::StructLiteral(literal) => {
                text.push_text(literal.type_name.as_str());
                if let Some(case) = &literal.case_name {
                    text.push_text("::");
                    text.push_text(case.as_str());
                }
                let fields = table.struct_fields(literal.fields);
                if !fields.is_empty() {
                    text.push_text(" { ");
                    for (position, field) in fields.iter().enumerate() {
                        if position != 0 {
                            text.push_text(", ");
                        }
                        text.push_text(field.name.as_str());
                        text.push_text(": ");
                        self.write_clause_text(slots, field.value, text);
                    }
                    text.push_text(" }");
                }
            }
            _ => text.push_text(&table.display_name(expression)),
        }
    }

    pub(super) fn clause_operand_type(
        &self,
        id: MachineId,
        value_type: ValueType,
    ) -> Checked<ScalarType> {
        match value_type {
            ValueType::Scalar(scalar, qualification) if qualification.domains.is_empty() => {
                Ok(scalar)
            }
            ValueType::Scalar(..) => Err(refuse_at(
                id,
                Unserved::Contract(
                    "builtin operator on a value with a declared domain in a clause",
                ),
            )),
            _ => Err(refuse_at(
                id,
                Unserved::Contract("non-scalar clause operand"),
            )),
        }
    }

    /// Whether `call` is the builtin integer embedding applied to one value:
    /// decided by the symbol stage 02 resolved the callee to, never by its
    /// spelling, so a machine a program names `embed` is not one.
    pub(in crate::read) fn embeds(
        &self,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> bool {
        self.builtin_call(call, symbols::BuiltinFunction::IntegerEmbed)
    }

    pub(in crate::read) fn builtin_call(
        &self,
        call: &crate::source_state::expression::TableCallExpression,
        builtin: symbols::BuiltinFunction,
    ) -> bool {
        !call.receiver.is_valid()
            && call.machine_arguments.is_empty()
            && call.evidence_arguments.is_empty()
            && call.target_symbol.is_valid()
            && self
                .typed
                .symbols
                .builtin_function_for_symbol(call.target_symbol)
                == Some(builtin)
    }

    /// Whether `expression` holds an `embed` beneath binary operators only:
    /// what makes the comparison it stands in one between mathematical
    /// integers. An `embed` inside a call's or a cast's operand does not; that
    /// operand is the call's or the cast's to read.
    pub(super) fn mathematical(&self, expression: ExpressionHandle) -> bool {
        if self.is_mathematical_term(expression) {
            return true;
        }
        let table = &self.typed.expression_table;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                continue;
            }
            match table.expression(expression) {
                ExpressionNode::Call(call)
                    if self.embeds(call) || self.integer_math_operation(call).is_some() =>
                {
                    return true;
                }
                ExpressionNode::Binary(binary) => pending.extend([binary.left, binary.right]),
                _ => {}
            }
        }
        false
    }

    /// A comparison between mathematical integers, as the proposition
    /// Terminal Psi keeps for one (`IntegerMathEqual`, `IntegerMathLessThan`,
    /// `IntegerMathLessOrEqual`). `>` and `>=` are the same order read from
    /// the other side, and `!=` is `a < b or b < a`, as for carrier integers.
    /// Domain and data clauses retain the same terms; the lowered-form checker
    /// still proves their formation and establishment in each subject scope.
    pub(super) fn mathematical_comparison(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        comparison: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
    ) -> Checked<Proposition> {
        let left = self
            .clause_term(id, scope, left, ClauseUse::Integer)?
            .integer(id)?;
        let right = self
            .clause_term(id, scope, right, ClauseUse::Integer)?
            .integer(id)?;
        mathematical_relation(comparison, left, right, id)
    }
}

/// `comparison` between two mathematical integers, as the kernel states it:
/// `>` and `>=` are `<` and `<=` swapped, `!=` is the disjunction of the two
/// strict orders, and an equality holds its operands in the vocabulary's
/// order (`validate_canonical_proposition`).
pub(super) fn mathematical_relation(
    comparison: BinaryOperator,
    left: IntegerMathTerm,
    right: IntegerMathTerm,
    id: MachineId,
) -> Checked<Proposition> {
    match comparison {
        BinaryOperator::Equal if left <= right => Ok(Proposition::IntegerMathEqual(left, right)),
        BinaryOperator::Equal => Ok(Proposition::IntegerMathEqual(right, left)),
        BinaryOperator::Less => Ok(Proposition::IntegerMathLessThan(left, right)),
        BinaryOperator::LessOrEqual => Ok(Proposition::IntegerMathLessOrEqual(left, right)),
        BinaryOperator::Greater => Ok(Proposition::IntegerMathLessThan(right, left)),
        BinaryOperator::GreaterOrEqual => Ok(Proposition::IntegerMathLessOrEqual(right, left)),
        BinaryOperator::NotEqual => canonical::disjunction(
            vec![
                Proposition::IntegerMathLessThan(left.clone(), right.clone()),
                Proposition::IntegerMathLessThan(right, left),
            ],
            id,
        ),
        _ => Err(refuse_at(id, Unserved::Contract("comparison"))),
    }
}
