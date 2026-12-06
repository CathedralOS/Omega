use super::*;
use semantic_vocabulary::IntegerValue;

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
                return Err(crate::publication::identity(
                    id,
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
        let source = crate::SourceOrigin::of(self.typed.expression_table.source_span(argument));
        if let ExpressionNode::Borrow(borrow) = self.typed.expression_table.expression(argument)
            && borrow.access != language_core::ReferenceAccess::Shared
        {
            return Err(crate::reject(
                id,
                source,
                "logical byte observation requires a shared borrow",
            ));
        }
        // Honest Unsupported: partial-range byte observations (`&buf[start..end]`) are not yet
        // supported in logical clauses.
        let subject = crate::source_state::byte_predicates::whole_byte_observation_subject(
            self.typed, argument,
        )
        .ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Contract("logical byte observation requires a shared exact whole view"),
            )
        })?;
        let Some((root, path, value_type)) = self.projected(id, scope, subject)? else {
            return Err(crate::reject(
                id,
                source,
                "byte predicate of something that is not storage",
            ));
        };
        let ValueType::Record(row, _, _) = value_type else {
            return Err(crate::reject(
                id,
                source,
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
                    return Err(crate::reject(id, source, "byte array is not readable"));
                };
                let (element, qualification, _) = self.array_element(id, array)?;
                matches!(self.storage_value_type(id, element, qualification)?,
                    ValueType::Scalar(ScalarType::Integer(integer), _) if integer.bits() == Some(8)
                    && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && !integer.is_address())
            }
            _ => false,
        };
        if !valid {
            return Err(crate::reject(
                id,
                source,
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
        let identity = |what: &'static str| crate::publication::identity(id, what);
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
            return Err(identity(
                "float comparison in a contract cannot use a receiver, evidence arguments or another call selection",
            ));
        }
        let meaning = self
            .typed
            .numeric_intrinsic_execution(call.target_symbol)
            .ok_or_else(|| identity("numeric predicate lost its exact declaration meaning"))?;
        let signature = meaning
            .signature()
            .ok_or_else(|| identity("numeric predicate has no complete scalar signature"))?;
        let operand = ScalarType::from_numeric_type(signature.operand)
            .filter(|operand| matches!(operand, ScalarType::IeeeFloat(_)))
            .ok_or_else(|| identity("numeric predicate has no permanent float format"))?;
        let arguments = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        let [left_expr, right_expr] = arguments else {
            return Err(identity("float comparison needs exactly two arguments"));
        };
        let (left, left_type) = self
            .clause_term(id, scope, *left_expr, ClauseUse::Scalar(Some(operand)))?
            .scalar(id)?;
        let (right, right_type) = self
            .clause_term(id, scope, *right_expr, ClauseUse::Scalar(Some(operand)))?
            .scalar(id)?;
        if left_type != ValueType::plain(operand) || right_type != ValueType::plain(operand) {
            let source =
                crate::SourceOrigin::of(self.typed.expression_table.source_span(*left_expr));
            return Err(crate::reject(
                id,
                source,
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
            ExpressionNode::Call(call) if call.authored_operator.is_some() => {
                use language_core::operator_spelling::OperatorSpelling;
                let spelling = call.authored_operator.unwrap();
                let arguments = table.expression_handles(call.arguments);
                match arguments {
                    [operand] => {
                        text.push_text(spelling.symbol());
                        text.push_text("(");
                        self.write_clause_text(slots, *operand, text);
                        text.push_text(")");
                    }
                    [collection, index] if spelling == OperatorSpelling::Index => {
                        self.write_clause_text(slots, *collection, text);
                        text.push_text("[");
                        self.write_clause_text(slots, *index, text);
                        text.push_text("]");
                    }
                    [collection, start, end] if spelling == OperatorSpelling::Range => {
                        self.write_clause_text(slots, *collection, text);
                        text.push_text("[");
                        self.write_clause_text(slots, *start, text);
                        text.push_text("..");
                        self.write_clause_text(slots, *end, text);
                        text.push_text("]");
                    }
                    [left, right] => {
                        self.write_clause_text(slots, *left, text);
                        text.push_text(" ");
                        text.push_text(spelling.symbol());
                        text.push_text(" ");
                        self.write_clause_text(slots, *right, text);
                    }
                    _ => unreachable!("typed operator retains its operand count"),
                }
            }
            // Retain the type argument and static receiver in the diagnostic.
            // The callee display shared with runtime calls prints receiver
            // methods with a dot and package-qualified targets with "::".
            ExpressionNode::Call(call) if self.typed.symbols.fixed_core_declaration_for_symbol(call.target_symbol)
                    == Some(symbols::FixedCoreDeclaration::Identity)
                || self.mathematical_definition(call.target_symbol).is_some()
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
            ValueType::Scalar(..) => Err(crate::reject(
                id,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "builtin operator on a value with a declared domain in a clause",
            )),
            _ => Err(crate::publication::identity(
                id,
                "non-scalar clause operand",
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
                ExpressionNode::Unary(unary) => pending.push(unary.operand),
                ExpressionNode::Binary(binary) => pending.extend([binary.left, binary.right]),
                ExpressionNode::Match(matched) => {
                    pending.extend(table.match_arms(matched.arms).iter().map(|arm| arm.value));
                }
                _ => {}
            }
        }
        false
    }

    /// A comparison between mathematical integers or rationals, distributing
    /// over guarded value `match` expressions so each arm's condition and
    /// earlier arm failures guard its pattern and body terms during formation.
    pub(super) fn mathematical_comparison(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        comparison: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
    ) -> Checked<Proposition> {
        if left.is_valid()
            && let ExpressionNode::Match(matched) = self.typed.expression_table.expression(left)
        {
            return self
                .mathematical_match_comparison(id, scope, comparison, left, *matched, right, true);
        }
        if right.is_valid()
            && let ExpressionNode::Match(matched) = self.typed.expression_table.expression(right)
        {
            return self.mathematical_match_comparison(
                id, scope, comparison, right, *matched, left, false,
            );
        }
        if self.is_rational_expression(left) || self.is_rational_expression(right) {
            return self.rational_comparison(id, scope, comparison, left, right);
        }
        let left = self
            .clause_term(id, scope, left, ClauseUse::Integer)?
            .integer(id)?;
        let right = self
            .clause_term(id, scope, right, ClauseUse::Integer)?
            .integer(id)?;
        mathematical_relation(comparison, left, right, id)
    }

    fn mathematical_match_comparison(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        comparison: BinaryOperator,
        match_expr: ExpressionHandle,
        matched: crate::source_state::expression::TableMatchExpression,
        other: ExpressionHandle,
        match_on_left: bool,
    ) -> Checked<Proposition> {
        use crate::source_state::expression::{MatchPattern, ValueCaptureOwner};
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let table = &self.typed.expression_table;
        let &[subject_capture] = table.match_captures(matched) else {
            return Err(unserved("mathematical match requires a single subject"));
        };
        if !table.contains_value_capture(subject_capture) {
            return Err(crate::publication::identity(
                id,
                "mathematical match without its subject",
            ));
        }
        let capture = table.value_capture(subject_capture);
        if capture.owner != ValueCaptureOwner::Match || capture.definition != match_expr {
            return Err(crate::publication::identity(
                id,
                "mathematical match without its subject",
            ));
        }
        let subject = capture.subject;
        let arms = table.match_arms(matched.arms);
        let match_source = crate::SourceOrigin::of(table.source_span(match_expr));
        if arms.is_empty() {
            return Err(crate::reject(id, match_source, "empty mathematical match"));
        }
        let mut prior_failures: Vec<Proposition> = Vec::new();
        let mut arm_clauses: Vec<Proposition> = Vec::with_capacity(arms.len());
        let mut exhaustive = false;
        let mut covered_true = false;
        let mut covered_false = false;
        for arm in arms {
            let pattern = match table.match_patterns(arm.patterns) {
                [] => MatchPattern::Wildcard,
                [pattern] => *pattern,
                _ => {
                    return Err(unserved("mathematical match arm requires a single pattern"));
                }
            };
            let (mut arm_cond, mut arm_failure) = match pattern {
                MatchPattern::Wildcard => (Proposition::Truth, Proposition::Falsehood),
                MatchPattern::Value(pattern_expr) => {
                    if let ExpressionNode::Boolean(expected) = table.expression(pattern_expr) {
                        let subject_clause = self.clause(id, scope, subject)?;
                        if *expected {
                            covered_true = true;
                            let fail = negated(subject_clause.clone());
                            (subject_clause, fail)
                        } else {
                            covered_false = true;
                            let cond = negated(subject_clause.clone());
                            (cond, subject_clause)
                        }
                    } else {
                        let cond = self.match_value_equality(id, scope, subject, pattern_expr)?;
                        let fail = negated(cond.clone());
                        (cond, fail)
                    }
                }
                MatchPattern::Destructure(_) => {
                    return Err(unserved(
                        "mathematical match does not support destructuring patterns",
                    ));
                }
            };
            if arm.guard.is_valid() {
                let guard = self.clause(id, scope, arm.guard)?;
                arm_cond = if arm_cond == Proposition::Truth {
                    guard
                } else {
                    canonical::conjunction(vec![arm_cond, guard], id)?
                };
                arm_failure = negated(arm_cond.clone());
            } else if matches!(pattern, MatchPattern::Wildcard) || (covered_true && covered_false) {
                exhaustive = true;
            }
            let body = if match_on_left {
                self.mathematical_comparison(id, scope, comparison, arm.value, other)?
            } else {
                self.mathematical_comparison(id, scope, comparison, other, arm.value)?
            };
            let mut guarded = if arm_cond == Proposition::Truth {
                body
            } else {
                Proposition::Implication {
                    premise: Box::new(arm_cond),
                    conclusion: Box::new(body),
                }
            };
            for failure in prior_failures.iter().rev() {
                guarded = Proposition::Implication {
                    premise: Box::new(failure.clone()),
                    conclusion: Box::new(guarded),
                };
            }
            arm_clauses.push(guarded);
            if arm_failure == Proposition::Falsehood {
                break;
            }
            prior_failures.push(arm_failure);
        }
        if !exhaustive {
            return Err(crate::reject(
                id,
                match_source,
                "mathematical match must be exhaustive",
            ));
        }
        canonical::conjunction(arm_clauses, id)
    }

    fn match_value_equality(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        subject: ExpressionHandle,
        pattern: ExpressionHandle,
    ) -> Checked<Proposition> {
        if self.mathematical(subject)
            || self.mathematical(pattern)
            || (self.wholly_anonymous(subject) && self.wholly_anonymous(pattern))
        {
            return self.mathematical_comparison(
                id,
                scope,
                BinaryOperator::Equal,
                subject,
                pattern,
            );
        }
        let ((left, left_type), (right, right_type)) = if self.wholly_anonymous(subject) {
            let right = self
                .clause_term(id, scope, pattern, ClauseUse::Scalar(None))?
                .scalar(id)?;
            (
                self.clause_term(id, scope, subject, ClauseUse::Scalar(right.1.scalar()))?
                    .scalar(id)?,
                right,
            )
        } else {
            let left = self
                .clause_term(id, scope, subject, ClauseUse::Scalar(None))?
                .scalar(id)?;
            let expected = if self.wholly_anonymous(pattern) {
                left.1.scalar()
            } else {
                None
            };
            let right = self
                .clause_term(id, scope, pattern, ClauseUse::Scalar(expected))?
                .scalar(id)?;
            (left, right)
        };
        let left_type = self.clause_operand_type(id, left_type)?;
        let right_type = self.clause_operand_type(id, right_type)?;
        if left_type != right_type
            && let (Some(_), Some(_)) = (left_type.as_integer(), right_type.as_integer())
        {
            let embedded = |term| {
                IntegerMathTerm::embed(term).ok_or_else(|| {
                    crate::publication::identity(id, "embed of a value that is not an integer")
                })
            };
            return mathematical_relation(
                BinaryOperator::Equal,
                embedded(left)?,
                embedded(right)?,
                id,
            );
        }
        if left_type != right_type {
            let source = crate::SourceOrigin::of(self.typed.expression_table.source_span(pattern));
            return Err(crate::reject(
                id,
                source,
                "match pattern type differs from subject",
            ));
        }
        canonical::equal(left, right, id)
    }

    /// Whether `expression` contains mathematical rational division `/` or an
    /// unsuffixed decimal literal outside integer-only subterms (`%`, calls).
    fn is_rational_expression(&self, expression: ExpressionHandle) -> bool {
        let table = &self.typed.expression_table;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                continue;
            }
            match table.expression(expression) {
                ExpressionNode::Binary(binary) => {
                    if binary.operator == BinaryOperator::Divide {
                        return true;
                    }
                    if matches!(
                        binary.operator,
                        BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply
                    ) {
                        pending.extend([binary.left, binary.right]);
                    }
                }
                ExpressionNode::Unary(unary) => pending.push(unary.operand),
                ExpressionNode::Float(literal) if literal.landing().is_none() => return true,
                ExpressionNode::Match(matched) => {
                    pending.extend(table.match_arms(matched.arms).iter().map(|arm| arm.value));
                }
                _ => {}
            }
        }
        false
    }

    /// Exact rational comparison (`numeric_values.md#mathematical-division`):
    /// cross-multiplies exact `(numer, denom)` pairs over `IntegerMathTerm`
    /// and retains a nonzero-divisor formation obligation for every divisor.
    fn rational_comparison(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        comparison: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
    ) -> Checked<Proposition> {
        let mut divisors = Vec::new();
        let left = self.rational_clause_term(id, scope, left, &mut divisors)?;
        let right = self.rational_clause_term(id, scope, right, &mut divisors)?;
        let mul = |a: IntegerMathTerm, b: IntegerMathTerm| {
            let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
            if a == one {
                return b;
            }
            if b == one {
                return a;
            }
            if let (IntegerMathTerm::IntegerLiteral(la), IntegerMathTerm::IntegerLiteral(lb)) =
                (&a, &b)
                && let Some(product) = la.magnitude().checked_mul(lb.magnitude())
            {
                let negative = product != 0 && (la.negative() ^ lb.negative());
                if let Ok(lit) = semantic_vocabulary::IntegerMathLiteral::new(negative, product) {
                    return IntegerMathTerm::IntegerLiteral(lit);
                }
            }
            IntegerMathTerm::Multiply(Box::new(a), Box::new(b))
        };
        let lhs = mul(left.numer, right.denom.clone());
        let rhs = mul(right.numer, left.denom.clone());
        let denom_product = mul(left.denom, right.denom);
        let relation = match comparison {
            BinaryOperator::Equal | BinaryOperator::NotEqual => {
                mathematical_relation(comparison, lhs, rhs, id)?
            }
            BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                if left.denom_positive && right.denom_positive {
                    mathematical_relation(comparison, lhs, rhs, id)?
                } else {
                    let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
                    let positive_branch = canonical::conjunction(
                        vec![
                            Proposition::IntegerMathLessThan(zero.clone(), denom_product.clone()),
                            mathematical_relation(comparison, lhs.clone(), rhs.clone(), id)?,
                        ],
                        id,
                    )?;
                    let negative_branch = canonical::conjunction(
                        vec![
                            Proposition::IntegerMathLessThan(denom_product, zero),
                            mathematical_relation(flip_order(comparison), lhs, rhs, id)?,
                        ],
                        id,
                    )?;
                    canonical::disjunction(vec![positive_branch, negative_branch], id)?
                }
            }
            _ => {
                return Err(crate::publication::identity(
                    id,
                    "unsupported rational comparison operator",
                ));
            }
        };
        if divisors.is_empty() {
            return Ok(relation);
        }
        let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
        let mut formed = Vec::with_capacity(divisors.len());
        for divisor in divisors {
            let guard = IntegerMathTerm::Quotient(Box::new(zero.clone()), Box::new(divisor));
            formed.push(Proposition::IntegerMathEqual(guard.clone(), guard));
        }
        Ok(Proposition::Implication {
            premise: Box::new(canonical::conjunction(formed, id)?),
            conclusion: Box::new(relation),
        })
    }

    fn rational_clause_term(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        divisors: &mut Vec<IntegerMathTerm>,
    ) -> Checked<RationalClauseTerm> {
        let unavailable = |what| refuse_at(id, Unserved::Contract(what));
        let typed = self.typed;
        let table = &typed.expression_table;
        if self.wholly_anonymous(expression) {
            let mut operators = Vec::new();
            let evaluated = crate::source_state::closed_numeric::evaluate_anonymous_value::<true>(
                typed,
                expression,
                &[],
                &mut |expr| {
                    let admitted =
                        crate::source_state::closed_numeric::has_anonymous_operator_meaning(
                            typed, expr,
                        );
                    if admitted
                        && typed
                            .expression_table
                            .authored_selection_occurrences(expr)
                            .next()
                            .is_some()
                    {
                        operators.push(expr);
                    }
                    admitted
                },
            )
            .ok_or_else(|| unavailable("anonymous rational without an exact meaning"))?;
            if !operators.is_empty() {
                let owner = self.machine_symbol(id)?;
                self.complete_anonymous_operators(id, owner, &operators)?;
            }
            let big_literal = |value: &bignum::BigInt| {
                value
                    .to_u128()
                    .map(|u| IntegerMathTerm::literal(IntegerValue::Unsigned(u)))
                    .or_else(|| {
                        value
                            .to_i128()
                            .map(|s| IntegerMathTerm::literal(IntegerValue::Signed(s)))
                    })
            };
            let numer = big_literal(evaluated.value.numerator()).ok_or_else(|| {
                unavailable("rational numerator outside mathematical literal support")
            })?;
            let denom = big_literal(evaluated.value.denominator()).ok_or_else(|| {
                unavailable("rational denominator outside mathematical literal support")
            })?;
            return Ok(RationalClauseTerm {
                numer,
                denom,
                denom_positive: true,
            });
        }
        match table.expression(expression) {
            ExpressionNode::Binary(binary)
                if matches!(
                    binary.operator,
                    BinaryOperator::Add
                        | BinaryOperator::Subtract
                        | BinaryOperator::Multiply
                        | BinaryOperator::Divide
                ) =>
            {
                if !matches!(
                    crate::policy::suffix(binary.policy),
                    crate::policy::Suffix::Unwritten
                ) {
                    let source = crate::SourceOrigin::of(table.source_span(expression));
                    return Err(crate::reject(
                        id,
                        source,
                        "policy operator on mathematical rationals",
                    ));
                }
                let left = self.rational_clause_term(id, scope, binary.left, divisors)?;
                let right = self.rational_clause_term(id, scope, binary.right, divisors)?;
                self.complete_contract_operator(
                    id,
                    scope,
                    expression,
                    self.mathematical_operator_operands(),
                )?;
                if binary.operator == BinaryOperator::Divide {
                    divisors.push(right.numer.clone());
                }
                Ok(RationalClauseTerm::apply(binary.operator, left, right))
            }
            _ => {
                let integer = self
                    .clause_term(id, scope, expression, ClauseUse::Integer)?
                    .integer(id)?;
                Ok(RationalClauseTerm {
                    numer: integer,
                    denom: IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
                    denom_positive: true,
                })
            }
        }
    }
}

struct RationalClauseTerm {
    numer: IntegerMathTerm,
    denom: IntegerMathTerm,
    denom_positive: bool,
}

impl RationalClauseTerm {
    fn apply(operator: BinaryOperator, left: Self, right: Self) -> Self {
        let mul = |a: IntegerMathTerm, b: IntegerMathTerm| {
            let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
            if a == one {
                return b;
            }
            if b == one {
                return a;
            }
            if let (IntegerMathTerm::IntegerLiteral(la), IntegerMathTerm::IntegerLiteral(lb)) =
                (&a, &b)
                && let Some(product) = la.magnitude().checked_mul(lb.magnitude())
            {
                let negative = product != 0 && (la.negative() ^ lb.negative());
                if let Ok(lit) = semantic_vocabulary::IntegerMathLiteral::new(negative, product) {
                    return IntegerMathTerm::IntegerLiteral(lit);
                }
            }
            IntegerMathTerm::Multiply(Box::new(a), Box::new(b))
        };
        match operator {
            BinaryOperator::Add => Self {
                numer: IntegerMathTerm::Add(
                    Box::new(mul(left.numer, right.denom.clone())),
                    Box::new(mul(right.numer, left.denom.clone())),
                ),
                denom: mul(left.denom, right.denom),
                denom_positive: left.denom_positive && right.denom_positive,
            },
            BinaryOperator::Subtract => Self {
                numer: IntegerMathTerm::Subtract(
                    Box::new(mul(left.numer, right.denom.clone())),
                    Box::new(mul(right.numer, left.denom.clone())),
                ),
                denom: mul(left.denom, right.denom),
                denom_positive: left.denom_positive && right.denom_positive,
            },
            BinaryOperator::Multiply => Self {
                numer: mul(left.numer, right.numer),
                denom: mul(left.denom, right.denom),
                denom_positive: left.denom_positive && right.denom_positive,
            },
            BinaryOperator::Divide => {
                let mut numer = mul(left.numer, right.denom);
                let mut denom = mul(left.denom, right.numer.clone());
                let denom_positive = if let IntegerMathTerm::IntegerLiteral(lit) = right.numer {
                    if lit.magnitude() == 0 {
                        false
                    } else if lit.negative() {
                        numer = IntegerMathTerm::Subtract(
                            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(0))),
                            Box::new(numer),
                        );
                        denom = IntegerMathTerm::Subtract(
                            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(0))),
                            Box::new(denom),
                        );
                        left.denom_positive
                    } else {
                        left.denom_positive
                    }
                } else {
                    false
                };
                Self {
                    numer,
                    denom,
                    denom_positive,
                }
            }
            _ => unreachable!(),
        }
    }
}

fn flip_order(comparison: BinaryOperator) -> BinaryOperator {
    match comparison {
        BinaryOperator::Less => BinaryOperator::Greater,
        BinaryOperator::LessOrEqual => BinaryOperator::GreaterOrEqual,
        BinaryOperator::Greater => BinaryOperator::Less,
        BinaryOperator::GreaterOrEqual => BinaryOperator::LessOrEqual,
        other => other,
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
        _ => Err(crate::publication::identity(id, "comparison")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{DomainInstance, DomainSet, Qualification};
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{
        TableBorrowExpression, TableIndexedExpression, TableRangeExpression,
    };
    use numeric_literals::IntegerLiteral;
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

    #[test]
    fn clause_operand_type_and_byte_predicate_subject_classify_refusals() {
        let mut typed = TypedTrees::default();
        let zero = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
        let one = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
        let partial_range =
            typed
                .expression_table
                .insert(ExpressionNode::Range(TableRangeExpression {
                    start: zero,
                    end: one,
                    end_inclusive: false,
                }));
        let indexed =
            typed
                .expression_table
                .insert(ExpressionNode::Indexed(TableIndexedExpression {
                    collection: zero,
                    index: partial_range,
                }));
        let mutable_borrow =
            typed
                .expression_table
                .insert(ExpressionNode::Borrow(TableBorrowExpression {
                    access: language_core::ReferenceAccess::Mutable,
                    target: zero,
                }));
        let partial_borrow =
            typed
                .expression_table
                .insert(ExpressionNode::Borrow(TableBorrowExpression {
                    access: language_core::ReferenceAccess::Shared,
                    target: indexed,
                }));

        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).unwrap();
        let plain_bool = ValueType::plain(ScalarType::Boolean);
        assert_eq!(
            program.clause_operand_type(id, plain_bool),
            Ok(ScalarType::Boolean)
        );

        let mut domain_set = DomainSet::EMPTY;
        domain_set = domain_set
            .with(DomainInstance {
                declaration: symbols::SymbolHandle::invalid(),
                identity: Default::default(),
            })
            .unwrap();
        let qualified_bool = ValueType::Scalar(
            ScalarType::Boolean,
            Qualification {
                policy: None,
                domains: domain_set,
            },
        );
        assert_eq!(
            program
                .clause_operand_type(id, qualified_bool)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .clause_operand_type(
                    id,
                    ValueType::Rigid(terminal_check_tables::values::RigidType(0)),
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: symbols::SymbolHandle::invalid(),
            result: ResultTerm::Absent("test"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        assert_eq!(
            program
                .byte_predicate_subject(id, &scope, mutable_borrow)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .byte_predicate_subject(id, &scope, partial_borrow)
                .unwrap_err()
                .reason,
            Unsupported
        );
    }
}
