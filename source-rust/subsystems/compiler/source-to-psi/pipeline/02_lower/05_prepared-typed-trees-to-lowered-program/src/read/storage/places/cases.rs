#![deny(clippy::wildcard_enum_match_arm)]

use super::members::foreign;
use super::*;

impl Program<'_> {
    pub(in crate::read) fn read_cpu_feature(
        &self,
        id: MachineId,
        target: SymbolHandle,
        architecture: language_core::cpu_features::CpuFeatureArchitecture,
        arguments: &[ExpressionHandle],
        source: crate::SourceOrigin,
    ) -> Checked<language_core::cpu_features::CpuFeature> {
        use language_core::cpu_features::CpuFeature;
        let refusal = || {
            crate::reject(
                id,
                source,
                "CPU feature query requires a case of its ISA's Feature type",
            )
        };
        let [argument] = arguments else {
            return Err(refusal());
        };
        let (_, entry) = self.declaration(id, target)?;
        let Some([parameter]) = self.typed.state_parameters(entry).as_array() else {
            return Err(refusal());
        };
        let definition = self
            .typed
            .closed_data_definition(parameter.type_reference)
            .ok_or_else(refusal)?;
        let symbol = self.named_case(*argument).ok_or_else(refusal)?;
        let case = self
            .typed
            .data_members(definition)
            .iter()
            .filter_map(|member| member.as_variant())
            .find(|case| case.symbol == symbol && self.typed.data_payload_fields(case).is_empty())
            .ok_or_else(refusal)?;
        CpuFeature::from_source_case(architecture, case.name.as_str()).ok_or_else(refusal)
    }

    /// The case an expression names when it stands where a case is
    /// expected: a name path that resolves to a case symbol, or a case
    /// literal with no payload operand. Stage 01 writes the right operand of
    /// `subject in S::C` and a pattern head as the former and a payload-free
    /// `S::C` value as the latter.
    pub(in crate::read) fn named_case(&self, handle: ExpressionHandle) -> Option<SymbolHandle> {
        if !handle.is_valid() {
            return None;
        }
        let is_case = |symbol: SymbolHandle| {
            symbol.is_valid() && self.typed.symbols.get(symbol).kind == SymbolKind::Variant
        };
        let symbol = match self.typed.expression_table.expression(handle) {
            // A path names the declaration its last segment resolves to
            // (`symbol`). `head_symbol` is its first segment's: the sum in
            // `Packet::Alpha`, which is how a data `requires` holds the case
            // of `self in Packet::Alpha`. The head is asked only when the
            // last segment's symbol is no case, for a path resolved by its
            // head alone.
            ExpressionNode::Name(path) if !path.static_application.is_valid() => {
                if is_case(path.symbol) {
                    path.symbol
                } else {
                    path.head_symbol
                }
            }
            ExpressionNode::Name(_) => return None,
            ExpressionNode::StructLiteral(literal) => {
                if !literal.fields.is_empty() {
                    return None;
                }
                literal.case_symbol?
            }
            ExpressionNode::MachineValue(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::Match(_)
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
            | ExpressionNode::Integer(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_) => return None,
        };
        is_case(symbol).then_some(symbol)
    }

    /// `subject in S::C`: the subject, read once, and the case's position in
    /// the subject's own sum type. Equality has its own value-comparison
    /// admission; membership does not ask for Equatable.
    pub(in crate::read) fn case_test(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        subject: ExpressionHandle,
        case: SymbolHandle,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let subject = self.expression(id, slots, subject, None)?;
        let subject = self.observed(id, subject, None)?;
        let Some(record) = self.opened(id, subject.result, Access::Read)? else {
            return Err(crate::reject(
                id,
                source,
                "case test of a value that is not a sum",
            ));
        };
        let case = self.case_position(id, record, case)?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::IsCase {
                subject: Box::new(subject),
                case,
            },
            result: Some(ValueType::Scalar(ScalarType::Boolean, Qualification::NONE)),
            source,
        })
    }

    pub(in crate::read) fn names_domain(&self, pattern: &TableDestructurePattern) -> bool {
        let expressions = &self.typed.expression_table;
        expressions.expression_is_valid(pattern.head)
            && expressions
                .name_path_node(pattern.head)
                .is_some_and(|name| {
                    !name.static_application.is_valid()
                        && self.typed.domain_definition(name.symbol).is_some()
                })
    }

    /// Field tests and the optional guard can reject an otherwise matching
    /// shape. Resolution already assembled their ordered Boolean condition.
    pub(in crate::read) fn has_pattern_predicate(&self, pattern: &TableDestructurePattern) -> bool {
        self.names_domain(pattern)
            || pattern.guard.is_valid()
            || self
                .typed
                .expression_table
                .match_fields(pattern.fields)
                .iter()
                .any(|field| matches!(field.action, MatchFieldAction::Equal(_)))
    }

    /// Preserve the checked projected-equality condition as an ordinary
    /// expression. It will execute only after lowering selects this case.
    pub(in crate::read) fn case_selector(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        record: Opened,
        pattern: &TableDestructurePattern,
        subject: &Expression,
        at: SourceOrigin,
    ) -> Checked<CaseSelector> {
        let case = self.case_pattern(id, record, pattern, at)?;
        let condition = self.expression(
            id,
            slots,
            pattern.condition,
            Some(ValueType::plain(ScalarType::Boolean)),
        )?;
        let conditional = self.has_pattern_predicate(pattern);
        if !conditional
            && !crate::read::expressions::same_computation(
                &condition,
                &crate::read::dispatch::case_condition(subject, case),
            )
        {
            return Err(foreign(
                id,
                "case pattern whose condition is not its case test",
            ));
        }
        Ok(CaseSelector {
            case,
            condition: conditional.then(|| Box::new(condition)),
        })
    }

    /// The case a destructuring pattern selects in the sum `record`, after
    /// checking its nominal head and exact payload roster. A field may bind,
    /// waive, or test its projected value. The condition is read separately
    /// by `case_selector`; a binding has no node of its own because stage 01
    /// replaces each use of it by the payload member it names. The
    /// pattern must name every payload field unless it ends in `..`;
    /// frozen typed trees retain the roster, not a coverage verdict, so
    /// this reader checks that rule before lowering the binding.
    ///
    /// A pattern that lists payload fields and names one twice, or misses
    /// one without `..`, is wrong in every program and rejected at `at`:
    /// "Named patterns account for every field once" (patterns.md, "Data and
    /// case decomposition"). A pattern that lists none may be a case named as
    /// a value, which this reader does not tell apart, and stays refused.
    pub(in crate::read) fn case_pattern(
        &mut self,
        id: MachineId,
        record: Opened,
        pattern: &TableDestructurePattern,
        at: SourceOrigin,
    ) -> Checked<usize> {
        let unserved = |what| refuse_at(id, Unserved::Transition(what));
        let application = if pattern.application_type.is_valid() {
            pattern.application_type
        } else if pattern.head.is_valid()
            && let ExpressionNode::StructLiteral(literal) =
                self.typed.expression_table.expression(pattern.head)
        {
            literal.application_type
        } else {
            Default::default()
        };
        self.check_pattern_carrier(id, application, record, at)?;
        if !pattern.proof_selectors.is_empty() {
            return Err(unserved("pattern with proof selectors"));
        }
        let Some(symbol) = self.named_case(pattern.head) else {
            return Err(crate::reject(id, at, "pattern head that is not a case"));
        };
        let case = self.case_position(id, record, symbol)?;
        let payload = self.source(id, record.record())?.cases[case].1.len();
        let mut seen = vec![false; payload];
        // The case's erased payload fields are payload fields a pattern
        // accounts for too, but only by waiving: there is nothing to bind.
        let erased: Vec<usize> = self
            .data_type(id, record.record())?
            .erased
            .iter()
            .enumerate()
            .filter(|(_, erased)| erased.case == Some(case))
            .map(|(position, _)| position)
            .collect();
        let mut erased_seen = vec![false; erased.len()];
        let listed = self.typed.expression_table.match_fields(pattern.fields);
        for field in listed {
            match field.component {
                language_core::PatternComponent::Fields => {}
                language_core::PatternComponent::Case => {
                    return Err(crate::reject(id, at, "pattern that binds its case"));
                }
            }
            match &field.action {
                MatchFieldAction::Bind(_)
                | MatchFieldAction::Waive
                | MatchFieldAction::Equal(_) => {}
            }
            if !field.field_symbol.is_valid() {
                return Err(foreign(id, "pattern field without a symbol"));
            }
            if let Some(position) = self.erased_member(id, record.record(), field.field_symbol)?
                && let Some(slot) = erased.iter().position(|candidate| *candidate == position)
                && matches!(field.action, MatchFieldAction::Waive)
            {
                if std::mem::replace(&mut erased_seen[slot], true) {
                    return Err(crate::reject(
                        id,
                        at,
                        format!(
                            "this pattern names the payload field `{}` twice: a case pattern \
                             names each payload field once",
                            field.member.as_str()
                        ),
                    ));
                }
                continue;
            }
            let position = match self.member_of(id, record, field.field_symbol)? {
                Member::Payload { case: owner, field } if owner == case => field,
                Member::Payload { .. } | Member::Field(_) => {
                    return Err(crate::reject(
                        id,
                        at,
                        "pattern names a field of another case",
                    ));
                }
            };
            if std::mem::replace(&mut seen[position], true) {
                return Err(crate::reject(
                    id,
                    at,
                    format!(
                        "this pattern names the payload field `{}` twice: a case pattern names \
                         each payload field once",
                        field.member.as_str()
                    ),
                ));
            }
        }
        if !pattern.has_rest && (seen.contains(&false) || erased_seen.contains(&false)) {
            if listed.is_empty() {
                return Err(crate::reject(id, at, "pattern misses a payload field"));
            }
            return Err(crate::reject(
                id,
                at,
                "this pattern leaves a payload field out without `..`: a case pattern mentions \
                 every payload field, or ends in `..` to waive the rest",
            ));
        }
        Ok(case)
    }
}
