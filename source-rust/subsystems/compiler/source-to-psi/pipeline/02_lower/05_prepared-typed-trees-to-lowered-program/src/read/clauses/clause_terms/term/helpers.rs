use super::*;

impl Program<'_> {
    /// Peel nested `Indexed` selections over an untyped `ArrayLiteral` (one
    /// without a retained `constructed_value_type_reference`), checking bounds,
    /// completing each `[]` contract operator, and retaining formation of every
    /// unselected sibling element. Returns `Ok(None)` when the base collection
    /// is not an untyped `ArrayLiteral`.
    pub(super) fn unpack_untyped_array_index(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        expected_scalar: Option<ScalarType>,
    ) -> Checked<Option<ExpressionHandle>> {
        let table = &self.typed.expression_table;
        let ExpressionNode::Indexed(indexed) = table.expression(expression) else {
            return Ok(None);
        };
        let collection = match table.expression(indexed.collection) {
            ExpressionNode::ArrayLiteral(_)
                if !table
                    .constructed_value_type_reference(indexed.collection)
                    .is_valid() =>
            {
                indexed.collection
            }
            ExpressionNode::Indexed(_) => {
                let Some(inner) =
                    self.unpack_untyped_array_index(id, scope, indexed.collection, None)?
                else {
                    return Ok(None);
                };
                if !matches!(table.expression(inner), ExpressionNode::ArrayLiteral(_))
                    || table.constructed_value_type_reference(inner).is_valid()
                {
                    return Ok(None);
                }
                inner
            }
            _ => return Ok(None),
        };
        let ExpressionNode::ArrayLiteral(elements) = table.expression(collection) else {
            unreachable!("checked above")
        };
        let elements = table.expression_handles(*elements);
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is a carrier"),
        );
        let (_, index_type) = self
            .clause_term(id, scope, indexed.index, ClauseUse::Scalar(Some(count)))?
            .scalar(id)?;
        Self::require_plain_fixed_integer_index(
            id,
            SourceOrigin::of(table.source_span(indexed.index)),
            index_type,
        )?;
        let position = self
            .typed
            .closed_integer_expression_value_in(indexed.index, scope.owner)
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Contract("array value index that is not closed"),
                )
            })?;
        let selected_index = position
            .to_u64()
            .and_then(|pos| usize::try_from(pos).ok())
            .filter(|&pos| pos < elements.len())
            .ok_or_else(|| {
                reject(
                    id,
                    SourceOrigin::of(table.source_span(indexed.index)),
                    format!(
                        "contract array index {position} is outside its fixed extent {}",
                        elements.len()
                    ),
                )
            })?;
        let operands = [None, self.collection_count_operand_type(id)];
        self.complete_contract_operator(id, scope, expression, operands)?;
        for (index, &sibling) in elements.iter().enumerate() {
            if index != selected_index {
                self.retain_clause_expression_formation(id, scope, sibling, expected_scalar)?;
            }
        }
        Ok(Some(elements[selected_index]))
    }

    /// Requires a contract array or slice index to have plain fixed-width
    /// integer type (`domains.md#operands`).
    pub(in crate::read) fn require_plain_fixed_integer_index(
        id: MachineId,
        origin: SourceOrigin,
        index_type: ValueType,
    ) -> Checked<()> {
        if !matches!(
            index_type,
            ValueType::Scalar(ScalarType::Integer(integer), Qualification::NONE)
                if integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
        ) {
            return Err(reject(
                id,
                origin,
                "contract array index is not a plain fixed integer",
            ));
        }
        Ok(())
    }

    pub(super) fn retain_clause_expression_formation(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        expected_scalar: Option<ScalarType>,
    ) -> Checked<()> {
        let table = &self.typed.expression_table;
        if let ExpressionNode::ArrayLiteral(items) = table.expression(expression) {
            for &item in table.expression_handles(*items) {
                self.retain_clause_expression_formation(id, scope, item, expected_scalar)?;
            }
            return Ok(());
        }
        let term = match table.expression(expression) {
            ExpressionNode::StructLiteral(_) | ExpressionNode::ZeroValue(_) => {
                self.clause_term(id, scope, expression, ClauseUse::Value(None))?
            }
            ExpressionNode::Call(_) => {
                self.clause_term(id, scope, expression, ClauseUse::Value(None))?
            }
            ExpressionNode::Member(_) | ExpressionNode::Indexed(_)
                if self.read_projection(id, scope, expression, None)?.is_none() =>
            {
                self.clause_term(id, scope, expression, ClauseUse::Value(None))?
            }
            _ => self.clause_term(id, scope, expression, ClauseUse::Scalar(expected_scalar))?,
        };
        match term {
            ClauseTerm::Scalar(value, _) => return self.retain_term_formation(id, [value]),
            ClauseTerm::Place(..) => return Ok(()),
            ClauseTerm::Constructed(_, mut stack) => {
                while let Some(current) = stack.pop() {
                    match current {
                        ClauseTerm::Constructed(_, children) => stack.extend(children),
                        ClauseTerm::Scalar(value, _) => self.retain_term_formation(id, [value])?,
                        ClauseTerm::Place(..) => {}
                        _ => {
                            return Err(crate::publication::identity(
                                id,
                                "array contains an unformed clause element",
                            ));
                        }
                    }
                }
            }
            _ => {
                return Err(crate::publication::identity(
                    id,
                    "array contains an unformed clause element",
                ));
            }
        }
        Ok(())
    }

    pub(in crate::read) fn rebind_clause_proposition(
        id: MachineId,
        proposition: &Proposition,
        places: &[(
            semantic_vocabulary::PlaceId,
            Vec<CanonicalStructuralPathSegment>,
        )],
    ) -> Checked<Proposition> {
        if places.is_empty() {
            return Ok(proposition.clone());
        }
        // Renaming formals to actual places can reverse an equality's
        // canonical operand order, so restore it as call substitution does.
        let rebound =
            terminal_semantics::substitution::substitute_proposition_structural_places_with(
                proposition,
                &|place| places.get(place.get() as usize - 1),
            )
            .map_err(|what| refuse_at(id, Unserved::Contract(what)))?;
        crate::canonical::canonical_clause(rebound, id)
    }

    pub(in crate::read) fn predicate_body(
        &mut self,
        id: MachineId,
        callee: &ClauseScope<'_>,
        body: Option<ExpressionHandle>,
        result: ValueType,
    ) -> Checked<Proposition> {
        if result != ValueType::plain(ScalarType::Boolean) {
            let origin = body.map_or(
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                |body| SourceOrigin::of(self.typed.expression_table.source_span(body)),
            );
            return Err(reject(
                id,
                origin,
                "called predicate whose result is not Boolean",
            ));
        }
        match body {
            Some(body) => self.clause(id, callee, body),
            None => self.dispatch_proposition(id, callee, callee.owner),
        }
    }

    /// Check the callee's premises and read a result in its formal scope.
    /// The result reader also reports whether constructing or qualifying the value
    /// requires checking the callee's full body at this application.
    pub(in crate::read) fn within_clause_call<R>(
        &mut self,
        id: MachineId,
        source: source_text::SourceSpan,
        unfolded: crate::read::clause_calls::UnfoldedCall,
        retain_inputs: bool,
        read_result: impl FnOnce(
            &mut Self,
            &ClauseScope<'_>,
            Option<ExpressionHandle>,
            ValueType,
            &[(
                semantic_vocabulary::PlaceId,
                Vec<CanonicalStructuralPathSegment>,
            )],
        ) -> Checked<(R, bool)>,
    ) -> Checked<R> {
        let actual_places = unfolded.actual_places;
        let remap_prop =
            |prop: &Proposition| Self::rebind_clause_proposition(id, prop, &actual_places);
        let remap_term = |term: &ScalarTerm| -> ScalarTerm {
            if actual_places.is_empty() {
                return term.clone();
            }
            terminal_semantics::substitution::substitute_scalar_term_structural_places_with(
                term,
                &|place| actual_places.get(place.get() as usize - 1),
            )
        };
        let remap_calls = |calls: &mut Option<Vec<terminal_check_tables::program::ClauseCall>>,
                           calls_before: usize,
                           premises_before: usize|
         -> Checked<()> {
            if actual_places.is_empty() {
                return Ok(());
            }
            let Some(calls) = calls.as_mut() else {
                return Ok(());
            };
            for emitted in &mut calls[calls_before..] {
                emitted.requirement = remap_prop(&emitted.requirement)?;
                for premise in emitted.premises.iter_mut().skip(premises_before) {
                    *premise = remap_prop(premise)?;
                }
            }
            Ok(())
        };
        let admit_closed_callee_for_ensures = !unfolded.ensures.is_empty()
            && self.type_purpose != crate::read::storage_metadata::TypePurpose::StorageDescription
            && unfolded.type_scope.is_empty();
        let unfolded_machine = unfolded.machine;
        let saved_scope_len = self.scope.len();
        if !unfolded.type_scope.is_empty() {
            self.scope.extend(unfolded.type_scope.iter().copied());
        }
        let saved_source_scope = if unfolded.type_sources.is_empty() {
            None
        } else {
            let next_source_scope = self.extended_source_scope(unfolded.type_sources.clone());
            Some(std::mem::replace(&mut self.source_scope, next_source_scope))
        };
        let unfolded_read = self.within_unfolding(
            id,
            crate::read::clause_calls::Unfolding::new(
                unfolded.machine,
                unfolded.bound.len(),
                unfolded.qualifications,
            ),
            |program| {
                if unfolded.body.is_none() {
                    program
                        .unfolding_calls
                        .last_mut()
                        .expect("active unfolding")
                        .closed_arguments = Self::closed_unfolding_arguments(&unfolded.bound);
                }
                let callee = ClauseScope {
                    slots: &unfolded.callee_slots,
                    values: &[],
                    bound: &unfolded.bound,
                    owner: unfolded.machine,
                    result: ResultTerm::Absent("result in a called machine's body"),
                    subject: None,
                    formal_fields: unfolded.formal_fields,
                    logical: None,
                };
                if callee
                    .slots
                    .iter()
                    .any(|slot| slot.value_type.qualification() != Qualification::NONE)
                {
                    let pred_calls_before =
                        program.reading_clause_calls.as_ref().map_or(0, Vec::len);
                    let pred_premises_before = program.enclosing_requires.len();
                    let slot_predicates =
                        program.signature_predicates(id, &callee, &callee, None)?;
                    remap_calls(
                        &mut program.reading_clause_calls,
                        pred_calls_before,
                        pred_premises_before,
                    )?;
                    for (clause, _) in slot_predicates.requires {
                        let clause = if actual_places.is_empty() {
                            clause
                        } else {
                            remap_prop(&clause)?
                        };
                        program.enclosing_requires.push(clause);
                    }
                }
                for req_fact in &unfolded.requires {
                    let req_calls_before =
                        program.reading_clause_calls.as_ref().map_or(0, Vec::len);
                    let req_premises_before = program.enclosing_requires.len();
                    let Some((req_prop, _)) =
                        program.contract_clause(id, &callee, req_fact, true)?
                    else {
                        continue;
                    };
                    let req_prop = if actual_places.is_empty() {
                        req_prop
                    } else {
                        remap_prop(&req_prop)?
                    };
                    remap_calls(
                        &mut program.reading_clause_calls,
                        req_calls_before,
                        req_premises_before,
                    )?;
                    if let Some(calls) = &mut program.reading_clause_calls {
                        calls.push(terminal_check_tables::program::ClauseCall {
                            premises: program.enclosing_requires.clone(),
                            requirement: req_prop.clone(),
                            at_completion: program.clause_at_completion,
                            source: Some(source),
                        });
                    } else if !program.enclosing_requires.contains(&req_prop) {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "called machine in a clause has an unproved precondition",
                            ),
                        ));
                    }
                    // Following premises and the callee body may use this
                    // requirement only after its own question was emitted.
                    program.enclosing_requires.push(req_prop);
                }
                for &guard_expr in &unfolded.crash_guards {
                    let guard = program.clause(id, &callee, guard_expr)?;
                    let decided = proof_admission::closed_guard(&guard, &mut Default::default())
                        .ok()
                        .flatten();
                    if decided != Some(false) {
                        return Err(crate::reject(
                            id,
                            crate::SourceOrigin::of(source),
                            format!(
                                "call `{}` has no observation-free, reach-free, crash-free value denotation",
                                program.typed.symbols.display_path(unfolded_machine, "::")
                            ),
                        ));
                    }
                }
                let body_calls_before = program.reading_clause_calls.as_ref().map_or(0, Vec::len);
                let body_premises_before = program.enclosing_requires.len();
                let result = read_result(
                    program,
                    &callee,
                    unfolded.body,
                    unfolded.result,
                    &actual_places,
                )?;
                if !admit_closed_callee_for_ensures && !unfolded.ensures.is_empty() {
                    program.read_unfolded_ensures(
                        id,
                        &callee,
                        unfolded.entry_state,
                        unfolded.result,
                        &unfolded.ensures,
                    )?;
                }
                remap_calls(
                    &mut program.reading_clause_calls,
                    body_calls_before,
                    body_premises_before,
                )?;
                Ok(result)
            },
        );
        if let Some(saved_source_scope) = saved_source_scope {
            self.source_scope = saved_source_scope;
        }
        self.scope.truncate(saved_scope_len);
        let ((term, admit_result), used) = unfolded_read?;
        if admit_result || admit_closed_callee_for_ensures || unfolded.body.is_none() {
            if unfolded.type_scope.is_empty() {
                self.machine(unfolded_machine)?;
            } else {
                // The body owes the result qualification at the same types as the clause call.
                let types = unfolded
                    .type_scope
                    .into_iter()
                    .map(|(_, value)| value)
                    .collect();
                self.application(
                    id,
                    unfolded_machine,
                    crate::read::machine::ApplicationTypes::Machine(types, unfolded.type_sources),
                )?;
            }
        }
        // A scalar term still contains each used argument. Reading a
        // predicate may discard a branch, so all its arguments must form.
        self.retain_term_formation(
            id,
            unfolded
                .bound
                .into_iter()
                .zip(used)
                .filter_map(|(bound, used)| (retain_inputs || !used).then(|| remap_term(&bound.1))),
        )?;
        Ok(term)
    }

    pub(super) fn reject_unprojected_formal_or_result(
        &self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        receiver: ExpressionHandle,
    ) -> Checked<()> {
        if let ExpressionNode::Name(path) = self.typed.expression_table.expression(receiver)
            && (path.reserved_result_of.is_valid()
                || path
                    .resolved_symbol()
                    .is_some_and(|symbol| scope.slots.iter().any(|slot| slot.symbol == symbol)))
        {
            if path.reserved_result_of.is_valid() {
                self.require_result_owner(id, scope, path.reserved_result_of)?;
            }
            return Err(refuse_at(
                id,
                Unserved::Contract("clause that projects a formal or result"),
            ));
        }
        Ok(())
    }
}
