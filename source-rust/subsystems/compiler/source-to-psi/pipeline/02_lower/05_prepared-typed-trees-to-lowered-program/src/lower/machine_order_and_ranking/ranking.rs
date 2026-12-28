// Lowers loop and recursion termination measures, rank range and fixed-bound
// checks, and cyclic SCC rank obligations; the checker independently validates
// types, descriptor bindings, comparisons, and cycle coverage.

use crate::body::{Expression, ExpressionKind, RankRange, Signature, Strict, ValueType};
use crate::lower::places::Bound;
use crate::lower::{Lowering, Value};
use crate::{SourceOrigin, Unpositioned, Unserved, refuse};
use arena::IdTable;
use semantic_vocabulary::{BlockId, MachineId, OperationId, ScalarType, ValueId};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{Checked, Construct, ProgramPoint};
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralArgument, TerminalBlockNaturalRank,
    TerminalIntegerRankValue, TerminalMachine, TerminalNaturalCycle, TerminalNaturalRankComparison,
    TerminalNaturalRankEdge, TerminalRankedScc,
};

#[derive(Clone)]
enum Input {
    Scalar(ValueId),
    Structural(StructuralArgument),
    Unavailable, // Erased or unbound formal; reading it as a rank refuses in rank_expression.
}

impl Lowering<'_> {
    pub(in crate::lower) fn inherit_ranking(&mut self, block: BlockId) {
        let inserted = self.block_ranks.push(self.active_rank);
        debug_assert_eq!(block, inserted);
    }

    pub(in crate::lower) fn enter_ranking(&mut self, block: BlockId) {
        self.active_rank = self.block_ranks.get(block).copied().flatten();
    }

    pub(in crate::lower) fn begin_ranking(&mut self, member: MachineId) -> Checked<()> {
        self.member_rank_bounds = crate::lower::RankSlice::EMPTY;
        let signature = self.member_signature(member)?;
        let Some(ranking) = &signature.ranking else {
            return Ok(());
        };
        let inputs = signature
            .parameters
            .iter()
            .enumerate()
            .map(|(slot, _)| match self.slots.get(slot).copied().flatten() {
                Some(Bound::Scalar(value)) => Input::Scalar(value),
                Some(Bound::Record(place) | Bound::Home(place)) => Input::Structural(
                    StructuralArgument::whole(place, StructuralAccess::SharedBorrow),
                ),
                // Unused erased bindings need no runtime operand. Reading
                // one as a measure still refuses in rank_expression.
                _ => Input::Unavailable,
            })
            .collect::<Vec<_>>();
        let values = self.observe_ranks(&ranking.measures, &inputs)?;
        if !ranking.fixed_bounds.is_empty() {
            let bounds = self.observe_ranks(&ranking.fixed_bounds, &inputs)?;
            self.member_rank_bounds = self.push_ranks(&bounds);
        }
        let rank_slice = self.push_ranks(&values);
        let block = self.current()?;
        let missing = self.internal("ranked block has no construction row");
        *self.block_ranks.get_mut(block).ok_or(missing)? = Some(rank_slice);
        self.active_rank = Some(rank_slice);
        if let Some(range) = &ranking.range {
            let Some(&[measure]) = self.active_rank.map(|slice| self.rank_slice(slice)) else {
                return Err(self.internal("a scalar rank range needs exactly one measure"));
            };
            self.establish_rank_range(measure, range, &inputs)?;
        }
        Ok(())
    }

    /// Each source invocation checks its private interval on the normalized
    /// rank. The ordinary invariant edge proves the two inequalities before
    /// its destination can assume them, including on first entry to a loop.
    fn establish_rank_range(
        &mut self,
        rank: TerminalIntegerRankValue,
        range: &RankRange,
        inputs: &[Input],
    ) -> Checked<()> {
        use semantic_vocabulary::{Proposition, ScalarTerm};

        let lower = self.rank_expression(&range.lower, inputs)?;
        let upper = self.rank_expression(&range.upper, inputs)?;
        let source = range.lower.source;
        let established = self.block(source);
        self.sources.predicate_establishments.push((
            established,
            terminal_check_tables::program::EstablishedCondition::RankRange,
        ));
        let scalar_type = ScalarType::Integer(rank.integer_type);
        let mut bind = |position| -> Checked<ScalarTerm> {
            let id = self.value(
                scalar_type,
                ValueOrigin::BlockParameter {
                    block: established,
                    position,
                },
            );
            self.parameter(established, id, scalar_type)?;
            Ok(ScalarTerm::Value { id, scalar_type })
        };
        let floor = bind(0)?;
        let measure = bind(1)?;
        let ceiling = bind(2)?;
        let below_ceiling = if range.upper_inclusive {
            Proposition::LessOrEqual(measure.clone(), ceiling)
        } else {
            Proposition::LessThan(measure.clone(), ceiling)
        };
        self.outputs
            .invariants
            .push(terminal_psi::ScalarBlockInvariant {
                machine: self.id,
                header: established,
                predicate: crate::canonical::conjunction(
                    vec![Proposition::LessOrEqual(floor, measure), below_ceiling],
                    self.id,
                )?,
                arrivals: Vec::new(),
            });
        self.jump_with_structural(
            established,
            vec![lower, rank.value, upper],
            Vec::new(),
            source,
        )?;
        self.enter(established);
        Ok(())
    }

    pub(in crate::lower) fn successor_ranking(
        &mut self,
        member: MachineId,
        scalars: &[ValueId],
        structural: &[StructuralArgument],
        recursive_transfer: bool,
        source: SourceOrigin,
    ) -> Checked<()> {
        let signature = self.member_signature(member)?;
        let Some(ranking) = &signature.ranking else {
            return Ok(());
        };
        let inputs = self.rank_inputs(&signature, scalars, structural)?;
        let values = self.observe_ranks(&ranking.measures, &inputs)?;
        if recursive_transfer {
            if self.member_rank_bounds.len as usize != ranking.fixed_bounds.len() {
                return Err(crate::reject(
                    self.id,
                    source,
                    "recursive transfers must share the fixed ranking bound",
                ));
            }
            if !ranking.fixed_bounds.is_empty() {
                let before_bounds = self.member_rank_bounds;
                let after_bounds = self.observe_ranks(&ranking.fixed_bounds, &inputs)?;
                for (index, after) in after_bounds.into_iter().enumerate() {
                    let before = self.rank_slice(before_bounds)[index];
                    self.establish_fixed_rank_bound(before, after, source)?;
                }
            }
        }
        let ranks = self.push_ranks(&values);
        let current = self.current()?;
        self.rank_transfers.push(crate::lower::RankTransfer {
            source: current,
            target: crate::lower::RankTransferTarget::Member(member),
            ranks,
        });
        Ok(())
    }

    /// A ranked non-tail recursive call during compile-time evaluation must
    /// strictly decrease its measure and preserve any fixed `IncreasingTo`
    /// bound before the call runs.
    pub(in crate::lower) fn check_non_tail_rank(
        &mut self,
        callee: MachineId,
        scalars: &[ValueId],
        structural: &[StructuralArgument],
        source: SourceOrigin,
    ) -> Checked<()> {
        use semantic_vocabulary::{Proposition, ScalarTerm};

        let signature = self.member_signature(callee)?;
        let Some(ranking) = &signature.ranking else {
            return Err(self.internal("non-tail recursive callee has no ranking witness"));
        };
        let Some(before_slice) = self.active_rank else {
            return Err(self.internal("non-tail recursive caller has no ranking observation"));
        };
        let inputs = self.rank_inputs(&signature, scalars, structural)?;
        let after = self.observe_ranks(&ranking.measures, &inputs)?;
        let count = before_slice.len as usize;
        if count != after.len() || count == 0 {
            return Err(crate::reject(
                self.id,
                source,
                "non-tail recursive call changes rank arity",
            ));
        }
        if self.member_rank_bounds.len as usize != ranking.fixed_bounds.len() {
            return Err(crate::reject(
                self.id,
                source,
                "recursive transfers must share the fixed ranking bound",
            ));
        }
        if !ranking.fixed_bounds.is_empty() {
            let before_bounds = self.member_rank_bounds;
            let after_bounds = self.observe_ranks(&ranking.fixed_bounds, &inputs)?;
            for (index, after_bound) in after_bounds.into_iter().enumerate() {
                let before_bound = self.rank_slice(before_bounds)[index];
                self.establish_fixed_rank_bound(before_bound, after_bound, source)?;
            }
        }
        let established = self.block(source);
        self.sources.predicate_establishments.push((
            established,
            terminal_check_tables::program::EstablishedCondition::RankDecrease,
        ));
        let mut before_terms = Vec::with_capacity(count);
        let mut after_terms = Vec::with_capacity(count);
        let mut arguments = Vec::with_capacity(count * 2);
        for (index, right) in after.iter().enumerate() {
            let left = self.rank_slice(before_slice)[index];
            if left.integer_type != right.integer_type {
                return Err(crate::reject(
                    self.id,
                    source,
                    "non-tail recursive call changes rank carrier",
                ));
            }
            let scalar_type = ScalarType::Integer(left.integer_type);
            let before_id = self.value(
                scalar_type,
                ValueOrigin::BlockParameter {
                    block: established,
                    position: self.position(index)?,
                },
            );
            self.parameter(established, before_id, scalar_type)?;
            before_terms.push(ScalarTerm::Value {
                id: before_id,
                scalar_type,
            });
            arguments.push(left.value);
        }
        for (index, right) in after.iter().enumerate() {
            let scalar_type = ScalarType::Integer(right.integer_type);
            let after_id = self.value(
                scalar_type,
                ValueOrigin::BlockParameter {
                    block: established,
                    position: self.position(count + index)?,
                },
            );
            self.parameter(established, after_id, scalar_type)?;
            after_terms.push(ScalarTerm::Value {
                id: after_id,
                scalar_type,
            });
            arguments.push(right.value);
        }
        let last = count - 1;
        let mut predicate =
            Proposition::LessThan(after_terms[last].clone(), before_terms[last].clone());
        for index in (0..last).rev() {
            predicate = Proposition::Disjunction(vec![
                Proposition::LessThan(after_terms[index].clone(), before_terms[index].clone()),
                Proposition::Conjunction(vec![
                    crate::canonical::equal(
                        after_terms[index].clone(),
                        before_terms[index].clone(),
                        self.id,
                    )?,
                    predicate,
                ]),
            ]);
        }
        self.outputs
            .invariants
            .push(terminal_psi::ScalarBlockInvariant {
                machine: self.id,
                header: established,
                predicate,
                arrivals: Vec::new(),
            });
        self.jump_with_structural(established, arguments, Vec::new(), source)?;
        self.enter(established);
        Ok(())
    }

    fn establish_fixed_rank_bound(
        &mut self,
        before: TerminalIntegerRankValue,
        after: TerminalIntegerRankValue,
        source: SourceOrigin,
    ) -> Checked<()> {
        use semantic_vocabulary::ScalarTerm;
        if before.integer_type != after.integer_type {
            return Err(crate::reject(
                self.id,
                source,
                "the fixed ranking bound changes carrier",
            ));
        }
        if before.value == after.value {
            return Ok(());
        }
        let established = self.block(source);
        let scalar_type = ScalarType::Integer(before.integer_type);
        let mut bind = |position| -> Checked<ScalarTerm> {
            let id = self.value(
                scalar_type,
                ValueOrigin::BlockParameter {
                    block: established,
                    position,
                },
            );
            self.parameter(established, id, scalar_type)?;
            Ok(ScalarTerm::Value { id, scalar_type })
        };
        let predicate = crate::canonical::equal(bind(0)?, bind(1)?, self.id)?;
        self.sources.predicate_establishments.push((
            established,
            terminal_check_tables::program::EstablishedCondition::FixedRankBound,
        ));
        self.outputs
            .invariants
            .push(terminal_psi::ScalarBlockInvariant {
                machine: self.id,
                header: established,
                predicate,
                arrivals: Vec::new(),
            });
        self.jump_with_structural(
            established,
            vec![before.value, after.value],
            Vec::new(),
            source,
        )?;
        self.enter(established);
        Ok(())
    }

    fn rank_inputs(
        &self,
        signature: &Signature,
        scalars: &[ValueId],
        structural: &[StructuralArgument],
    ) -> Checked<Vec<Input>> {
        let mut scalar = scalars.iter();
        let mut places = structural.iter();
        let mut inputs = Vec::with_capacity(signature.parameters.len());
        for (position, value_type) in signature.parameters.iter().enumerate() {
            if signature.is_erased(position) {
                inputs.push(Input::Unavailable);
                continue;
            }
            let input = if signature.borrowed(position).is_some()
                || matches!(value_type, ValueType::Record(..))
            {
                places.next().cloned().map(Input::Structural)
            } else {
                scalar.next().copied().map(Input::Scalar)
            }
            .ok_or_else(|| self.internal("rank substitution has a missing actual argument"))?;
            inputs.push(input);
        }
        if scalar.next().is_some() || places.next().is_some() {
            return Err(self.internal("rank substitution has surplus actual arguments"));
        }
        Ok(inputs)
    }

    fn unserved_rank(&self, detail: &'static str) -> terminal_check_tables::Refusal {
        refuse(self.id, Construct::Machine, Unserved::Contract(detail))
    }

    fn observe_ranks(
        &mut self,
        expressions: &[Expression],
        inputs: &[Input],
    ) -> Checked<Vec<TerminalIntegerRankValue>> {
        expressions
            .iter()
            .map(|expression| self.observe_rank(expression, inputs))
            .collect()
    }

    fn observe_rank(
        &mut self,
        expression: &Expression,
        inputs: &[Input],
    ) -> Checked<TerminalIntegerRankValue> {
        let Some(ValueType::Scalar(ScalarType::Integer(integer_type), _)) = expression.result
        else {
            return Err(self.internal("ranking observation is not an integer"));
        };
        let value = self.rank_expression(expression, inputs)?;
        Ok(TerminalIntegerRankValue {
            integer_type,
            value,
        })
    }

    fn field_identity(
        &self,
        owner: semantic_vocabulary::StructuralTypeId,
        field: usize,
    ) -> Checked<terminal_psi::TerminalIdentityIndex> {
        self.records
            .field_identities
            .row(owner, self.id)?
            .get(field)
            .copied()
            .ok_or_else(|| self.internal("ranking field has no declared identity"))
    }

    fn resolve_rank_place(
        &self,
        expression: &Expression,
        inputs: &[Input],
    ) -> Checked<(
        StructuralArgument,
        semantic_vocabulary::StructuralTypeId,
        Option<semantic_vocabulary::StructuralFieldId>,
    )> {
        match &expression.kind {
            ExpressionKind::Slot(slot) => {
                let Some(Input::Structural(argument)) = inputs.get(*slot) else {
                    return Err(self.internal(
                        "structural ranking subject does not name a structural argument",
                    ));
                };
                let Some(ValueType::Record(record, ..)) = expression.result else {
                    return Err(self.internal("structural ranking subject has no record carrier"));
                };
                let mut argument = argument.clone();
                argument.access = StructuralAccess::SharedBorrow;
                Ok((argument, record, None))
            }
            ExpressionKind::Field { base, field } => {
                let (mut argument, owner_record, _) = self.resolve_rank_place(base, inputs)?;
                let field_id = self
                    .record_type(owner_record)?
                    .fields()
                    .get(*field)
                    .ok_or_else(|| self.internal("ranking field has no structural identity"))?
                    .id;
                let identity = self.field_identity(owner_record, *field)?;
                let Some(ValueType::Record(record, ..)) = expression.result else {
                    return Err(self.internal("ranking field base has no record carrier"));
                };
                argument
                    .path
                    .push(terminal_psi::StructuralPathSegment::Field(identity));
                Ok((argument, record, Some(field_id)))
            }
            _ => Err(self.unserved_rank("ranking place is not rooted at a resolved formal")),
        }
    }

    fn rank_expression(&mut self, expression: &Expression, inputs: &[Input]) -> Checked<ValueId> {
        let scalar_type = expression
            .result
            .and_then(ValueType::scalar)
            .ok_or_else(|| self.internal("ranking expression has no scalar carrier"))?;
        let emitted = match &expression.kind {
            ExpressionKind::Slot(slot) => match inputs.get(*slot) {
                Some(Input::Scalar(value)) => return Ok(*value),
                Some(Input::Structural(argument)) => {
                    let root_record = self
                        .roots
                        .get(argument.place)
                        .map(|(_, record)| *record)
                        .ok_or_else(|| {
                            self.internal("ranking scalar home has no root declaration")
                        })?;
                    let exact = self.exact_root(argument.place)?;
                    self.name_contents(exact, ValueType::record(root_record))?;
                    let operation = self.operation_identity(expression.source);
                    self.emit(
                        operation,
                        Some(scalar_type),
                        OperationKind::PrimitiveScalarRead {
                            source: argument.place,
                            path: argument.path.clone(),
                        },
                    )?
                }
                _ => {
                    return Err(
                        self.internal("integer ranking subject does not name a scalar argument")
                    );
                }
            },
            ExpressionKind::Referent(inner) => {
                return self.rank_expression(inner, inputs);
            }
            ExpressionKind::Integer(value) => {
                let operation = self.operation_identity(expression.source);
                self.emit(
                    operation,
                    Some(scalar_type),
                    OperationKind::IntegerConstant { value: *value },
                )?
            }
            ExpressionKind::Requalify(inner) => {
                return self.rank_expression(inner, inputs);
            }
            ExpressionKind::Cast(operand) => {
                let ScalarType::Integer(to) = scalar_type else {
                    return Err(
                        self.internal("ranking cast target is not a lowered integer carrier")
                    );
                };
                let ScalarType::Integer(from) = self.result_type(operand)? else {
                    return Err(
                        self.internal("ranking cast operand is not a lowered integer carrier")
                    );
                };
                let operand = self.rank_expression(operand, inputs)?;
                let operation = self.operation_identity(expression.source);
                let kind = if from.can_widen_to(to) {
                    OperationKind::IntegerWiden { operand }
                } else if from != to && from.can_exact_cast_to(to) {
                    OperationKind::IntegerExactCast {
                        operand,
                        obligation: self.safety(operation, expression.source)?,
                    }
                } else {
                    return Err(
                        self.internal("ranking cast lost its exact integer conversion contract")
                    );
                };
                self.emit(operation, Some(scalar_type), kind)?
            }
            ExpressionKind::Strict {
                operation: Strict::Add | Strict::Subtract | Strict::Multiply,
                left,
                right,
                ..
            } => {
                let left = self.rank_expression(left, inputs)?;
                let right = self.rank_expression(right, inputs)?;
                self.strict_expression(expression, left, right)?
            }
            ExpressionKind::Field { base, field } => {
                let (mut argument, owner_record, _) = self.resolve_rank_place(base, inputs)?;
                let identity = self.field_identity(owner_record, *field)?;
                argument
                    .path
                    .push(terminal_psi::StructuralPathSegment::Field(identity));
                let root_record = self
                    .roots
                    .get(argument.place)
                    .map(|(_, record)| *record)
                    .ok_or_else(|| self.internal("ranking field has no root declaration"))?;
                let exact = self.exact_root(argument.place)?;
                self.name_contents(exact, ValueType::record(root_record))?;
                let operation = self.operation_identity(expression.source);
                self.emit(
                    operation,
                    Some(scalar_type),
                    OperationKind::PrimitiveScalarRead {
                        source: argument.place,
                        path: argument.path,
                    },
                )?
            }
            ExpressionKind::Index {
                base,
                index,
                contract,
            } => {
                let (mut argument, array_record, _) = self.resolve_rank_place(base, inputs)?;
                if !matches!(
                    self.record_type(array_record)?.shape,
                    crate::StorageShape::FixedArray { .. }
                ) {
                    return Err(
                        self.unserved_rank("ranking index requires a fixed-array storage carrier")
                    );
                }
                let index_value = self.rank_expression(index, inputs)?;
                let root_record = self
                    .roots
                    .get(argument.place)
                    .map(|(_, record)| *record)
                    .ok_or_else(|| self.internal("ranking index has no root declaration"))?;
                let exact = self.exact_root(argument.place)?;
                self.name_contents(exact, ValueType::record(root_record))?;
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let obligation = self
                    .collection_requirement(
                        (**contract).clone(),
                        terminal_check_tables::obligations::ExecutionSite::Operation(operation),
                        before,
                        exact,
                        None,
                        vec![index_value],
                        None,
                        expression.source,
                    )?
                    .ok_or_else(|| {
                        self.internal("ranking index contract owes no bound requirement")
                    })?;
                argument
                    .path
                    .push(terminal_psi::StructuralPathSegment::RuntimeIndex {
                        index: index_value,
                        obligation,
                    });
                self.emit(
                    operation,
                    Some(scalar_type),
                    OperationKind::PrimitiveScalarRead {
                        source: argument.place,
                        path: argument.path,
                    },
                )?
            }
            ExpressionKind::Call {
                callee: crate::body::CallTarget::Machine(callee),
                required_contract,
                static_reach_binding: None,
                static_reach_arguments,
                forwarded_binders,
                proof_arguments,
                arguments,
                designated: None,
            } if static_reach_arguments.is_empty()
                && forwarded_binders.is_empty()
                && proof_arguments.is_empty() =>
            {
                let callee = *callee;
                if callee == self.id || self.heads.iter().any(|head| head.member == callee) {
                    return Err(crate::reject(
                        self.id,
                        expression.source,
                        "ranking expression cannot call a machine in the same call cycle",
                    ));
                }
                let callee_signature = self.member_signature(callee)?;
                let outcome =
                    terminal_check_tables::row(self.outcomes, callee, self.id, Construct::Machine)?;
                if callee_signature.termination != crate::body::Termination::Promised
                    || !callee_signature.borrowed.is_empty()
                    || !callee_signature.erased.is_empty()
                    || !callee_signature
                        .parameters
                        .iter()
                        .all(|ty| matches!(ty, ValueType::Scalar(..)))
                    || !matches!(
                        callee_signature.result,
                        Some(ValueType::Scalar(ScalarType::Integer(_), _))
                    )
                    || outcome.operational != [false, false]
                    || !outcome.completes_normally
                    || !outcome.crash_routes.is_empty()
                    || !outcome.service_reach.is_empty()
                    || !outcome.synchronous_entries.is_empty()
                {
                    return Err(crate::reject(
                        self.id,
                        expression.source,
                        "ranking call requires a pure, terminating, crash-free scalar machine",
                    ));
                }
                let scalars = arguments
                    .iter()
                    .map(|argument| self.rank_expression(argument, inputs))
                    .collect::<Checked<Vec<_>>>()?;
                let actuals: Vec<_> = scalars
                    .iter()
                    .copied()
                    .map(terminal_check_tables::edges::Actual::Value)
                    .collect();
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let requirements = self.invocation(
                    semantic_vocabulary::InvocationSite::Operation(operation),
                    crate::lower::calls::EvaluatedCallTarget::Machine(callee),
                    *required_contract,
                    callee_signature.requires.len(),
                    &actuals,
                    before,
                    expression.source,
                    terminal_psi::CallAcknowledgement::default(),
                )?;
                self.emit(
                    operation,
                    Some(scalar_type),
                    OperationKind::Call {
                        callee,
                        arguments: scalars,
                        erased_arguments: Vec::new(),
                        erased_proof_arguments: Vec::new(),
                        requirement_obligations: requirements,
                        crash_continuations: Vec::new(),
                    },
                )?
            }
            ExpressionKind::CollectionMeasure {
                base,
                measure: crate::declaration_selection::CollectionMeasure::Length,
            } => {
                let (mut argument, record, final_field) = self.resolve_rank_place(base, inputs)?;
                let root_record = self
                    .roots
                    .get(argument.place)
                    .map(|(_, record)| *record)
                    .ok_or_else(|| self.internal("ranking descriptor has no root declaration"))?;
                let exact = self.exact_root(argument.place)?;
                self.name_contents(exact, ValueType::record(root_record))?;
                let operation = self.operation_identity(expression.source);
                let kind = if self.is_stored_view(record)?
                    && let Some(field) = final_field
                {
                    argument.path.pop();
                    OperationKind::StructuralByteSequenceFieldLength {
                        source: argument.place,
                        path: argument.path,
                        field,
                    }
                } else {
                    let read = self
                        .record_type(record)?
                        .shape
                        .length_operation()
                        .ok_or_else(|| {
                            self.internal("ranking length has no collection descriptor")
                        })?;
                    read(argument)
                };
                self.emit(operation, Some(scalar_type), kind)?
            }
            _ => {
                return Err(
                    self.unserved_rank("ranking expression has no pure integer normalization")
                );
            }
        };
        match emitted {
            Value::Scalar(value) => Ok(value),
            _ => Err(self.internal("ranking observation did not produce a scalar")),
        }
    }

    /// A ranked `asm machine` block observes its rank register's value on
    /// entry, which is the block parameter every incoming edge binds.
    pub(in crate::lower) fn rank_assembly_block(
        &mut self,
        block: BlockId,
        rank: TerminalIntegerRankValue,
    ) -> Checked<()> {
        let slice = self.push_ranks(&[rank]);
        let missing = self.internal("ranked assembly block has no construction row");
        *self.block_ranks.get_mut(block).ok_or(missing)? = Some(slice);
        Ok(())
    }

    /// An edge into a ranked `asm machine` block passes the register's
    /// current value as the target's rank. A loop's backedge must make it
    /// strictly smaller (assembly.md, "Contracts and clobbers").
    pub(in crate::lower) fn rank_assembly_transfer(
        &mut self,
        target: BlockId,
        rank: TerminalIntegerRankValue,
    ) -> Checked<()> {
        let source = self.current()?;
        let ranks = self.push_ranks(&[rank]);
        self.rank_transfers.push(crate::lower::RankTransfer {
            source,
            target: crate::lower::RankTransferTarget::AssemblyBlock(target),
            ranks,
        });
        Ok(())
    }

    pub(in crate::lower) fn publish_rankings(
        &mut self,
        machine: &mut TerminalMachine,
    ) -> Checked<()> {
        if self.block_ranks.values().all(Option::is_none) {
            return Ok(());
        }
        let components = terminal_semantics::control_graph::control_cycle_members(machine)
            .map_err(|_| self.internal("ranking has an invalid completed control graph"))?;
        if components.is_empty() {
            return Ok(());
        }
        let mut operations = self.sources.operations.map(|_, _| None);
        for operation in machine.blocks.iter().flat_map(|block| &block.operations) {
            *operations
                .get_mut(operation.id)
                .ok_or_else(|| self.internal("rank producer has no operation coordinate"))? =
                Some(operation);
        }
        // The producer already knows each head and each transfer. Prepare
        // their associations once rather than rediscovering them per edge.
        let mut heads = self
            .heads
            .iter()
            .map(|head| (head.block, head.member))
            .collect::<Vec<_>>();
        if heads.len() > 1 && !heads.is_sorted_by_key(|(block, _)| *block) {
            heads.sort_unstable_by_key(|(block, _)| *block);
        }
        let mut transfers = self
            .rank_transfers
            .iter()
            .filter_map(|transfer| match transfer.target {
                crate::lower::RankTransferTarget::Member(member) => {
                    Some((transfer.source, member, transfer.ranks))
                }
                crate::lower::RankTransferTarget::AssemblyBlock(_) => None,
            })
            .collect::<Vec<_>>();
        if transfers.len() > 1
            && !transfers.is_sorted_by_key(|&(source, member, _)| (source, member))
        {
            transfers.sort_unstable_by_key(|&(source, member, _)| (source, member));
        }
        let mut cycles = Vec::with_capacity(components.len());
        for members in components {
            let mut cycle = TerminalNaturalCycle {
                observations: arena::Arena::default(),
                ranks: Vec::with_capacity(members.len()),
                edges: Vec::new(),
            };
            for block in &members {
                let rank_slice =
                    self.block_ranks
                        .get(*block)
                        .copied()
                        .flatten()
                        .ok_or_else(|| {
                            let mut refusal =
                                self.internal("a cyclic block has no ranking observation");
                            refusal.site = terminal_check_tables::RefusalSite::Machine(
                                self.id,
                                Construct::Block(*block),
                            );
                            let head = heads
                                .binary_search_by_key(block, |(block, _)| *block)
                                .ok()
                                .map(|position| heads[position].1);
                            refusal.detail = format!(
                                "{} (machine {:?}, block {:?}, head {:?}, source {:?})",
                                refusal.detail,
                                self.id,
                                block,
                                head,
                                self.sources.blocks.get(*block),
                            )
                            .into_boxed_str();
                            refusal
                        })?;
                let values = cycle
                    .observations
                    .insert_many(self.rank_slice(rank_slice).iter().copied());
                cycle.ranks.push(TerminalBlockNaturalRank {
                    block: *block,
                    values,
                });
            }
            for member in &members {
                let block = machine
                    .blocks
                    .get(usize::try_from(member.get() - 1).unwrap_or(usize::MAX))
                    .filter(|block| block.id == *member)
                    .ok_or_else(|| self.internal("cyclic member has no completed block"))?;
                let source_slice = self
                    .block_ranks
                    .get(block.id)
                    .copied()
                    .flatten()
                    .ok_or_else(|| self.internal("cyclic source has no rank"))?;
                let source_rank = self.rank_slice(source_slice);
                for (edge, target) in block
                    .terminator
                    .successor_edges()
                    .into_iter()
                    .filter(|(_, target)| members.binary_search(target).is_ok())
                {
                    let transferred = heads
                        .binary_search_by_key(&target, |(block, _)| *block)
                        .ok()
                        .and_then(|head| {
                            let key = (block.id, heads[head].1);
                            transfers
                                .binary_search_by_key(&key, |&(source, member, _)| (source, member))
                                .ok()
                                .map(|position| transfers[position].2)
                        });
                    let target_slice = self
                        .block_ranks
                        .get(target)
                        .copied()
                        .flatten()
                        .ok_or_else(|| self.internal("cyclic target has no rank"))?;
                    let assembly = self.rank_transfers.iter().find_map(|transfer| {
                        (transfer.source == block.id
                            && transfer.target
                                == crate::lower::RankTransferTarget::AssemblyBlock(target))
                        .then_some(transfer.ranks)
                    });
                    let successor =
                        self.rank_slice(assembly.or(transferred).unwrap_or(target_slice));
                    // A helper's inferred observation and its recursive actual
                    // may compute the same subtraction in distinct operations.
                    // Those edges preserve rank; different SSA identities alone
                    // cannot demand strict descent. Both kinds of claim are
                    // still proved independently by the checker.
                    let comparison = if transferred.is_some() || assembly.is_some() {
                        let same = successor.len() == source_rank.len()
                            && successor.iter().zip(source_rank).all(|(after, before)| {
                                let mut budget = self.tables.values.len();
                                after.integer_type == before.integer_type
                                    && same_rank_computation(
                                        &self.tables.values,
                                        &operations,
                                        after.value,
                                        before.value,
                                        &mut budget,
                                    )
                            });
                        if same {
                            TerminalNaturalRankComparison::Preserving
                        } else {
                            TerminalNaturalRankComparison::Strict
                        }
                    } else {
                        TerminalNaturalRankComparison::Preserving
                    };
                    let successor_ranks = cycle.observations.insert_many(successor.iter().copied());
                    cycle.edges.push(TerminalNaturalRankEdge {
                        edge,
                        source: block.id,
                        target,
                        successor_ranks,
                        comparison,
                    });
                }
            }
            let component =
                terminal_semantics::control_graph::control_cycle_identity(machine, &cycle);
            let source = SourceOrigin::Unpositioned(Unpositioned::LoopHead);
            self.obligation(
                ObligationKind::WellFoundedness { component },
                ProgramPoint::BlockEntry(members[0]),
                source,
            );
            for edge in &cycle.edges {
                self.obligation(
                    ObligationKind::RankComparison {
                        component,
                        edge: edge.edge,
                    },
                    ProgramPoint::Edge(edge.edge),
                    source,
                );
            }
            cycles.push(cycle);
        }
        if !cycles.is_empty() {
            machine.ranked_scc = Some(TerminalRankedScc::Natural(cycles));
        }
        Ok(())
    }
}

/// Choose a preserving candidate only for identical immutable computations.
/// Unrecognized producers keep the strict candidate and its proof obligation;
/// this comparison grants no equality fact to any program.
fn same_rank_computation(
    values: &terminal_check_tables::MachineValues,
    operations: &IdTable<OperationId, Option<&Operation>>,
    left: ValueId,
    right: ValueId,
    budget: &mut usize,
) -> bool {
    if left == right {
        return true;
    }
    let Some(remaining) = budget.checked_sub(1) else {
        return false;
    };
    *budget = remaining;
    let (Some(left), Some(right)) = (values.get(left), values.get(right)) else {
        return false;
    };
    if left.scalar_type != right.scalar_type {
        return false;
    }
    let (ValueOrigin::Operation(left), ValueOrigin::Operation(right)) = (left.origin, right.origin)
    else {
        return false;
    };
    let (Some(Some(left)), Some(Some(right))) = (operations.get(left), operations.get(right))
    else {
        return false;
    };
    match (&left.kind, &right.kind) {
        (
            OperationKind::IntegerConstant { value: left },
            OperationKind::IntegerConstant { value: right },
        ) => left == right,
        (
            OperationKind::ExactIntegerAdd {
                left: first_left,
                right: first_right,
                ..
            },
            OperationKind::ExactIntegerAdd {
                left: second_left,
                right: second_right,
                ..
            },
        )
        | (
            OperationKind::SaturatingIntegerAdd {
                left: first_left,
                right: first_right,
            },
            OperationKind::SaturatingIntegerAdd {
                left: second_left,
                right: second_right,
            },
        )
        | (
            OperationKind::WrappingIntegerAdd {
                left: first_left,
                right: first_right,
            },
            OperationKind::WrappingIntegerAdd {
                left: second_left,
                right: second_right,
            },
        )
        | (
            OperationKind::ExactIntegerSubtract {
                left: first_left,
                right: first_right,
                ..
            },
            OperationKind::ExactIntegerSubtract {
                left: second_left,
                right: second_right,
                ..
            },
        )
        | (
            OperationKind::SaturatingIntegerSubtract {
                left: first_left,
                right: first_right,
            },
            OperationKind::SaturatingIntegerSubtract {
                left: second_left,
                right: second_right,
            },
        )
        | (
            OperationKind::WrappingIntegerSubtract {
                left: first_left,
                right: first_right,
            },
            OperationKind::WrappingIntegerSubtract {
                left: second_left,
                right: second_right,
            },
        )
        | (
            OperationKind::ExactIntegerMultiply {
                left: first_left,
                right: first_right,
                ..
            },
            OperationKind::ExactIntegerMultiply {
                left: second_left,
                right: second_right,
                ..
            },
        )
        | (
            OperationKind::SaturatingIntegerMultiply {
                left: first_left,
                right: first_right,
            },
            OperationKind::SaturatingIntegerMultiply {
                left: second_left,
                right: second_right,
            },
        )
        | (
            OperationKind::WrappingIntegerMultiply {
                left: first_left,
                right: first_right,
            },
            OperationKind::WrappingIntegerMultiply {
                left: second_left,
                right: second_right,
            },
        ) => {
            same_rank_computation(values, operations, *first_left, *second_left, budget)
                && same_rank_computation(values, operations, *first_right, *second_right, budget)
        }
        _ => false,
    }
}
