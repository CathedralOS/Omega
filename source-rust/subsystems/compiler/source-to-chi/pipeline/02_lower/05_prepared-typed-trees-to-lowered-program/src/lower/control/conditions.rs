// Lowers short-circuit `&&`/`||` guard chains onto separate branch edges so each
// selected arm inherits the exact operands evaluated on its reaching path.
use super::*;

pub(super) struct RemainingCondition {
    pub(super) value: ValueId,
    pub(super) branch: crate::Branch,
}

pub(super) enum ConditionMatch {
    Dispatched,
    /// A later operand ended control. The preceding short-circuit edges
    /// still supply a subject for the ordinary authored-arm dispatch.
    RemainingSubject(ValueId),
}

/// Resolve the two Boolean destinations in authored order. A wildcard
/// after one literal covers exactly the same values as its complement.
pub(super) fn decision_arms<'a>(
    arms: &'a [(Selector, Expression)],
    default: Option<&'a Expression>,
    required: bool,
) -> Option<(&'a Expression, &'a Expression)> {
    let ((Selector::Value(first), selected), rest) = arms.split_first()? else {
        return None;
    };
    let ExpressionKind::Boolean(expected) = first.kind else {
        return None;
    };
    let remaining = match (rest, default) {
        ([], Some(value)) => value,
        ([(Selector::Value(last), value)], None) if matches!(last.kind, ExpressionKind::Boolean(other) if other != expected) => {
            value
        }
        _ => return None,
    };
    Some(if required == expected {
        (selected, remaining)
    } else {
        (remaining, selected)
    })
}

impl Lowering<'_> {
    pub(super) fn match_condition(
        &mut self,
        operand: &crate::body::MatchOperand,
        required: bool,
        (selected, remaining): (&Expression, &Expression),
        mut finish: impl FnMut(&mut Self, &Expression, &[PlaceId]) -> Checked<()>,
    ) -> Evaluation<ConditionMatch> {
        let path_len = self.path.len();
        let mut finish_arm = |this: &mut Self, arm: &Expression, value| {
            this.scalar_subjects.push((operand.capture, value));
            let result = finish(this, arm, &[]);
            this.scalar_subjects.pop();
            result
        };
        let mut selected_emitted = false;
        let exit = continuing!(self.branch_condition_chain(
            &operand.value,
            required,
            selected.source,
            |this, value| {
                selected_emitted = true;
                finish_arm(this, selected, value)
            },
        ));
        if !selected_emitted {
            self.path.truncate(path_len);
            return Ok(Reached::Value(ConditionMatch::RemainingSubject(exit.value)));
        }
        self.authored_arm(
            exit.branch.block,
            exit.branch.decided_in,
            remaining.source,
            operand.value.source,
        );
        let bound = self.slots.clone();
        let result = finish_arm(self, remaining, exit.value);
        self.path.truncate(path_len);
        self.slots = bound;
        result?;
        Ok(Reached::Value(ConditionMatch::Dispatched))
    }

    /// Branch on each operand. A conjunction reaches true only after every
    /// test succeeds. A disjunction reaches false only after every test
    /// fails. The opposite outcome joins all short-circuit arrivals.
    pub(super) fn branch_condition_chain(
        &mut self,
        guard: &Expression,
        selected_value: bool,
        source: SourceOrigin,
        selected: impl FnOnce(&mut Self, ValueId) -> Checked<()>,
    ) -> Evaluation<RemainingCondition> {
        let required = match guard.kind {
            ExpressionKind::ShortCircuit { conjunction, .. } => conjunction,
            _ => selected_value,
        };
        // Boolean subjects select the all-operands edge. An ordered guard
        // always selects true, which for OR is the short-circuit join.
        let select_join = selected_value != required;
        let continuation = SourceOrigin::Unpositioned(Unpositioned::DispatchContinuation);
        let mut tests = logical_operands(guard, required);
        let mut test = tests.next().expect("a guard has at least one operand");
        let mut condition = continuing!(self.scalar(test));
        let join_carrier = self
            .tables
            .values
            .get(condition)
            .map(|row| row.scalar_type)
            .filter(|scalar| scalar.is_boolean())
            .unwrap_or(ScalarType::UnsizedBoolean);
        let decided_in = self.current()?;
        let mut next = tests.next();
        let destination_source = |more| {
            if more {
                SourceOrigin::Unpositioned(Unpositioned::ShortCircuitRight)
            } else if select_join {
                continuation
            } else {
                source
            }
        };
        let mut destination = self.block(destination_source(next.is_some()));
        let rest = self.block(if select_join { source } else { continuation });
        let joined = if next.is_some() {
            let value = self.value(
                join_carrier,
                ValueOrigin::BlockParameter {
                    block: rest,
                    position: 0,
                },
            );
            self.parameter(rest, value, join_carrier)?;
            Some(value)
        } else {
            None
        };
        let remaining = joined.unwrap_or(condition);
        let not_taken = self.decision(remaining, !required)?;
        let path_len = self.path.len();
        let mut arrivals = ShortCircuitArrivals::new(self, rest, required);
        let ended = loop {
            let short_argument = match joined {
                Some(_) => {
                    if self
                        .tables
                        .values
                        .get(condition)
                        .is_some_and(|row| row.scalar_type == join_carrier)
                    {
                        Some(condition)
                    } else {
                        let operation = self.operation_identity(test.source);
                        let Value::Scalar(constant) = self.emit(
                            operation,
                            Some(join_carrier),
                            terminal_psi::OperationKind::BooleanConstant { value: !required },
                        )?
                        else {
                            return Err(self.internal("condition-chain constant produced no value"));
                        };
                        Some(constant)
                    }
                }
                None => None,
            };
            arrivals.branch(self, condition, destination, short_argument, test.source)?;
            self.path.push(self.decision(condition, required)?);
            let Some(next_test) = next else {
                break None;
            };
            self.enter(destination);
            test = next_test;
            condition = match self.scalar_fresh_boolean_as(test, join_carrier)? {
                Reached::Value(value) => value,
                Reached::Ended(origin) => break Some(origin),
            };
            next = tests.next();
            destination = self.block(destination_source(next.is_some()));
        };
        let finish = |this: &mut Self, block, value| {
            this.authored_arm(block, decided_in, source, guard.source);
            let bound = this.slots.clone();
            let result = selected(this, value);
            this.slots = bound;
            result
        };
        let (block, value) = if select_join {
            // Only the fallthrough knows every operand was false. Keep its
            // facts out of the selected arm, including when the RHS diverges.
            let fallthrough = self.path.split_off(path_len);
            self.finish_short_circuit(arrivals, None, guard.source)?;
            self.path.push(not_taken);
            finish(self, rest, remaining)?;
            self.path.truncate(path_len);
            if let Some(origin) = ended {
                return Ok(Reached::Ended(origin));
            }
            self.enter(destination);
            self.path.extend(fallthrough);
            (destination, condition)
        } else {
            if ended.is_none() {
                self.enter(destination);
                finish(self, destination, condition)?;
            }
            self.path.truncate(path_len);
            self.finish_short_circuit(arrivals, None, guard.source)?;
            self.path.push(not_taken);
            (rest, remaining)
        };
        Ok(Reached::Value(RemainingCondition {
            value,
            branch: crate::Branch {
                block,
                decided_in,
                arm: source.into(),
                condition: guard.source.into(),
            },
        }))
    }
}
