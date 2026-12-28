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

    /// Run the selected continuation when every operand has the required
    /// truth value. Leave the first opposite result open for the caller.
    pub(super) fn branch_condition_chain(
        &mut self,
        guard: &Expression,
        required: bool,
        source: SourceOrigin,
        selected: impl FnOnce(&mut Self, ValueId) -> Checked<()>,
    ) -> Evaluation<RemainingCondition> {
        let mut tests = logical_operands(guard, required);
        let mut test = tests.next().expect("a guard has at least one operand");
        let first = continuing!(self.scalar(test));
        let mut condition = self.logical_result(
            first,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            test.source,
        )?;
        let decided_in = self.current()?;
        let mut next = tests.next();
        let destination_source = |more| {
            if more {
                SourceOrigin::Unpositioned(Unpositioned::ShortCircuitRight)
            } else {
                source
            }
        };
        let mut destination = self.block(destination_source(next.is_some()));
        let rest = self.block(SourceOrigin::Unpositioned(
            Unpositioned::DispatchContinuation,
        ));
        let joined = if next.is_some() {
            let value = self.value(
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ValueOrigin::BlockParameter {
                    block: rest,
                    position: 0,
                },
            );
            self.parameter(
                rest,
                value,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            )?;
            Some(value)
        } else {
            None
        };
        let continuation = |condition| {
            if joined.is_some() {
                (rest, vec![condition])
            } else {
                (rest, Vec::new())
            }
        };
        let remaining = joined.unwrap_or(condition);
        let not_taken = self.decision(remaining, !required)?;
        let path_len = self.path.len();
        let fallthrough = crate::Branch {
            block: rest,
            decided_in,
            arm: source.into(),
            condition: guard.source.into(),
        };
        loop {
            let proceed = (destination, Vec::new());
            let stop = continuation(condition);
            let (yes, no) = if required {
                (proceed, stop)
            } else {
                (stop, proceed)
            };
            self.branch(condition, yes, no, test.source)?;
            self.enter(destination);
            self.path.push(self.decision(condition, required)?);
            let Some(next_test) = next else {
                self.authored_arm(destination, decided_in, source, guard.source);
                let bound = self.slots.clone();
                let result = selected(self, condition);
                self.slots = bound;
                result?;
                break;
            };
            test = next_test;
            let Reached::Value(value) = self.scalar(test)? else {
                break;
            };
            condition = self.logical_result(
                value,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                test.source,
            )?;
            next = tests.next();
            destination = self.block(destination_source(next.is_some()));
        }
        self.path.truncate(path_len);
        self.enter(rest);
        self.path.push(not_taken);
        Ok(Reached::Value(RemainingCondition {
            value: remaining,
            branch: fallthrough,
        }))
    }
}
