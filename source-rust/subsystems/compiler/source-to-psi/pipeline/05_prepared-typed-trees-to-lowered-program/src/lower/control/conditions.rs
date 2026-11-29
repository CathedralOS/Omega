//! Emit each short-circuit test on its own edge so a selected arm is reached
//! with the values the program actually evaluated on that path.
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

impl Lowering<'_> {
    pub(super) fn match_condition(
        &mut self,
        subject: &Expression,
        required: bool,
        (selected, remaining): (&Expression, &Expression),
        capture: Option<arena::Handle<crate::source_state::expression::CompletedValueCapture>>,
        mut finish: impl FnMut(&mut Self, &Expression, Option<PlaceId>) -> Checked<()>,
    ) -> Evaluation<ConditionMatch> {
        let path_len = self.path.len();
        let mut finish_arm = |this: &mut Self, arm: &Expression, value| {
            if let Some(subject) = capture {
                this.scalar_subjects.push((subject, value));
            }
            let result = finish(this, arm, None);
            if capture.is_some() {
                this.scalar_subjects.pop();
            }
            result
        };
        let mut selected_emitted = false;
        let exit = continuing!(self.branch_condition_chain(
            subject,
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
            subject.source,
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
        let mut condition = continuing!(self.scalar(test));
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
                ScalarType::Boolean,
                ValueOrigin::BlockParameter {
                    block: rest,
                    position: 0,
                },
            );
            self.parameter(rest, value, ScalarType::Boolean)?;
            Some(value)
        } else {
            None
        };
        let continuation = |condition| (rest, joined.map(|_| condition).into_iter().collect());
        let remaining = joined.unwrap_or(condition);
        let not_taken = self.decision(remaining, !required)?;
        let path_len = self.path.len();
        let fallthrough = crate::Branch {
            block: rest,
            decided_in,
            arm: source.into(),
            condition: guard.source.into(),
        };
        self.fallthrough = None;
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
            condition = value;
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
