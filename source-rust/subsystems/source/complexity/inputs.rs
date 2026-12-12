//! A deliberately small abstract domain for unsigned scalar transfers.
use super::{Failure, views::Length, work::Bound};
use semantic_vocabulary::{
    IntegerSign, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
};
use terminal_psi::{
    ArrayExtent, Block, ByteSequenceCarrier, Operation, OperationKind, StructuralTypeShape,
    TerminalMachine, TerminalModule, Terminator, ValueDeclaration,
};

pub(super) fn unsigned(value: &ValueDeclaration) -> bool {
    matches!(value.scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned)
}

fn literal(term: &ScalarTerm) -> Option<u64> {
    match term {
        ScalarTerm::Integer {
            value: IntegerValue::Unsigned(amount),
            ..
        } => u64::try_from(*amount).ok(),
        _ => None,
    }
}

// Read only unconditional conjuncts. An implication or one disjunct is
// never evidence for a maximum.
pub(super) fn maximum(
    clauses: &[Proposition],
    id: ValueId,
    fuel: &mut super::Fuel,
) -> Result<Option<u64>, Failure> {
    let mut pending = vec![clauses];
    let mut maximum = None;
    while let Some(group) = pending.pop() {
        fuel.pay(group.len())?;
        for clause in group {
            let limit = match clause {
                Proposition::Conjunction(parts) => {
                    pending.push(parts);
                    continue;
                }
                Proposition::LessOrEqual(ScalarTerm::Value { id: subject, .. }, upper)
                | Proposition::Equal(ScalarTerm::Value { id: subject, .. }, upper)
                | Proposition::Equal(upper, ScalarTerm::Value { id: subject, .. })
                    if *subject == id =>
                {
                    literal(upper)
                }
                Proposition::LessThan(ScalarTerm::Value { id: subject, .. }, upper)
                    if *subject == id =>
                {
                    literal(upper).and_then(|value| value.checked_sub(1))
                }
                _ => None,
            };
            maximum = maximum.into_iter().chain(limit).min();
        }
    }
    Ok(maximum)
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Number {
    pub bound: Bound,
    literal: Option<u64>,
    // A header argument, optionally after exactly one unit step.
    pub transfer: Option<(ValueId, i8)>,
    // Identity of the enclosing countdown whose successor this is.
    pub successor_of: Option<usize>,
}

impl Number {
    pub fn mark_header(&mut self, id: ValueId) {
        self.transfer = Some((id, 0));
        self.literal = None;
    }
    pub fn new(bound: Bound) -> Self {
        Self {
            bound,
            literal: None,
            transfer: None,
            successor_of: None,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Facts {
    numbers: Vec<Option<Number>>,
    pub lengths: super::views::Lengths,
}

impl Facts {
    pub fn get(&self, id: ValueId) -> Option<&Number> {
        self.numbers.get(id.get() as usize)?.as_ref()
    }

    pub fn set(
        &mut self,
        id: ValueId,
        value: Option<Number>,
        fuel: &mut super::Fuel,
    ) -> Result<(), Failure> {
        let slot = usize::try_from(id.get()).map_err(|_| Failure::Limit)?;
        if slot >= self.numbers.len() {
            let size = slot.checked_add(1).ok_or(Failure::Limit)?;
            fuel.pay(size - self.numbers.len())?;
            self.numbers.resize(size, None);
        }
        if let Some(number) = &value {
            fuel.pay(number.bound.storage_steps()?)?;
        }
        self.numbers[slot] = value;
        Ok(())
    }

    pub fn fork(&self, fuel: &mut super::Fuel) -> Result<Self, Failure> {
        fuel.pay(self.numbers.len())?;
        fuel.pay(self.lengths.slots())?;
        for number in self.numbers.iter().flatten() {
            fuel.pay(number.bound.storage_steps()?)?;
        }
        Ok(self.clone())
    }

    fn is_literal(&self, id: ValueId, value: u64) -> bool {
        self.get(id)
            .is_some_and(|number| number.transfer.is_none() && number.literal == Some(value))
    }

    pub fn observe(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        operation: &Operation,
        active: Option<&Traversal>,
    ) -> Option<Number> {
        let result = operation.result.as_scalar()?;
        if !unsigned(&result) {
            return None;
        }
        match &operation.kind {
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(value),
            } => {
                let amount = u64::try_from(*value).ok()?;
                Some(Number {
                    literal: Some(amount),
                    ..Number::new(Bound::units(amount))
                })
            }
            OperationKind::ByteSequenceLength { source }
            | OperationKind::ElementViewLength { source }
            | OperationKind::FixedArrayLength { source } => {
                let length = self.lengths.argument(source);
                if let Some(Length::Exact(length)) = length {
                    return Some(Number::new(Bound::units(length)));
                }
                let capacity = if source.path.is_empty() {
                    let declaration =
                        module.structural_type(machine.structural_place_type(source.place)?)?;
                    match declaration.shape {
                        StructuralTypeShape::ByteSequence(
                            ByteSequenceCarrier::BoundedOwned { capacity }
                            | ByteSequenceCarrier::BoundedView { capacity, .. },
                        ) => Some(capacity),
                        StructuralTypeShape::FixedArray {
                            length: ArrayExtent::Literal(length),
                            ..
                        } => return Some(Number::new(Bound::units(length))),
                        _ => None,
                    }
                } else {
                    None
                };
                Some(Number::new(match length {
                    Some(Length::Input(index)) => {
                        Bound::input(format!("length(view{index})"), capacity)
                    }
                    _ => Bound::unresolved(
                        format!("length(m{}.op{})", machine.id.get(), operation.id.get()),
                        capacity,
                    ),
                }))
            }
            OperationKind::ExactIntegerSubtract { left, right, .. }
            | OperationKind::ExactIntegerAdd { left, right, .. }
                if self.is_literal(*right, 1) =>
            {
                let number = self.get(*left)?;
                let decrement =
                    matches!(operation.kind, OperationKind::ExactIntegerSubtract { .. });
                let transfer = number.transfer.and_then(|(origin, step)| {
                    (step == 0).then_some((origin, if decrement { -1 } else { 1 }))
                });
                let successor_of = active
                    .filter(|cycle| cycle.step == -1 && transfer == Some((cycle.counter, -1)))
                    .map(|cycle| cycle.serial);
                let bound = if decrement {
                    number.bound.reduced()
                } else {
                    number.bound.plus(&Bound::units(1)).ok()?
                };
                Some(Number {
                    bound,
                    transfer,
                    successor_of,
                    literal: None,
                })
            }
            _ => None,
        }
    }
}

pub(super) struct Traversal {
    pub serial: usize,
    pub counter: ValueId,
    pub step: i8,
    pub count: Bound,
    pub parent: Option<usize>,
    pub repeat_on_true: bool,
}

impl Traversal {
    pub fn recognize(header: &Block, facts: &Facts, serial: usize) -> Option<Self> {
        let Terminator::Conditional { condition, .. } = &header.terminator else {
            return None;
        };
        let guard = header.operations.iter().find(|operation| {
            operation
                .result
                .as_scalar()
                .is_some_and(|value| value.id == *condition)
        })?;
        let parameter = |id| {
            header
                .parameters
                .iter()
                .any(|value| value.id == id && unsigned(value))
        };
        let (counter, extent, step, repeat_on_true) = match guard.kind {
            OperationKind::IntegerLessThan { left, right }
                if facts.is_literal(left, 0) && parameter(right) =>
            {
                (right, right, -1, true)
            }
            OperationKind::IntegerEqual { left, right }
                if facts.is_literal(right, 0) && parameter(left) =>
            {
                (left, left, -1, false)
            }
            OperationKind::IntegerEqual { left, right }
                if facts.is_literal(left, 0) && parameter(right) =>
            {
                (right, right, -1, false)
            }
            OperationKind::IntegerLessThan { left, right } if parameter(left) && left != right => {
                (left, right, 1, true)
            }
            _ => return None,
        };
        let limit = facts.get(extent)?;
        Some(Self {
            serial,
            counter,
            step,
            count: limit.bound.clone(),
            parent: limit.successor_of,
            repeat_on_true,
        })
    }

    pub fn check_transfer(&self, header: &Block, facts: &Facts) -> Result<(), Failure> {
        for parameter in &header.parameters {
            let expected = if parameter.id == self.counter {
                self.step
            } else {
                0
            };
            if unsigned(parameter)
                && facts.get(parameter.id).and_then(|number| number.transfer)
                    != Some((parameter.id, expected))
            {
                return Err(Failure::Unsupported(
                    "unverified counter step or changing loop input",
                ));
            }
        }
        Ok(())
    }
}
