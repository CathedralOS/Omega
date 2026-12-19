// Support module for `numerics`: represents and iteratively evaluates Boolean and
// exact-integer scalar predicate graphs with cycle detection and short-circuiting.

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum ScalarValue {
    #[default]
    Unknown,
    Integer(bignum::BigInt),
    Boolean(bool),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PredicateValueKind {
    Integer,
    Boolean,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum PredicateOperator {
    And,
    Or,
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
}

impl PredicateOperator {
    pub fn evaluate_comparison<T: Ord>(self, left: &T, right: &T) -> Option<bool> {
        Some(match self {
            Self::Equal => left == right,
            Self::NotEqual => left != right,
            Self::Less => left < right,
            Self::LessOrEqual => left <= right,
            Self::Greater => left > right,
            Self::GreaterOrEqual => left >= right,
            Self::And | Self::Or => return None,
        })
    }
}

// Support module for `numerics`: represents and iteratively evaluates Boolean and
// exact-integer scalar predicate graphs with cycle detection and short-circuiting.

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum PredicateNode<Reference, Leaf> {
    #[default]
    Missing,
    Value(ScalarValue),
    Leaf(Leaf),
    Forward(Reference),
    Not(Reference),
    Binary {
        operator: PredicateOperator,
        left: Reference,
        right: Reference,
    },
}

impl<Reference: Copy, Leaf> PredicateNode<Reference, Leaf> {
    pub fn value_kind(
        &self,
        reference: &mut impl FnMut(Reference) -> Result<PredicateValueKind, &'static str>,
        leaf: &mut impl FnMut(&Leaf) -> Result<PredicateValueKind, &'static str>,
    ) -> Result<PredicateValueKind, &'static str> {
        use PredicateValueKind::{Boolean, Integer};
        match self {
            Self::Missing | Self::Value(ScalarValue::Unknown) => {
                Err("scalar predicate contains an absent value")
            }
            Self::Value(ScalarValue::Boolean(_)) => Ok(Boolean),
            Self::Value(ScalarValue::Integer(_)) => Ok(Integer),
            Self::Leaf(value) => leaf(value),
            Self::Forward(child) => reference(*child),
            Self::Not(child) => match reference(*child)? {
                Boolean => Ok(Boolean),
                Integer => Err("scalar predicate negation requires a Boolean operand"),
            },
            Self::Binary {
                operator,
                left,
                right,
            } => {
                let left = reference(*left)?;
                let right = reference(*right)?;
                let formed = match operator {
                    PredicateOperator::And | PredicateOperator::Or => {
                        left == Boolean && right == Boolean
                    }
                    PredicateOperator::Equal | PredicateOperator::NotEqual => left == right,
                    PredicateOperator::Less
                    | PredicateOperator::LessOrEqual
                    | PredicateOperator::Greater
                    | PredicateOperator::GreaterOrEqual => left == Integer && right == Integer,
                };
                if formed {
                    Ok(Boolean)
                } else {
                    Err("scalar predicate operator has incompatible operand kinds")
                }
            }
        }
    }

    pub fn try_map<MappedReference, MappedLeaf, Error>(
        &self,
        reference: &mut impl FnMut(Reference) -> Result<MappedReference, Error>,
        leaf: &mut impl FnMut(&Leaf) -> Result<MappedLeaf, Error>,
    ) -> Result<PredicateNode<MappedReference, MappedLeaf>, Error> {
        Ok(match self {
            Self::Missing => PredicateNode::Missing,
            Self::Value(value) => PredicateNode::Value(value.clone()),
            Self::Leaf(value) => PredicateNode::Leaf(leaf(value)?),
            Self::Forward(child) => PredicateNode::Forward(reference(*child)?),
            Self::Not(child) => PredicateNode::Not(reference(*child)?),
            Self::Binary {
                operator,
                left,
                right,
            } => PredicateNode::Binary {
                operator: *operator,
                left: reference(*left)?,
                right: reference(*right)?,
            },
        })
    }
}

const INLINE_PENDING_STACK: usize = 16;
const INLINE_ACTIVE_STACK: usize = 16;

struct InlineStack<T, const N: usize> {
    inline: [Option<T>; N], // Stack-allocated fast path avoiding heap allocation for predicate depth <= N.
    inline_len: usize,      // Active count in `inline`; always <= N.
    overflow: Vec<T>,       // Spilled entries above depth N; popped before `inline`.
}

impl<T, const N: usize> InlineStack<T, N> {
    fn new() -> Self {
        Self {
            inline: [const { None }; N],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    fn push(&mut self, value: T) {
        if self.inline_len < N && self.overflow.is_empty() {
            self.inline[self.inline_len] = Some(value);
            self.inline_len += 1;
        } else {
            self.overflow.push(value);
        }
    }

    fn pop(&mut self) -> Option<T> {
        if let Some(value) = self.overflow.pop() {
            return Some(value);
        }
        if self.inline_len == 0 {
            return None;
        }
        self.inline_len -= 1;
        self.inline[self.inline_len].take()
    }
}

struct InlineActiveStack<Reference: Copy + PartialEq> {
    inline: [Option<Reference>; INLINE_ACTIVE_STACK], // Currently entered references along the active DFS path for cycle detection.
    inline_len: usize,
    overflow: Vec<Reference>,
}

impl<Reference: Copy + PartialEq> InlineActiveStack<Reference> {
    fn new() -> Self {
        Self {
            inline: [None; INLINE_ACTIVE_STACK],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    fn contains(&self, target: &Reference) -> bool {
        self.inline[..self.inline_len]
            .iter()
            .any(|entry| entry.as_ref() == Some(target))
            || self.overflow.contains(target)
    }

    fn push(&mut self, value: Reference) {
        if self.inline_len < INLINE_ACTIVE_STACK && self.overflow.is_empty() {
            self.inline[self.inline_len] = Some(value);
            self.inline_len += 1;
        } else {
            self.overflow.push(value);
        }
    }

    fn pop(&mut self) -> Option<Reference> {
        if let Some(value) = self.overflow.pop() {
            return Some(value);
        }
        if self.inline_len == 0 {
            return None;
        }
        self.inline_len -= 1;
        self.inline[self.inline_len].take()
    }
}

pub fn evaluate_nodes<Reference: Copy + PartialEq, Leaf>(
    root: Reference,
    node: &mut impl FnMut(Reference) -> Option<PredicateNode<Reference, Leaf>>,
    resolve_leaf: &mut impl FnMut(Leaf) -> Option<ScalarValue>,
    comparison_is_admitted: &impl Fn(&ScalarValue, &ScalarValue) -> bool,
) -> Option<ScalarValue> {
    enum Step<Reference> {
        Enter(Reference),
        Leave,
        Not,
        Left(PredicateOperator, Reference),
        Right(PredicateOperator, ScalarValue),
    }
    let root_node = node(root)?;
    let mut pending: InlineStack<Step<Reference>, INLINE_PENDING_STACK> = InlineStack::new();
    let mut active = InlineActiveStack::new();
    let mut value = None;
    match root_node {
        PredicateNode::Missing => return None,
        PredicateNode::Value(result) => return Some(result),
        PredicateNode::Leaf(leaf) => return resolve_leaf(leaf),
        PredicateNode::Forward(child) => {
            active.push(root);
            pending.push(Step::Leave);
            pending.push(Step::Enter(child));
        }
        PredicateNode::Not(child) => {
            active.push(root);
            pending.push(Step::Leave);
            pending.push(Step::Not);
            pending.push(Step::Enter(child));
        }
        PredicateNode::Binary {
            operator,
            left,
            right,
        } => {
            active.push(root);
            pending.push(Step::Leave);
            pending.push(Step::Left(operator, right));
            pending.push(Step::Enter(left));
        }
    }
    while let Some(step) = pending.pop() {
        match step {
            Step::Enter(reference) => {
                if active.contains(&reference) {
                    return None;
                }
                active.push(reference);
                pending.push(Step::Leave);
                match node(reference)? {
                    PredicateNode::Missing => return None,
                    PredicateNode::Value(result) => value = Some(result),
                    PredicateNode::Leaf(leaf) => value = Some(resolve_leaf(leaf)?),
                    PredicateNode::Forward(child) => pending.push(Step::Enter(child)),
                    PredicateNode::Not(child) => {
                        pending.push(Step::Not);
                        pending.push(Step::Enter(child));
                    }
                    PredicateNode::Binary {
                        operator,
                        left,
                        right,
                    } => {
                        pending.push(Step::Left(operator, right));
                        pending.push(Step::Enter(left));
                    }
                }
            }
            Step::Leave => {
                active.pop()?;
            }
            Step::Not => {
                let ScalarValue::Boolean(operand) = value.take()? else {
                    return None;
                };
                value = Some(ScalarValue::Boolean(!operand));
            }
            Step::Left(operator, right) => {
                let left = value.take()?;
                // Short-circuit `false && _` and `true || _` without entering or
                // resolving the right subtree (or observing its leaves).
                match (&left, operator) {
                    (ScalarValue::Boolean(false), PredicateOperator::And)
                    | (ScalarValue::Boolean(true), PredicateOperator::Or) => value = Some(left),
                    _ => {
                        pending.push(Step::Right(operator, left));
                        pending.push(Step::Enter(right));
                    }
                }
            }
            Step::Right(operator, left) => {
                let right = value.take()?;
                // Logical And/Or never require comparison authority; all relational
                // and equality operators (including Boolean == / !=) must be admitted.
                if !matches!(operator, PredicateOperator::And | PredicateOperator::Or)
                    && !comparison_is_admitted(&left, &right)
                {
                    return None;
                }
                let result = match (left, right) {
                    (ScalarValue::Boolean(left), ScalarValue::Boolean(right)) => match operator {
                        PredicateOperator::And => left && right,
                        PredicateOperator::Or => left || right,
                        PredicateOperator::Equal => left == right,
                        PredicateOperator::NotEqual => left != right,
                        PredicateOperator::Less
                        | PredicateOperator::LessOrEqual
                        | PredicateOperator::Greater
                        | PredicateOperator::GreaterOrEqual => return None,
                    },
                    (ScalarValue::Integer(left), ScalarValue::Integer(right)) => {
                        operator.evaluate_comparison(&left, &right)?
                    }
                    _ => return None,
                };
                value = Some(ScalarValue::Boolean(result));
            }
        }
    }
    value
}

#[cfg(test)]
mod tests;
