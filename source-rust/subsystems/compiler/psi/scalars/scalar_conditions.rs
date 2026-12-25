// Deferred `ScalarConditions` (postfix range bounds, arena-backed Boolean predicates, completion checks) and ground `LayoutPredicate` lowering.

use arena::{Arena, Handle, HandleSpan};
use bignum::BigInt;
use numerics::integer_bounds::IntegerBoundStep;
use numerics::scalar_predicates::{PredicateNode, PredicateValueKind, ScalarValue, evaluate_nodes};
use semantic_vocabulary::{
    MachineId, ScalarApplicationId, ScalarConditionRole, ScalarType, ValueId,
};

use crate::{ProofDeclarationId, ScalarApplication, ScalarApplications};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ScalarConditionSubject {
    Module,
    Declaration(ProofDeclarationId),
    Application(ScalarApplicationId),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum ScalarRangeObservation {
    #[default]
    Missing,
    Literal(BigInt),
    Application(ScalarApplicationId),
    EntryResult {
        application: ScalarApplicationId,
        machine: MachineId,
        result: ValueId,
        scalar_type: ScalarType,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalarRangeRequirement {
    Fixed { minimum: BigInt, maximum: BigInt },
    AddressModel,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum ScalarRangeCondition {
    #[default]
    Missing,
    Range {
        subject: ScalarConditionSubject,
        role: ScalarConditionRole,
        requirement: ScalarRangeRequirement,
        steps: HandleSpan<IntegerBoundStep<ScalarRangeObservation>>,
    },
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum ScalarCompletionCondition {
    #[default]
    Missing,
    Complete {
        subject: ScalarConditionSubject,
        application: ScalarApplicationId,
    },
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ScalarConditions {
    ranges: Arena<ScalarRangeCondition>,
    steps: Arena<IntegerBoundStep<ScalarRangeObservation>>,
    predicates: Arena<ScalarPredicateCondition>,
    completions: Arena<ScalarCompletionCondition>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ScalarPredicateNode(
    pub PredicateNode<Handle<ScalarPredicateNode>, ScalarRangeObservation>,
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarPredicateCondition {
    pub subject: ScalarConditionSubject,
    pub role: ScalarConditionRole,
    pub description: std::sync::Arc<str>,
    nodes: Arena<ScalarPredicateNode>,
    root: Handle<ScalarPredicateNode>,
}

impl Default for ScalarPredicateCondition {
    fn default() -> Self {
        Self {
            subject: ScalarConditionSubject::Module,
            role: ScalarConditionRole::Prerequisite,
            description: std::sync::Arc::from(""),
            nodes: Arena::new(),
            root: Handle::invalid(),
        }
    }
}

impl ScalarPredicateCondition {
    fn new(
        subject: ScalarConditionSubject,
        role: ScalarConditionRole,
        description: std::sync::Arc<str>,
        nodes: Arena<ScalarPredicateNode>,
        root: Handle<ScalarPredicateNode>,
    ) -> Result<Self, &'static str> {
        // Walk nodes in arena order: every child handle must refer to an already-visited node
        // (enforcing a DAG with no forward references or cycles), and the root must produce a Boolean.
        let mut preceding: Vec<Option<(Handle<ScalarPredicateNode>, PredicateValueKind)>> =
            vec![None; nodes.storage_slice().len() + 1];
        for (reference, node) in nodes.iter() {
            if matches!(
                node.0,
                PredicateNode::Missing
                    | PredicateNode::Value(ScalarValue::Unknown)
                    | PredicateNode::Leaf(ScalarRangeObservation::Missing)
            ) {
                return Err("scalar predicate contains an absent node or observation");
            }
            let kind = node.0.value_kind(
                &mut |child| {
                    preceding
                        .get(child.arena_index() as usize)
                        .and_then(|entry| *entry)
                        .filter(|(recorded, _)| *recorded == child)
                        .map(|(_, kind)| kind)
                        .ok_or("scalar predicate lost a preceding child")
                },
                &mut |_| Ok(PredicateValueKind::Integer),
            )?;
            let slot = reference.arena_index() as usize;
            if slot >= preceding.len() {
                preceding.resize(slot + 1, None);
            }
            preceding[slot] = Some((reference, kind));
        }
        if !nodes.is_valid(root) {
            return Err("scalar predicate lost its root");
        }
        if preceding
            .get(root.arena_index() as usize)
            .and_then(|entry| *entry)
            .filter(|(recorded, _)| *recorded == root)
            .map(|(_, kind)| kind)
            != Some(PredicateValueKind::Boolean)
        {
            return Err("scalar predicate root is not Boolean");
        }
        Ok(Self {
            subject,
            role,
            description,
            nodes,
            root,
        })
    }

    pub fn nodes(&self) -> &Arena<ScalarPredicateNode> {
        &self.nodes
    }
    pub fn root(&self) -> Handle<ScalarPredicateNode> {
        self.root
    }

    pub fn evaluate(
        &self,
        observe: &mut impl FnMut(ScalarRangeObservation) -> Option<ScalarValue>,
    ) -> Option<ScalarValue> {
        evaluate_nodes(
            self.root,
            &mut |reference| {
                self.nodes
                    .is_valid(reference)
                    .then(|| self.nodes.get(reference).0.clone())
            },
            &mut |observation| match observation {
                ScalarRangeObservation::Missing => None,
                ScalarRangeObservation::Literal(value) => Some(ScalarValue::Integer(value)),
                ScalarRangeObservation::Application(_)
                | ScalarRangeObservation::EntryResult { .. } => {
                    if let ScalarValue::Integer(value) = observe(observation)? {
                        Some(ScalarValue::Integer(value))
                    } else {
                        None
                    }
                }
            },
            &|_, _| true,
        )
    }
}

impl ScalarConditions {
    pub fn contains_subject(&self, subject: ScalarConditionSubject) -> bool {
        self.ranges().iter().any(|condition| {
            matches!(condition, ScalarRangeCondition::Range { subject: owner, .. } if *owner == subject)
        }) || self.predicates().iter().any(|condition| condition.subject == subject)
            || self.completions().iter().any(|condition| {
                matches!(condition, ScalarCompletionCondition::Complete { subject: owner, .. } if *owner == subject)
            })
    }

    pub fn completions(&self) -> &[ScalarCompletionCondition] {
        self.completions.storage_slice()
    }

    pub fn retain_completion(
        &mut self,
        subject: ScalarConditionSubject,
        application: ScalarApplicationId,
    ) {
        self.completions
            .insert(ScalarCompletionCondition::Complete {
                subject,
                application,
            });
    }

    pub fn ranges(&self) -> &[ScalarRangeCondition] {
        self.ranges.storage_slice()
    }

    pub fn predicates(&self) -> &[ScalarPredicateCondition] {
        self.predicates.storage_slice()
    }

    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty() && self.predicates.is_empty() && self.completions.is_empty()
    }

    pub fn retain_predicate(
        &mut self,
        subject: ScalarConditionSubject,
        role: ScalarConditionRole,
        description: std::sync::Arc<str>,
        nodes: Arena<ScalarPredicateNode>,
        root: Handle<ScalarPredicateNode>,
    ) -> Result<(), &'static str> {
        let condition = ScalarPredicateCondition::new(subject, role, description, nodes, root)?;
        self.insert_predicate(condition);
        Ok(())
    }

    pub fn insert_predicate(&mut self, condition: ScalarPredicateCondition) {
        self.predicates.insert(condition);
    }

    pub fn observations(&self) -> impl Iterator<Item = &ScalarRangeObservation> {
        self.steps
            .storage_slice()
            .iter()
            .filter_map(|step| {
                if let IntegerBoundStep::Observation(observation) = step {
                    Some(observation)
                } else {
                    None
                }
            })
            .chain(
                self.predicates
                    .storage_slice()
                    .iter()
                    .flat_map(|condition| {
                        condition.nodes.storage_slice().iter().filter_map(|node| {
                            if let PredicateNode::Leaf(observation) = &node.0 {
                                Some(observation)
                            } else {
                                None
                            }
                        })
                    }),
            )
    }

    pub fn steps(
        &self,
        condition: &ScalarRangeCondition,
    ) -> Result<&[IntegerBoundStep<ScalarRangeObservation>], &'static str> {
        let ScalarRangeCondition::Range { steps, .. } = condition else {
            return Err("scalar condition is absent");
        };
        self.steps
            .span(*steps)
            .ok_or("scalar condition lost its captured bounds")
    }

    pub fn retain_range(
        &mut self,
        subject: ScalarConditionSubject,
        role: ScalarConditionRole,
        requirement: ScalarRangeRequirement,
        steps: Vec<IntegerBoundStep<ScalarRangeObservation>>,
    ) -> Result<(), &'static str> {
        if let ScalarRangeRequirement::Fixed { minimum, maximum } = &requirement
            && minimum > maximum
        {
            return Err("scalar condition has inverted required bounds");
        }
        // Validate the postfix interval program: leaves push 1 interval, binary operators pop 2
        // and push 1, and a well-formed sequence must end with stack depth exactly 1.
        let mut depth = 0usize;
        for step in &steps {
            match step {
                IntegerBoundStep::Missing => {
                    return Err("scalar condition contains an absent step");
                }
                IntegerBoundStep::Bounds { low, high } => {
                    if low > high {
                        return Err("scalar condition has inverted captured bounds");
                    }
                    depth += 1;
                }
                IntegerBoundStep::Observation(ScalarRangeObservation::Missing) => {
                    return Err("scalar condition contains an absent observation");
                }
                IntegerBoundStep::Observation(_) => depth += 1,
                IntegerBoundStep::Add
                | IntegerBoundStep::Subtract
                | IntegerBoundStep::Multiply
                | IntegerBoundStep::Union
                | IntegerBoundStep::Interval
                | IntegerBoundStep::Equal
                | IntegerBoundStep::LessThan
                | IntegerBoundStep::Intersect => {
                    if depth < 2 {
                        return Err("scalar condition has missing bound operands");
                    }
                    depth -= 1;
                }
            }
        }
        if depth != 1 {
            return Err("scalar condition does not produce one bound interval");
        }
        let steps = self.steps.insert_many(steps);
        self.ranges.insert(ScalarRangeCondition::Range {
            subject,
            role,
            requirement,
            steps,
        });
        Ok(())
    }
}

impl ScalarApplications {
    /// A ground comparison can follow its observations into target
    /// closure. Runtime values still need the ordinary source proof.
    pub fn layout_predicate<'a>(
        &self,
        subject: Option<ProofDeclarationId>,
        description: impl FnOnce() -> String,
        goal: &semantic_vocabulary::Proposition,
        guards: impl FnOnce() -> &'a [semantic_vocabulary::Proposition],
    ) -> Result<Option<ScalarPredicateCondition>, &'static str> {
        let mut builder = LayoutPredicate {
            applications: self,
            nodes: Arena::new(),
            observes_target: false,
        };
        let Some(mut root) = builder.proposition(goal, 0) else {
            return Ok(None);
        };
        if !builder.observes_target {
            return Ok(None);
        }
        for guard in guards() {
            let guard = builder
                .proposition(guard, 0)
                .ok_or("target path guard is not ground")?;
            let absent = builder
                .push(PredicateNode::Not(guard))
                .ok_or("target path guard exceeds predicate capacity")?;
            root = builder
                .push(PredicateNode::Binary {
                    operator: numerics::scalar_predicates::PredicateOperator::Or,
                    left: absent,
                    right: root,
                })
                .ok_or("guarded target requirement exceeds predicate capacity")?;
        }
        ScalarPredicateCondition::new(
            ScalarConditionSubject::Declaration(
                subject.ok_or("layout call requirement has no exact caller declaration")?,
            ),
            ScalarConditionRole::Prerequisite,
            description().into(),
            builder.nodes,
            root,
        )
        .map(Some)
    }
}

struct LayoutPredicate<'module> {
    applications: &'module ScalarApplications,
    nodes: Arena<ScalarPredicateNode>,
    observes_target: bool,
}

impl LayoutPredicate<'_> {
    fn push(
        &mut self,
        node: PredicateNode<Handle<ScalarPredicateNode>, ScalarRangeObservation>,
    ) -> Option<Handle<ScalarPredicateNode>> {
        // Hard cap on node count (4096) and recursion depth (64) keeps deferred layout predicates bounded.
        (self.nodes.storage_slice().len() < 4096)
            .then(|| self.nodes.insert(ScalarPredicateNode(node)))
    }

    fn term(
        &mut self,
        term: &semantic_vocabulary::ScalarTerm,
    ) -> Option<Handle<ScalarPredicateNode>> {
        use semantic_vocabulary::{IntegerValue, ScalarTerm};
        let node = if let ScalarTerm::Application {
            application,
            scalar_type,
        } = term
        {
            let declared = match self.applications.declaration(*application)? {
                ScalarApplication::LayoutObservation { scalar_type, .. }
                | ScalarApplication::Evaluate { scalar_type, .. } => *scalar_type,
                ScalarApplication::Missing => return None,
            };
            if declared != *scalar_type || !matches!(declared, ScalarType::Integer(_)) {
                return None;
            }
            self.observes_target = true;
            PredicateNode::Leaf(ScalarRangeObservation::Application(*application))
        } else if let ScalarTerm::Integer { value, .. } = term {
            let value = match value {
                IntegerValue::Unsigned(value) => BigInt::from_u128(*value),
                IntegerValue::Signed(value) => BigInt::from_i128(*value),
            };
            PredicateNode::Value(ScalarValue::Integer(value))
        } else if let ScalarTerm::Boolean(value) = term {
            PredicateNode::Value(ScalarValue::Boolean(*value))
        } else {
            return None;
        };
        self.push(node)
    }

    fn proposition(
        &mut self,
        goal: &semantic_vocabulary::Proposition,
        depth: usize,
    ) -> Option<Handle<ScalarPredicateNode>> {
        use numerics::scalar_predicates::PredicateOperator;
        use semantic_vocabulary::Proposition;
        if depth >= 64 {
            return None;
        }
        let (operator, left, right) = if let Proposition::Truth | Proposition::Falsehood = goal {
            return self.push(PredicateNode::Value(ScalarValue::Boolean(matches!(
                goal,
                Proposition::Truth
            ))));
        } else if let Proposition::Equal(left, right) = goal {
            (PredicateOperator::Equal, left, right)
        } else if let Proposition::LessThan(left, right) = goal {
            (PredicateOperator::Less, left, right)
        } else if let Proposition::LessOrEqual(left, right) = goal {
            (PredicateOperator::LessOrEqual, left, right)
        } else if let Proposition::Implication {
            premise,
            conclusion,
        } = goal
        {
            let premise = self.proposition(premise, depth + 1)?;
            let left = self.push(PredicateNode::Not(premise))?;
            let right = self.proposition(conclusion, depth + 1)?;
            return self.push(PredicateNode::Binary {
                operator: PredicateOperator::Or,
                left,
                right,
            });
        } else if let Proposition::Conjunction(terms) | Proposition::Disjunction(terms) = goal {
            let operator = if matches!(goal, Proposition::Conjunction(_)) {
                PredicateOperator::And
            } else {
                PredicateOperator::Or
            };
            let mut terms = terms.iter();
            let mut left = self.proposition(terms.next()?, depth + 1)?;
            for term in terms {
                let right = self.proposition(term, depth + 1)?;
                left = self.push(PredicateNode::Binary {
                    operator,
                    left,
                    right,
                })?;
            }
            return Some(left);
        } else {
            return None;
        };
        let left = self.term(left)?;
        let right = self.term(right)?;
        self.push(PredicateNode::Binary {
            operator,
            left,
            right,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use numerics::scalar_predicates::PredicateOperator;

    #[test]
    fn scalar_predicate_formation_checks_root_and_all_operator_kinds() {
        for operator in [
            PredicateOperator::And,
            PredicateOperator::Or,
            PredicateOperator::Less,
            PredicateOperator::GreaterOrEqual,
        ] {
            let mut nodes = Arena::new();
            let integer = nodes.insert(ScalarPredicateNode(PredicateNode::Value(
                ScalarValue::Integer(BigInt::from_u64(1)),
            )));
            let boolean = nodes.insert(ScalarPredicateNode(PredicateNode::Value(
                ScalarValue::Boolean(true),
            )));
            let root = nodes.insert(ScalarPredicateNode(PredicateNode::Binary {
                operator,
                left: integer,
                right: boolean,
            }));
            assert_eq!(
                ScalarConditions::default().retain_predicate(
                    ScalarConditionSubject::Module,
                    semantic_vocabulary::ScalarConditionRole::Prerequisite,
                    "bad kinds".into(),
                    nodes,
                    root
                ),
                Err("scalar predicate operator has incompatible operand kinds")
            );
        }
        let mut nodes = Arena::new();
        let root = nodes.insert(ScalarPredicateNode(PredicateNode::Value(
            ScalarValue::Integer(BigInt::from_u64(1)),
        )));
        assert_eq!(
            ScalarConditions::default().retain_predicate(
                ScalarConditionSubject::Module,
                semantic_vocabulary::ScalarConditionRole::Prerequisite,
                "integer root".into(),
                nodes,
                root
            ),
            Err("scalar predicate root is not Boolean")
        );
    }

    #[test]
    fn scalar_predicate_observations_cannot_change_declared_kind_or_literal() {
        let mut nodes = Arena::new();
        let left = nodes.insert(ScalarPredicateNode(PredicateNode::Leaf(
            ScalarRangeObservation::Application(ScalarApplicationId::new(1).unwrap()),
        )));
        let right = nodes.insert(ScalarPredicateNode(PredicateNode::Leaf(
            ScalarRangeObservation::Literal(BigInt::from_u64(24)),
        )));
        let root = nodes.insert(ScalarPredicateNode(PredicateNode::Binary {
            operator: PredicateOperator::Equal,
            left,
            right,
        }));
        let mut conditions = ScalarConditions::default();
        conditions
            .retain_predicate(
                ScalarConditionSubject::Module,
                semantic_vocabulary::ScalarConditionRole::Prerequisite,
                "exact integer observations".into(),
                nodes,
                root,
            )
            .unwrap();
        assert_eq!(
            conditions.predicates()[0].evaluate(&mut |_| Some(ScalarValue::Boolean(true))),
            None
        );
        let mut observations = 0;
        assert_eq!(
            conditions.predicates()[0].evaluate(&mut |_| {
                observations += 1;
                Some(ScalarValue::Integer(BigInt::from_u64(24)))
            }),
            Some(ScalarValue::Boolean(true))
        );
        assert_eq!(observations, 1);
    }
}
