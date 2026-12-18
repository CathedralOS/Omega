// Represents the abstract value (`Stored`) held in a private cell, aggregate
// field, or slice element, including branch-guarded scalar alternatives and atomic transfers.

mod indices;

use super::conditions::{ActiveConditions, BranchConditions, Witness, compatible};
use super::{Assumption, CaseEffect, Location, Storage};
use crate::synchronization::Scalar;
use crate::synchronization::progress::ScalarFact;
use crate::synchronization::spin::{AtomicWordUpdate, CellUpdate};
use semantic_vocabulary::{ScalarType, StructuralCaseId};
use std::rc::Rc;
use terminal_psi::StructuralPathSegment as Segment;

#[derive(Clone, Default)]
pub(in super::super) enum Stored {
    Uniform(FieldDefault),
    Scalar(ScalarFact),
    Alternatives {
        pending_provider: bool,
        values: Vec<ScalarWitness>,
    },
    /// Reading the associated result tag can narrow this scalar. Ordinary
    /// writes replace both the scalar and its connection to that result.
    Observed {
        identity: usize,
        value: Rc<Self>,
    },
    /// Immutable backing for a byte literal. Subviews share the same allocation.
    LiteralBytes(Rc<[u8]>),
    Reference(Location),
    View(super::Views),
    Ready {
        worker: terminal_psi::TerminalPreparedActivationEntry,
        argument: Location,
        retained: Location,
    },
    /// A result returned by a checked lock constructor. Within an order
    /// summary its selected cleanup consumes this exact acquisition.
    Guard(usize),
    Aggregate(Rc<Aggregate>),
    #[default]
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum Resident {
    Zero,
    Value(ScalarFact),
}

impl Resident {
    fn scalar(self, ty: ScalarType) -> Option<ScalarFact> {
        match self {
            Self::Zero => Scalar::zero(ty).map(ScalarFact::Literal),
            Self::Value(value) => (value.ty() == ty).then_some(value),
        }
    }
}

type ScalarWitness = Witness<Resident>;

impl ScalarWitness {
    fn record(
        values: &mut Vec<Self>,
        value: Resident,
        prior: &[Assumption],
        path: &[Assumption],
        other_path: BranchConditions,
    ) {
        if !compatible(prior, path) {
            return;
        }
        let mut when = prior.to_vec();
        for &condition in path {
            let constrains_value = matches!(value, Resident::Value(v) if v.literal().is_none() && condition.mentions(v));
            if (constrains_value || !other_path.requires(&condition)) && !when.contains(&condition)
            {
                when.push(condition);
            }
        }
        Self::include(values, value, when);
    }
}

#[derive(Clone)]
pub(in super::super) struct Aggregate {
    tags: Vec<StructuralCaseId>, // Sorted, deduplicated active sum tags; empty means unknown.
    step_alternative: Option<usize>, // Links a split-step result to `Storage::step_alternatives`.
    fill: FieldDefault,          // Default value for any field or index not explicitly stored.
    /// Fresh allocation of the operation result whose tag describes a storage effect.
    observation: Option<Rc<CaseEffect>>,
    fields: Vec<(Segment, Stored)>, // Sparse overrides for explicit fields, cases, and array ranges.
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum FieldDefault {
    Zero,            // Untyped zero until a checked operation supplies its scalar type.
    Incoming,        // Untouched exclusive-input bytes supplied by the caller.
    PendingProvider, // Lent to a provider not yet selected for the target.
    PendingOrZero,   // Join of `Zero` and `PendingProvider` across arms.
    Unknown,         // No provable default.
}

impl FieldDefault {
    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        if matches!(
            self,
            Self::Zero | Self::PendingProvider | Self::PendingOrZero
        ) && matches!(
            other,
            Self::Zero | Self::PendingProvider | Self::PendingOrZero
        ) {
            return Self::PendingOrZero;
        }
        Self::Unknown
    }

    fn contents(self) -> &'static Stored {
        match self {
            Self::Zero => &Stored::ZERO,
            Self::Incoming => &Stored::INCOMING,
            Self::PendingProvider => &Stored::PENDING_PROVIDER,
            Self::PendingOrZero => &Stored::Uniform(Self::PendingOrZero),
            Self::Unknown => &Stored::Unknown,
        }
    }
}

impl Stored {
    pub(in super::super) const ZERO: Self = Self::Uniform(FieldDefault::Zero);
    /// Bytes supplied by an exclusive caller, untouched on every arrival.
    pub(in super::super) const INCOMING: Self = Self::Uniform(FieldDefault::Incoming);
    /// Bytes lent to a provider that will be selected for the target.
    pub(in super::super) const PENDING_PROVIDER: Self =
        Self::Uniform(FieldDefault::PendingProvider);

    pub(in super::super) fn is_zero(&self) -> bool {
        matches!(self, Self::Uniform(FieldDefault::Zero))
    }

    pub(in super::super) fn is_incoming(&self) -> bool {
        matches!(self, Self::Uniform(FieldDefault::Incoming))
    }

    fn fill(&self) -> FieldDefault {
        match self {
            Self::Uniform(fill) => *fill,
            Self::Alternatives {
                pending_provider: true,
                values,
            } if matches!(values.as_slice(), [zero] if zero.value == Resident::Zero) => {
                FieldDefault::PendingOrZero
            }
            Self::Aggregate(record) => record.fill,
            _ => FieldDefault::Unknown,
        }
    }

    pub(in super::super) fn variant(case: StructuralCaseId) -> Self {
        Self::Aggregate(Rc::new(Aggregate {
            tags: vec![case],
            step_alternative: None,
            fill: FieldDefault::Unknown,
            observation: None,
            fields: Vec::new(),
        }))
    }

    pub(super) fn step_variant(case: StructuralCaseId, alternative: usize) -> Self {
        let mut result = Self::variant(case);
        if let Self::Aggregate(data) = &mut result {
            Rc::make_mut(data).step_alternative = Some(alternative);
        }
        result
    }

    pub(super) fn step_alternative(&self) -> Option<usize> {
        match self {
            Self::Aggregate(data) => data.step_alternative,
            _ => None,
        }
    }

    pub(super) fn attach_observation(&mut self, effect: Rc<CaseEffect>) {
        if let Self::Aggregate(record) = self {
            Rc::make_mut(record).observation = Some(effect);
        }
    }

    pub(super) fn observation(&self) -> Option<&Rc<CaseEffect>> {
        match self {
            Self::Aggregate(record) => record.observation.as_ref(),
            _ => None,
        }
    }

    pub(in super::super) fn tags(&self) -> &[StructuralCaseId] {
        match self {
            Self::Aggregate(value) => &value.tags,
            _ => &[],
        }
    }

    pub(in super::super) fn tag(&self) -> Option<StructuralCaseId> {
        match self.tags() {
            [tag] => Some(*tag),
            _ => None,
        }
    }

    pub(in super::super) fn select_case(&self, case: StructuralCaseId) -> Self {
        let mut result = match self {
            Self::Aggregate(aggregate) => aggregate.clone(),
            _ => Rc::new(Aggregate {
                tags: Vec::new(),
                step_alternative: None,
                fill: self.fill(),
                observation: None,
                fields: Vec::new(),
            }),
        };
        let value = Rc::make_mut(&mut result);
        value.tags.clear();
        value.tags.push(case);
        Self::Aggregate(result)
    }

    pub(super) fn project(&self, path: &[Segment]) -> &Self {
        path.iter().fold(self, |value, field| value.field(field))
    }

    pub(in super::super) fn project_mut(&mut self, path: &[Segment]) -> &mut Self {
        path.iter()
            .fold(self, |value, field| value.field_mut(field))
    }

    pub(super) fn field(&self, key: &Segment) -> &Self {
        match self {
            Self::Uniform(_) => self,
            Self::Aggregate(record) => record
                .fields
                .iter()
                .find(|(field, _)| field == key)
                .map(|(_, value)| value)
                .unwrap_or_else(|| record.default_for(key)),
            _ => self.fill().contents(),
        }
    }
    /// Shared copies retain one description until the corresponding field
    /// is written. Nesting a record never expands all possible element paths.
    pub(super) fn field_mut(&mut self, key: &Segment) -> &mut Self {
        if !matches!(self, Self::Aggregate(_)) {
            *self = Self::Aggregate(Rc::new(Aggregate {
                tags: Vec::new(),
                step_alternative: None,
                fill: self.fill(),
                observation: None,
                fields: Vec::new(),
            }));
        }
        let Self::Aggregate(record) = self else {
            unreachable!()
        };
        let record = Rc::make_mut(record);
        let index = match record.fields.iter().position(|(field, _)| field == key) {
            Some(index) => index,
            None => {
                let index = record.fields.len();
                let value = record.default_for(key).clone();
                record.fields.push((key.clone(), value));
                index
            }
        };
        &mut record.fields[index].1
    }

    // Identical cells keep all values established at incoming edges. Zero
    // remains untyped until a checked operation supplies its scalar type.
    pub(in super::super) fn join(&mut self, other: &Self) {
        self.join_on(other, (BranchConditions::ANY, BranchConditions::ANY));
    }

    pub(super) fn join_on(&mut self, other: &Self, paths: (BranchConditions, BranchConditions)) {
        self.join_with(
            other,
            &mut |left, right| left.join_on(right, paths.0, paths.1),
            paths,
            None,
        );
    }

    pub(super) fn join_with(
        &mut self,
        other: &Self,
        borrow: &mut impl FnMut(&mut Location, &Location),
        paths: (BranchConditions, BranchConditions),
        arrival: Option<&Storage>,
    ) {
        // Arrivals retain the correlation only if both refer to the same
        // dynamic attempt. The scalar values themselves can still join.
        if let Self::Observed { identity, value } = self {
            if let Self::Observed {
                identity: incoming,
                value: right,
            } = other
                && identity == incoming
            {
                Rc::make_mut(value).join_with(right, borrow, paths, arrival);
                return;
            }
            *self = value.as_ref().clone();
        }
        let other = match other {
            Self::Observed { value, .. } => value.as_ref(),
            other => other,
        };
        let (left_facts, right_facts) = paths;
        match (self, other) {
            (Self::Unknown, _) => {}
            (slot @ Self::Uniform(_), Self::Uniform(right)) => {
                let Self::Uniform(left) = *slot else {
                    unreachable!()
                };
                *slot = left.join(*right).contents().clone();
            }
            (Self::Scalar(a), Self::Scalar(b)) if a == b => {}
            (Self::LiteralBytes(a), Self::LiteralBytes(b)) if Rc::ptr_eq(a, b) || a == b => {}
            (Self::View(left), Self::View(right)) => {
                left.join(right, borrow, paths, arrival);
            }
            (Self::Guard(a), Self::Guard(b)) if a == b => {}
            (
                Self::Ready {
                    worker,
                    argument,
                    retained,
                },
                Self::Ready {
                    worker: right,
                    argument: other_arg,
                    retained: other_stack,
                },
            ) if worker == right => {
                borrow(argument, other_arg);
                borrow(retained, other_stack);
            }
            (Self::Reference(home), Self::Reference(b)) => {
                borrow(home, b);
            }
            (Self::Aggregate(a), Self::Aggregate(b)) if Rc::ptr_eq(a, b) => {}
            (slot @ Self::Aggregate(_), Self::Aggregate(_) | Self::Uniform(_))
            | (slot @ Self::Uniform(_), Self::Aggregate(_)) => {
                let mut tags = Vec::new();
                if !slot.tags().is_empty() && !other.tags().is_empty() {
                    tags.reserve(slot.tags().len() + other.tags().len());
                    tags.extend_from_slice(slot.tags());
                    tags.extend_from_slice(other.tags());
                    if tags.len() > 1 && tags.windows(2).any(|pair| pair[0] >= pair[1]) {
                        tags.sort_unstable();
                        tags.dedup();
                    }
                }
                let mut result = Self::Aggregate(Rc::new(Aggregate {
                    tags,
                    step_alternative: slot
                        .step_alternative()
                        .filter(|id| Some(*id) == other.step_alternative()),
                    fill: slot.fill().join(other.fill()),
                    observation: slot
                        .observation()
                        .filter(|left| {
                            other
                                .observation()
                                .is_some_and(|right| Rc::ptr_eq(left, right))
                        })
                        .cloned(),
                    fields: Vec::new(),
                }));
                let self_len = match &*slot {
                    Self::Aggregate(a) => a.fields.len(),
                    _ => 0,
                };
                let other_len = match other {
                    Self::Aggregate(a) => a.fields.len(),
                    _ => 0,
                };
                let mut keys = Vec::with_capacity(self_len + other_len);
                if let Self::Aggregate(a) = &*slot {
                    keys.extend(a.fields.iter().map(|(key, _)| key.clone()));
                }
                if let Self::Aggregate(a) = other {
                    keys.extend(a.fields.iter().map(|(key, _)| key.clone()));
                }
                if keys.len() > 1 && keys.windows(2).any(|pair| pair[0] >= pair[1]) {
                    keys.sort_unstable();
                    keys.dedup();
                }
                for key in keys {
                    // A payload field is available only in its own case. A
                    // predecessor that constructed another case contributes
                    // no value to this field.
                    let admits = |v: &Self| match &key {
                        Segment::Case(tag) if !v.tags().is_empty() => {
                            v.tags().binary_search(tag).is_ok()
                        }
                        _ => true,
                    };
                    let value = match (admits(slot), admits(other)) {
                        (true, true) => {
                            let mut value = slot.field(&key).clone();
                            value.join_with(other.field(&key), borrow, paths, arrival);
                            value
                        }
                        (true, false) => slot.field(&key).clone(),
                        (false, true) => other.field(&key).clone(),
                        (false, false) => continue,
                    };
                    *result.field_mut(&key) = value;
                }
                *slot = result;
            }
            (
                slot @ (Self::Uniform(
                    FieldDefault::Zero
                    | FieldDefault::PendingProvider
                    | FieldDefault::PendingOrZero,
                )
                | Self::Scalar(_)
                | Self::Alternatives { .. }),
                Self::Uniform(
                    FieldDefault::Zero
                    | FieldDefault::PendingProvider
                    | FieldDefault::PendingOrZero,
                )
                | Self::Scalar(_)
                | Self::Alternatives { .. },
            ) => {
                let mut pending_provider = false;
                let mut values = Vec::new();
                for (item, path, other_path) in [
                    (&*slot, left_facts, right_facts),
                    (other, right_facts, left_facts),
                ] {
                    let mut record = |value, prior: &[Assumption]| {
                        path.visit(|edge| {
                            ScalarWitness::record(&mut values, value, prior, edge, other_path)
                        });
                    };
                    match item {
                        Self::Uniform(FieldDefault::Zero) => record(Resident::Zero, &[]),
                        Self::Uniform(FieldDefault::PendingProvider) => pending_provider = true,
                        Self::Uniform(FieldDefault::PendingOrZero) => {
                            pending_provider = true;
                            record(Resident::Zero, &[]);
                        }
                        Self::Scalar(value) => record(Resident::Value(*value), &[]),
                        Self::Alternatives {
                            values: alternatives,
                            pending_provider: pending,
                        } => {
                            pending_provider |= pending;
                            for witness in alternatives {
                                record(witness.value, &witness.when);
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                *slot = if values.is_empty() && !pending_provider {
                    Self::Unknown
                } else {
                    Self::Alternatives {
                        pending_provider,
                        values,
                    }
                };
            }
            (slot, _) => *slot = Self::Unknown,
        }
    }

    /// Evaluate one atomic instruction in the caller's storage. The result is
    /// the new word, if this instruction can change it. A failed exchange can
    /// preserve the word even when the proposed replacement is unknown.
    pub(in super::super) fn after_observation<V>(
        &self,
        scalar_type: ScalarType,
        update: AtomicWordUpdate<V>,
        mut value: impl FnMut(V) -> Option<ScalarFact>,
    ) -> Option<Self> {
        let next = match update {
            AtomicWordUpdate::Stable(CellUpdate::Observe) => return None,
            AtomicWordUpdate::Stable(CellUpdate::CompareExchange {
                expected,
                replacement,
            }) => {
                let observed = self.scalar(scalar_type);
                let replacement = value(replacement);
                match (value(expected), replacement) {
                    (Some(expected), _) if observed == Some(expected) => replacement.into(),
                    (Some(expected), _) if replacement == Some(expected) => return None,
                    (Some(expected), Some(replacement)) => {
                        self.after_update(CellUpdate::CompareExchange {
                            expected,
                            replacement,
                        })
                    }
                    (Some(ScalarFact::Literal(_)), _)
                        if observed.and_then(ScalarFact::literal).is_some() =>
                    {
                        return None;
                    }
                    _ => Self::Unknown,
                }
            }
            AtomicWordUpdate::Stable(change) => change
                .try_map(value)
                .map_or(Self::Unknown, |change| self.after_update(change)),
            AtomicWordUpdate::Periodic(orbit) => {
                let step = orbit.try_map(|operand| value(operand)?.literal());
                self.map_scalars(scalar_type, |prior| {
                    step?.next(prior.literal()?).map(ScalarFact::Literal)
                })
            }
        };
        Some(next)
    }

    pub(in super::super) fn from_test(test: Assumption) -> Self {
        let word = |answer| ScalarFact::Literal(Scalar::Boolean(answer));
        if let Some(answer) = test.known_answer() {
            return Self::Scalar(word(answer));
        }
        Self::Alternatives {
            pending_provider: false,
            values: [false, true]
                .into_iter()
                .map(|answer| ScalarWitness {
                    value: Resident::Value(word(answer)),
                    when: vec![test.selected(answer)],
                })
                .collect(),
        }
    }

    pub(super) fn index_target(
        &self,
        element: impl Fn(Option<Resident>) -> Option<Location>,
    ) -> Option<Location> {
        match self {
            Self::Observed { value, .. } => value.index_target(element),
            Self::Uniform(FieldDefault::Zero) => element(Some(Resident::Zero)),
            Self::Scalar(value) => element(Some(Resident::Value(*value))),
            Self::Alternatives {
                pending_provider: false,
                values,
            } if !values.is_empty() => {
                Location::from_alternatives(values, |word| element(Some(*word)))
            }
            _ => element(None),
        }
    }

    /// A provider can publish a single comparison for this boolean when both
    /// answers establish opposite sides of that comparison.
    pub(in super::super) fn predicate(&self) -> Option<Assumption> {
        if let Some(word) = self.scalar(ScalarType::Boolean) {
            return Assumption::boolean(word);
        }
        let Self::Alternatives {
            pending_provider: false,
            values,
        } = self
        else {
            return None;
        };
        let answer = |w: &ScalarWitness| match w.value.scalar(ScalarType::Boolean)?.literal()? {
            Scalar::Boolean(bit) => Some(bit),
            _ => None,
        };
        let yes = values.iter().find(|w| answer(w) == Some(true))?;
        values.iter().find(|w| answer(w) == Some(false))?;
        yes.when.iter().copied().find(|guard| {
            values
                .iter()
                .all(|w| answer(w).is_some_and(|bit| w.when.contains(&guard.selected(bit))))
        })
    }

    pub(in super::super) fn scalar_when(value: ScalarFact, when: &[Assumption]) -> Self {
        if when.is_empty() {
            return Self::Scalar(value);
        }
        Self::Alternatives {
            pending_provider: false,
            values: vec![ScalarWitness {
                value: Resident::Value(value),
                when: when.to_vec(),
            }],
        }
    }

    /// Apply the instruction's transfer independently to every admitted
    /// resident. A mismatch preserves the actual observed word.
    pub(in super::super::super) fn after_update(&self, update: CellUpdate<ScalarFact>) -> Self {
        let expected = match update {
            CellUpdate::Observe => return self.clone(),
            CellUpdate::Replace(value) => {
                // A selected compare-exchange case can exist on only one branch.
                // Every possible prior in that case yields the proposed value.
                return match self {
                    Self::Observed { value: old, .. } => old.after_update(update),
                    Self::Alternatives {
                        pending_provider: false,
                        ..
                    } => self.map_scalars(value.ty(), |_| Some(value)),
                    _ => Self::Scalar(value),
                };
            }
            CellUpdate::CompareExchange {
                expected,
                replacement,
            } if expected == replacement => {
                return self.clone();
            }
            CellUpdate::CompareExchange { expected, .. }
            | CellUpdate::BitwiseAnd(expected)
            | CellUpdate::BitwiseOr(expected) => expected,
        };
        self.map_scalars(expected.ty(), |prior| update.next(prior))
    }

    pub(in super::super) fn map_scalars(
        &self,
        ty: ScalarType,
        mut apply: impl FnMut(ScalarFact) -> Option<ScalarFact>,
    ) -> Self {
        let pending_provider = match self {
            Self::Observed { value, .. } => return value.map_scalars(ty, apply),
            Self::Uniform(FieldDefault::PendingProvider) => return self.clone(),
            Self::Uniform(FieldDefault::PendingOrZero) => true,
            Self::Alternatives {
                pending_provider, ..
            } => *pending_provider,
            _ => return self.scalar(ty).and_then(apply).into(),
        };
        let mut values = Vec::new();
        let mut known = true;
        let visited = self.visit_witnesses(ty, |prior, when| {
            // Updating a word changes its bits on the path that supplied it.
            if let Some(word) = apply(prior) {
                ScalarWitness::record(
                    &mut values,
                    Resident::Value(word),
                    when,
                    &[],
                    BranchConditions::ANY,
                );
            } else {
                known = false;
            }
        });
        if known && visited.is_some() {
            Self::Alternatives {
                pending_provider,
                values,
            }
        } else {
            Self::Unknown
        }
    }

    pub(in super::super) fn includes_pending_provider(&self) -> bool {
        if let Self::Observed { value, .. } = self {
            return value.includes_pending_provider();
        }
        matches!(
            self,
            Self::Uniform(FieldDefault::PendingProvider)
                | Self::Uniform(FieldDefault::PendingOrZero)
                | Self::Alternatives {
                    pending_provider: true,
                    ..
                }
        )
    }

    /// Visit the locally established alternatives, with the unresolved provider alternative
    /// counted separately by the caller.
    #[cfg(test)]
    pub(in super::super) fn visit_scalars(
        &self,
        ty: ScalarType,
        mut visit: impl FnMut(ScalarFact),
    ) -> Option<()> {
        self.visit_witnesses(ty, |value, _| visit(value))
    }

    pub(in super::super) fn visit_witnesses(
        &self,
        ty: ScalarType,
        mut visit: impl FnMut(ScalarFact, &[Assumption]),
    ) -> Option<()> {
        if matches!(self, Self::Uniform(FieldDefault::PendingOrZero)) {
            visit(ScalarFact::Literal(Scalar::zero(ty)?), &[]);
            return Some(());
        }
        if let Self::Observed { value, .. } = self {
            return value.visit_witnesses(ty, visit);
        }
        if let Self::Alternatives { values, .. } = self {
            for witness in values {
                visit(witness.value.scalar(ty)?, &witness.when);
            }
        } else {
            visit(self.scalar(ty)?, &[]);
        }
        Some(())
    }

    /// A read on a selected branch can exclude values from its opposite arm.
    pub(in super::super) fn under(mut self, path: &ActiveConditions) -> Self {
        if path.unrestricted() {
            return self;
        }
        match &mut self {
            Self::Alternatives {
                pending_provider,
                values,
            } => {
                values.retain(|witness| path.permits(&witness.when));
                if values.is_empty() && !*pending_provider {
                    return Self::Unknown;
                }
            }
            Self::Observed { value, .. } => {
                if matches!(value.as_ref(), Self::Alternatives { .. }) {
                    let resident = Rc::make_mut(value);
                    *resident = std::mem::take(resident).under(path);
                }
            }
            _ => {}
        }
        self
    }

    /// Keep every explanation that can select this edge. A symbolic boolean
    /// can select either edge, and a pending provider can still supply either.
    pub(in super::super) fn assume_boolean(&self, answer: bool, memory: &mut Storage) {
        let Self::Alternatives {
            pending_provider: false,
            values,
        } = self
        else {
            return;
        };
        let possible = values.iter().filter(|word| {
            !matches!(word.value.scalar(ScalarType::Boolean).and_then(ScalarFact::literal),
                Some(Scalar::Boolean(value)) if value != answer)
        });
        memory
            .conditions
            .select(possible.map(|word| word.when.as_slice()));
    }

    /// A scalar read copies every possible word and detaches it from later writes.
    pub(in super::super) fn scalar_snapshot(&self, ty: ScalarType) -> Option<Self> {
        if let Some(value) = self.scalar(ty) {
            return Some(Self::Scalar(value));
        }
        match self {
            Self::Observed { value, .. } => value.scalar_snapshot(ty),
            Self::Alternatives {
                pending_provider: false,
                values,
            } if !values.is_empty() && values.iter().all(|w| w.value.scalar(ty).is_some()) => {
                Some(self.clone())
            }
            _ => None,
        }
    }

    pub(in super::super) fn scalar(&self, ty: ScalarType) -> Option<ScalarFact> {
        match self {
            Self::Uniform(FieldDefault::Zero) => Scalar::zero(ty).map(ScalarFact::Literal),
            Self::Observed { value, .. } => value.scalar(ty),
            Self::Scalar(value) if value.ty() == ty => Some(*value),
            Self::Alternatives {
                values,
                pending_provider: false,
            } => {
                let value = values.first()?.value.scalar(ty)?;
                values
                    .iter()
                    .all(|witness| witness.value.scalar(ty) == Some(value))
                    .then_some(value)
            }
            _ => None,
        }
    }
}

impl From<Option<ScalarFact>> for Stored {
    fn from(value: Option<ScalarFact>) -> Self {
        value.map_or(Self::Unknown, Self::Scalar)
    }
}
