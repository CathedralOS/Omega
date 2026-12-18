// Guarded normal-return effect summaries (`NormalEffects`) for selected
// providers, capturing ordered atomic observations, waits, lock acquisitions,
// writes, returned scalars, and exact returned reference origins.
//
// Each `NormalEffects` holds a finite set of `NormalReturn` paths whose
// `Decision` guards refer only to scalar inputs, plus `ReturnedReference`
// entries mapping returned structural fields back to their exact shared-borrow
// parameter sources. When composing a callee into a caller (`append_call`), we
// take the feasible path product under a size budget tied to `program_size`,
// running `compact_stores` to drop overwritten fixed-path writes that occur
// before any intervening wait, acquisition, or observation.
//
// Callee-first traversal lives in `calls.rs`; body extraction lives in
// `sequence.rs`; guard lock extraction lives in `guards.rs`; and caller-side
// replay lives in `receive.rs`.

mod calls;
mod guards;
mod receive;
mod sequence;
use crate::synchronization::progress::condition::Selector;

use super::activation::Bindings;
use super::storage::{Storage, Stored};
use crate::synchronization::Scalar;
use crate::synchronization::progress::{ProgressFailure, ProgressScope, ScalarFact};
use crate::synchronization::spin::{
    AtomicWordUpdate, CellUpdate, Operand, SpinCondition, SpinWait, Subject,
};
pub(in crate::storage::synchronization) use calls::normal_effects;
pub(in crate::storage::synchronization) use guards::guard_locks;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct Acquisition {
    pub(in crate::storage::synchronization) subject: Subject,
    pub(in crate::storage::synchronization) held: Scalar,
    pub(in crate::storage::synchronization) blocked: SpinCondition,
    pub(in crate::storage::synchronization) update: CellUpdate<ScalarFact>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct AtomicWrite {
    pub(in crate::storage::synchronization) subject: Subject,
    pub(in crate::storage::synchronization) value: Operand,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Effect {
    Observe {
        subject: Subject,
        scalar_type: semantic_vocabulary::ScalarType,
        update: AtomicWordUpdate<Operand>,
    },
    Wait(Box<SpinWait>),
    Acquire(Acquisition),
    Write(AtomicWrite),
}

impl Effect {
    fn requires_progress(&self) -> bool {
        matches!(self, Self::Wait(_) | Self::Acquire(_))
    }
}

/// Every retained alternative is a complete normal return. Its conditions
/// refer only to scalar inputs, and its events name the borrowed words as
/// observed in that alternative's execution order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalEffects {
    paths: Vec<NormalReturn>,
    /// For a structural return, the checked field and its exact source in the caller.
    pub(in crate::storage::synchronization) references: Vec<ReturnedReference>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct ReturnedReference {
    pub(in crate::storage::synchronization) field: Vec<terminal_psi::StructuralPathSegment>,
    pub(in crate::storage::synchronization) source: Subject,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct NormalReturn {
    when: Vec<Decision>, // Scalar-input guards that must hold for this return path.
    events: Vec<Effect>, // Ordered atomic observations, waits, acquisitions, and writes.
    scalar_result: Option<ReturnedScalar>, // Returned scalar operand or observation ordinal, if any.
}

/// A read ordinal counts observations in this one returned event sequence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReturnedScalar {
    Operand(Operand),
    Observation {
        ordinal: usize,
        scalar_type: semantic_vocabulary::ScalarType,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Decision {
    selector: Selector, // Canonicalized scalar predicate (see `Decision::new`).
    answer: bool,       // Required boolean outcome of `selector` on this path.
}

impl Decision {
    fn new(selector: Selector, answer: bool) -> Self {
        let (selector, inverted) = selector.canonical();
        Self {
            selector,
            answer: answer != inverted,
        }
    }

    fn answer_for(&self, test: Selector) -> Option<bool> {
        let (selector, inverted) = test.canonical();
        (selector == self.selector).then_some(self.answer != inverted)
    }
}

impl Default for NormalEffects {
    fn default() -> Self {
        Self {
            paths: vec![NormalReturn::default()],
            references: Vec::new(),
        }
    }
}

impl NormalReturn {
    fn compact_stores(&mut self) {
        if self.events.len() <= 1 {
            return;
        }
        let mut later = Vec::new();
        self.events.reverse();
        self.events.retain(|effect| match effect {
            Effect::Write(write) => write.subject.fixed_path().is_none_or(|path| {
                match later.binary_search_by(|(param, existing): &(usize, Vec<_>)| {
                    param
                        .cmp(&write.subject.parameter)
                        .then_with(|| existing.cmp(&path))
                }) {
                    Ok(_) => false,
                    Err(index) => {
                        later.insert(index, (write.subject.parameter, path));
                        true
                    }
                }
            }),
            Effect::Wait(_) | Effect::Acquire(_) | Effect::Observe { .. } => {
                later.clear();
                true
            }
        });
        self.events.reverse();
    }

    fn assume(&mut self, condition: Decision) -> bool {
        if let Some(literal) = condition.selector.answer(&|_| None, &Default::default()) {
            return literal == condition.answer;
        }
        if let Some(previous) = self
            .when
            .iter()
            .find(|guard| guard.selector == condition.selector)
        {
            return previous.answer == condition.answer;
        }
        self.when.push(condition);
        true
    }

    fn size(&self) -> usize {
        1 + self.events.len() + self.when.len()
    }
}

impl NormalEffects {
    /// Decide only choices that can change the scalar forwarded by the caller.
    /// The enclosing analysis records these same guards on its returned paths.
    fn returned_scalar(
        &mut self,
        decide: &mut impl FnMut(Selector) -> Option<bool>,
    ) -> Option<ReturnedScalar> {
        let first = self.paths.first()?.scalar_result?;
        if self
            .paths
            .iter()
            .all(|path| path.scalar_result == Some(first))
        {
            return Some(first);
        }
        let mut feasible = Vec::new();
        for path in std::mem::take(&mut self.paths) {
            let mut selected = true;
            for guard in &path.when {
                let answer = guard
                    .selector
                    .answer(&|_| None, &Default::default())
                    .or_else(|| decide(guard.selector))?;
                if answer != guard.answer {
                    selected = false;
                    break;
                }
            }
            if selected {
                feasible.push(path);
            }
        }
        self.paths = feasible;
        let result = self.paths.first()?.scalar_result?;
        self.paths
            .iter()
            .all(|path| path.scalar_result == Some(result))
            .then_some(result)
    }

    fn observation_count(&self) -> Option<usize> {
        let mut counts = self.paths.iter().map(|path| {
            path.events
                .iter()
                .filter(|event| matches!(event, Effect::Observe { .. }))
                .count()
        });
        let first = counts.next()?;
        counts.all(|count| count == first).then_some(first)
    }

    fn returned_guard(
        module: &terminal_psi::TerminalModule,
        machine: &terminal_psi::TerminalMachine,
    ) -> Option<Self> {
        let guard = guards::guard_locks(module, machine.id, |_| None)?;
        let mut effects = Self::default();
        for acquisition in guard.acquisitions {
            effects.push(Effect::Acquire(acquisition));
        }
        effects.record_returned_references(module, machine)?;
        Some(effects)
    }

    fn record_returned_references(
        &mut self,
        module: &terminal_psi::TerminalModule,
        machine: &terminal_psi::TerminalMachine,
    ) -> Option<()> {
        let result = machine.result.structural()?;
        if result.reference_sources.is_empty() {
            return None;
        }
        for field in &result.reference_sources {
            // The checked body publishes its actual result origins. A lifetime
            // group can name several inputs without identifying this field.
            let [source] = field.sources.as_slice() else {
                return None;
            };
            let source = source.parameter()?;
            if source.access != terminal_psi::StructuralAccess::SharedBorrow {
                return None;
            }
            let source =
                crate::synchronization::LockSubject::from_returned_source(module, machine, source)?;
            self.references.push(ReturnedReference {
                field: field.path.clone(),
                source: source.to_spin_subject()?,
            });
        }
        Some(())
    }

    pub(super) fn bind_result(
        &self,
        operation: &terminal_psi::Operation,
        actuals: &[terminal_psi::StructuralArgument],
        bindings: &mut Bindings<'_>,
        memory: &mut Storage,
    ) -> Option<()> {
        if self.references.is_empty() {
            return Some(());
        }
        let result = operation.result.structural()?;
        let root = memory.allocate(Stored::Unknown);
        for reference in &self.references {
            let subject = &reference.source;
            let actual = actuals.get(subject.parameter)?;
            let input = memory.locate(bindings, actual.place, &actual.path)?;
            let source = memory.project(input, &subject.fixed_path()?)?;
            let descriptor = memory.project(root.clone(), &reference.field)?;
            memory.set(&descriptor, Stored::Reference(source));
        }
        bindings.places.insert(result.place, root);
        Some(())
    }

    fn none() -> Self {
        Self {
            paths: Vec::new(),
            references: Vec::new(),
        }
    }

    fn assume(&mut self, condition: Decision) {
        self.paths.retain_mut(|path| path.assume(condition));
    }

    fn push(&mut self, effect: Effect) {
        if let Some((last, rest)) = self.paths.split_last_mut() {
            for path in rest {
                path.events.push(effect.clone());
            }
            last.events.push(effect);
        }
    }

    fn compact_stores(&mut self) {
        for path in &mut self.paths {
            path.compact_stores();
        }
    }

    fn add_returns(&mut self, mut other: Self, limit: usize) -> Option<()> {
        self.paths.append(&mut other.paths);
        (self.paths.len() <= limit).then_some(())
    }

    fn append_call(&mut self, callee: Self, program_size: usize) -> Option<()> {
        if self.paths.is_empty() || callee.paths.is_empty() {
            self.paths.clear();
            return Some(());
        }
        let limit = program_size
            .saturating_add(1)
            .max(callee.paths.iter().map(NormalReturn::size).sum());
        let mut results = Vec::with_capacity(self.paths.len().saturating_mul(callee.paths.len()));
        let mut size = 0;
        for prefix in &self.paths {
            for suffix in &callee.paths {
                let mut path = prefix.clone();
                if !suffix.when.iter().all(|condition| path.assume(*condition)) {
                    continue;
                }
                path.events.extend_from_slice(&suffix.events);
                if size + path.size() > limit {
                    path.compact_stores();
                }
                size += path.size();
                if size > limit {
                    return None;
                }
                results.push(path);
            }
        }
        self.paths = results;
        Some(())
    }

    pub fn requires_progress(&self) -> bool {
        self.paths
            .iter()
            .flat_map(|p| &p.events)
            .any(Effect::requires_progress)
    }

    pub(in crate::storage::synchronization) fn map_operands(
        &mut self,
        mut apply: impl Copy + Fn(Operand) -> Option<Operand>,
    ) -> Option<()> {
        for path in &mut self.paths {
            if let Some(ReturnedScalar::Operand(value)) = &mut path.scalar_result {
                *value = apply(*value)?;
            }
            for condition in &mut path.when {
                condition.selector.map_operands(&mut apply)?;
                *condition = Decision::new(condition.selector, condition.answer);
            }
            for event in &mut path.events {
                match event {
                    Effect::Write(write) => write.value = apply(write.value)?,
                    Effect::Observe { update, .. } => *update = update.try_map(apply)?,
                    Effect::Wait(wait) => wait.map_predicate_operands(apply)?,
                    Effect::Acquire(_) => {}
                }
            }
        }
        Some(())
    }

    pub(in crate::storage::synchronization) fn map_subjects(
        &mut self,
        mut apply: impl FnMut(&mut Subject) -> Option<()>,
    ) -> Option<()> {
        for path in &mut self.paths {
            for event in &mut path.events {
                match event {
                    Effect::Observe { subject, .. } => apply(subject)?,
                    Effect::Acquire(acquisition) => apply(&mut acquisition.subject)?,
                    Effect::Write(write) => apply(&mut write.subject)?,
                    Effect::Wait(wait) => wait.map_subjects(&mut apply)?,
                }
            }
        }
        Some(())
    }
}
