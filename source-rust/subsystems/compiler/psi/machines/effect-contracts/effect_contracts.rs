// Effect-contract dependencies represent a machine's operational effects
// (suspension, blocking, crashes, termination, service reach, and write frames)
// as a join-semilattice over two parts: a `concrete` contribution from the
// machine's own body, plus `parameters` naming static callback binders whose
// selected callees contribute additional effects when instantiated.
//
// Canonical form keeps every vector strictly increasing and deduplicated; for
// boolean OR terms (`ContractDependency<bool, Vec<Parameter>>`), `concrete ==
// true` absorbs all binder projections and clears `parameters`. Merging sorted
// rows (`union_sorted_rows`) runs a read-only pass to count missing entries,
// resizes once, and merges backwards in place so repeated joins reuse existing
// capacity without intermediate allocations.

// This module owns the algebraic representation, normalization, substitution,
// evaluation, and digest commitment of effect dependencies. Collecting raw
// effects from machine bodies belongs to the checking pipeline.

// Unit tests for boolean dependencies, set unions, write frames, and template
// commitments live in `tests.rs` alongside this file.

//! Effects that a Psi program retains over explicit parameter positions.
#![forbid(unsafe_code)]
mod commitment;
mod write_frames;

pub use commitment::{template_contract_commitment, validate_published_dependency};
#[cfg(test)]
pub(crate) use write_frames::is_normalized_write_frame_dependency;
pub use write_frames::{
    PortableWriteEntry, PortableWriteFrameDependency, PortableWriteFrameMapping,
    PortableWriteFrameTarget, WriteFrameBinderMapping, WriteFrameDependency, WriteFrameTarget,
    commit_published_write_frame, evaluate_write_frame_dependency,
    hash_portable_write_frame_dependency, is_normalized_write_frame_paths,
    join_write_frame_dependency, normalize_write_frame_dependency, normalize_write_frame_paths,
    substitute_write_frame_dependency, validate_published_write_frame_dependency,
};

/// A capability use retained in a callable behavior policy.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum CapabilityFlowKind {
    #[default]
    Uses,
    Returns,
    Acquires,
    Stores,
    Derives,
}

impl CapabilityFlowKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Uses => "uses",
            Self::Returns => "returns",
            Self::Acquires => "acquires",
            Self::Stores => "stores",
            Self::Derives => "derives",
        }
    }
}

// A helper adds its own effects and those of its exact callback
// parameters. The same expression is built with local vectors, retained
// in checked arenas, and normalized to binder positions for publication.
// Reach and operational effects differ only in the fixed value's type.
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct ContractDependency<Contribution, Parameters> {
    pub concrete: Contribution, // Fixed effects from this machine's own body; `true` absorbs `parameters` for boolean terms.
    pub parameters: Parameters, // Strictly increasing callback binder positions when normalized.
}

impl<Parameters: Default> From<bool> for ContractDependency<bool, Parameters> {
    fn from(concrete: bool) -> Self {
        Self {
            concrete,
            parameters: Parameters::default(),
        }
    }
}

impl<Parameter> ContractDependency<bool, Vec<Parameter>> {
    pub fn parameter(parameter: Parameter, possible: bool) -> Self {
        Self {
            concrete: false,
            parameters: possible.then_some(parameter).into_iter().collect(),
        }
    }

    pub fn possible(&self) -> bool {
        self.concrete || !self.parameters.is_empty()
    }
}

fn is_strictly_increasing<T: Ord>(items: &[T]) -> bool {
    items.windows(2).all(|pair| pair[0] < pair[1])
}

fn sort_and_dedup<T: Ord>(items: &mut Vec<T>) {
    if items.len() <= 1 || is_strictly_increasing(items) {
        return;
    }
    items.sort_unstable();
    items.dedup();
}

fn insert_unique_sorted<T: Ord>(items: &mut Vec<T>, item: T) {
    if let Some(last) = items.last() {
        match last.cmp(&item) {
            std::cmp::Ordering::Less => {
                items.push(item);
                return;
            }
            std::cmp::Ordering::Equal => return,
            std::cmp::Ordering::Greater => {}
        }
    } else {
        items.push(item);
        return;
    }
    match items[0].cmp(&item) {
        std::cmp::Ordering::Greater => {
            items.push(item);
            items.rotate_right(1);
            return;
        }
        std::cmp::Ordering::Equal => return,
        std::cmp::Ordering::Less => {}
    }
    let last_index = items.len() - 1;
    if last_index == 1 {
        items.push(item);
        items[1..].rotate_right(1);
        return;
    }
    if let Err(insert_index) = items[1..last_index].binary_search(&item) {
        items.push(item);
        items[1 + insert_index..].rotate_right(1);
    }
}

/// Merge strictly increasing rows of service IDs or binder positions.
/// Return whether the destination grew. Count only absent entries before
/// growing, then merge backwards until the unread prefix is in place.
pub fn union_sorted_dependencies<T: Ord + Copy>(target: &mut Vec<T>, source: &[T]) -> bool {
    union_sorted_rows(target, source, T::eq, || source[0])
}

// A row can cover later entries in its own namespace. Both inputs are
// canonical, and the caller has removed target rows subsumed by the source.
// The empty slot factory lets owned rows move without cloning their payloads.
fn union_sorted_rows<T: Ord + Clone>(
    target: &mut Vec<T>,
    source: &[T],
    covers: impl Fn(&T, &T) -> bool,
    empty_slot: impl FnMut() -> T,
) -> bool {
    let Some(first) = source.first() else {
        return false;
    };
    if target
        .last()
        .is_none_or(|last| last < first && !covers(last, first))
    {
        target.extend_from_slice(source);
        return true;
    }

    let mut target_end = 0;
    let mut missing = 0;
    for item in source {
        while target_end < target.len() && &target[target_end] <= item {
            target_end += 1;
        }
        if target_end == 0 || !covers(&target[target_end - 1], item) {
            missing += 1;
        }
    }
    if missing == 0 {
        return false;
    }

    target_end = target.len();
    let mut output_end = target_end + missing;
    target.resize_with(output_end, empty_slot);
    for item in source.iter().rev() {
        while output_end > target_end && target_end > 0 && &target[target_end - 1] > item {
            target_end -= 1;
            output_end -= 1;
            target.swap(output_end, target_end);
        }
        if output_end == target_end {
            break;
        }
        if target_end == 0 || !covers(&target[target_end - 1], item) {
            output_end -= 1;
            target[output_end] = item.clone();
        }
    }
    debug_assert_eq!(output_end, target_end);
    true
}

fn extend_sorted_dedup<T: Ord + Copy>(destination: &mut Vec<T>, source: &[T]) {
    sort_and_dedup(destination);
    merge_into_sorted_set(destination, source);
}

fn append_compacting<T: Ord>(destination: &mut Vec<T>, item: T) {
    if destination.len() < destination.capacity() {
        destination.push(item);
        return;
    }
    sort_and_dedup(destination);
    if destination.len() < destination.capacity() || destination.binary_search(&item).is_err() {
        destination.push(item);
    }
}

// The destination is already canonical. Only check the incoming row.
fn merge_into_sorted_set<T: Ord + Copy>(destination: &mut Vec<T>, source: &[T]) {
    if let &[item] = source {
        insert_unique_sorted(destination, item);
    } else if is_strictly_increasing(source) {
        union_sorted_dependencies(destination, source);
    } else {
        // An unnormalized row can repeat a contribution within the same slice.
        // Compact when full so duplicates never force extra capacity growth.
        for &item in source {
            append_compacting(destination, item);
        }
        sort_and_dedup(destination);
    }
}

impl<Parameter: Ord + Copy> ContractDependency<bool, Vec<Parameter>> {
    /// Normalize an OR term associatively, commutatively and idempotently.
    /// `true` absorbs every binder projection.
    pub fn normalize(&mut self) {
        if self.concrete {
            self.parameters.clear();
        } else {
            sort_and_dedup(&mut self.parameters);
        }
    }

    pub fn is_normalized(&self) -> bool {
        !(self.concrete && !self.parameters.is_empty()) && is_strictly_increasing(&self.parameters)
    }

    pub fn insert_parameter(&mut self, parameter: Parameter) {
        if self.concrete {
            return;
        }
        insert_unique_sorted(&mut self.parameters, parameter);
    }

    /// Join another normalized OR term into `self`, keeping canonical form.
    pub fn join(&mut self, other: &Self) {
        if self.concrete || other.concrete {
            self.concrete = true;
            self.parameters.clear();
            return;
        }
        extend_sorted_dedup(&mut self.parameters, &other.parameters);
    }

    /// Substitute each binder projection with its selected boolean contract.
    pub fn evaluate<E>(
        &self,
        mut selected: impl FnMut(Parameter) -> Result<bool, E>,
    ) -> Result<bool, E> {
        if self.concrete {
            return Ok(true);
        }
        let mut possible = false;
        for &parameter in &self.parameters {
            possible |= selected(parameter)?;
        }
        Ok(possible)
    }

    /// Map binder projections into another binder namespace (forwarding or renaming).
    pub fn substitute<Target: Ord + Copy, E>(
        &self,
        mut map: impl FnMut(Parameter) -> Result<ContractDependency<bool, Vec<Target>>, E>,
    ) -> Result<ContractDependency<bool, Vec<Target>>, E> {
        if self.concrete {
            return Ok(true.into());
        }
        let mut result = ContractDependency::<bool, Vec<Target>>::default();
        for &parameter in &self.parameters {
            let mapped = map(parameter)?;
            if mapped.concrete {
                return Ok(true.into());
            }
            result.parameters.extend_from_slice(&mapped.parameters);
        }
        result.normalize();
        Ok(result)
    }
}

impl<Item: Ord + Copy, Parameter: Ord + Copy> ContractDependency<Vec<Item>, Vec<Parameter>> {
    /// Normalize a set-union term associatively, commutatively and idempotently.
    pub fn normalize(&mut self) {
        sort_and_dedup(&mut self.concrete);
        sort_and_dedup(&mut self.parameters);
    }

    pub fn is_normalized(&self) -> bool {
        is_strictly_increasing(&self.concrete) && is_strictly_increasing(&self.parameters)
    }

    pub fn extend_concrete(&mut self, items: &[Item]) {
        extend_sorted_dedup(&mut self.concrete, items);
    }

    pub fn insert_parameter(&mut self, parameter: Parameter) {
        insert_unique_sorted(&mut self.parameters, parameter);
    }

    /// Join another set-union term into `self`, keeping canonical form.
    pub fn join(&mut self, other: &Self) {
        extend_sorted_dedup(&mut self.concrete, &other.concrete);
        extend_sorted_dedup(&mut self.parameters, &other.parameters);
    }

    /// Join a callee's reach into the caller. Bindings are sorted by callee
    /// binder. Borrow selected services only for binders that are not forwarded.
    /// Discard the partial union if selection fails.
    pub fn join_forwarded<'a, E>(
        &mut self,
        callee: &Self,
        bindings: &[(Parameter, Parameter)],
        mut selected: impl FnMut(Parameter) -> Result<&'a [Item], E>,
    ) -> Result<(), E>
    where
        Item: 'a,
    {
        self.normalize();
        merge_into_sorted_set(&mut self.concrete, &callee.concrete);
        let mut forwarded_parameters = false;
        for &binder in &callee.parameters {
            match bindings.binary_search_by_key(&binder, |&(source, _)| source) {
                Ok(position) => {
                    append_compacting(&mut self.parameters, bindings[position].1);
                    forwarded_parameters = true;
                }
                Err(_) => merge_into_sorted_set(&mut self.concrete, selected(binder)?),
            }
        }
        if forwarded_parameters {
            sort_and_dedup(&mut self.parameters);
        }
        Ok(())
    }

    /// Evaluate the union against each binder's selected concrete set.
    pub fn evaluate<'a, E>(
        &self,
        mut selected: impl FnMut(Parameter) -> Result<&'a [Item], E>,
    ) -> Result<Vec<Item>, E>
    where
        Item: 'a,
    {
        // Keep only the union as we go. Resolve each binder in order even
        // when every contribution so far was already present.
        let mut union = self.concrete.clone();
        sort_and_dedup(&mut union);
        for &parameter in &self.parameters {
            merge_into_sorted_set(&mut union, selected(parameter)?);
        }
        Ok(union)
    }

    /// Map binder projections into another binder namespace (forwarding or renaming).
    pub fn substitute<Target: Ord + Copy, E>(
        &self,
        mut map: impl FnMut(Parameter) -> Result<ContractDependency<Vec<Item>, Vec<Target>>, E>,
    ) -> Result<ContractDependency<Vec<Item>, Vec<Target>>, E> {
        let mut result = ContractDependency {
            concrete: self.concrete.clone(),
            parameters: Vec::new(),
        };
        for &parameter in &self.parameters {
            let mapped = map(parameter)?;
            result.concrete.extend_from_slice(&mapped.concrete);
            result.parameters.extend_from_slice(&mapped.parameters);
        }
        result.normalize();
        Ok(result)
    }
}

#[cfg(test)]
mod tests;
