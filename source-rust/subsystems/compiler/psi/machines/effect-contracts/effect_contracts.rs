//! Effects that a Psi program retains over explicit parameter positions.
#![forbid(unsafe_code)]
mod commitment;
mod write_frames;

pub use commitment::{
    template_contract_commitment, validate_published_dependency, validate_published_set_dependency,
};
pub use write_frames::{
    PortableWriteEntry, PortableWriteFrameDependency, PortableWriteFrameMapping,
    PortableWriteFrameTarget, WriteFrameBinderMapping, WriteFrameDependency, WriteFrameTarget,
    commit_published_write_frame, evaluate_write_frame_dependency,
    hash_portable_write_frame_dependency, is_normalized_write_frame_dependency,
    is_normalized_write_frame_paths, join_write_frame_dependency, normalize_write_frame_dependency,
    normalize_write_frame_paths, substitute_write_frame_dependency,
    validate_published_write_frame_dependency,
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
    pub concrete: Contribution,
    pub parameters: Parameters,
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

fn sorted_contains<T: Ord>(sorted: &[T], item: &T) -> bool {
    if sorted.is_empty() {
        return false;
    }
    let first = &sorted[0];
    if item <= first {
        return item == first;
    }
    let last_index = sorted.len() - 1;
    let last = &sorted[last_index];
    if item >= last {
        return item == last;
    }
    if last_index <= 1 {
        return false;
    }
    sorted[1..last_index].binary_search(item).is_ok()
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
            items.insert(0, item);
            return;
        }
        std::cmp::Ordering::Equal => return,
        std::cmp::Ordering::Less => {}
    }
    let last_index = items.len() - 1;
    if last_index == 1 {
        items.insert(1, item);
        return;
    }
    if let Err(insert_index) = items[1..last_index].binary_search(&item) {
        items.insert(1 + insert_index, item);
    }
}

/// Merge strictly increasing rows of service IDs or binder positions.
/// Return whether the destination grew. Count only absent entries before
/// growing, then merge backwards until the unread prefix is in place.
pub fn union_sorted_dependencies<T: Ord + Copy>(target: &mut Vec<T>, source: &[T]) -> bool {
    let Some(&first) = source.first() else {
        return false;
    };
    if target.last().is_none_or(|&last| last < first) {
        target.extend_from_slice(source);
        return true;
    }

    let mut target_index = 0;
    let mut missing = 0;
    for (source_index, &item) in source.iter().enumerate() {
        while target_index < target.len() && target[target_index] < item {
            target_index += 1;
        }
        if target_index == target.len() {
            if missing == 0 {
                target.extend_from_slice(&source[source_index..]);
                return true;
            }
            missing += source.len() - source_index;
            break;
        }
        if target[target_index] == item {
            target_index += 1;
        } else {
            missing += 1;
        }
    }
    if missing == 0 {
        return false;
    }

    let mut target_end = target.len();
    let mut source_end = source.len();
    let mut output_end = target_end + missing;
    target.resize(output_end, first);
    while output_end > target_end {
        let item = source[source_end - 1];
        output_end -= 1;
        if target_end > 0 && target[target_end - 1] > item {
            target_end -= 1;
            target[output_end] = target[target_end];
        } else {
            if target_end > 0 && target[target_end - 1] == item {
                target_end -= 1;
            }
            source_end -= 1;
            target[output_end] = item;
        }
    }
    true
}

fn extend_sorted_dedup<T: Ord + Copy>(destination: &mut Vec<T>, source: &[T]) {
    sort_and_dedup(destination);
    if let &[item] = source {
        insert_unique_sorted(destination, item);
    } else if is_strictly_increasing(source) {
        union_sorted_dependencies(destination, source);
    } else {
        // An unnormalized row can repeat a contribution within the same slice.
        for &item in source {
            insert_unique_sorted(destination, item);
        }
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

    /// Evaluate the union against each binder's selected concrete set.
    pub fn evaluate<'a, E>(
        &self,
        mut selected: impl FnMut(Parameter) -> Result<&'a [Item], E>,
    ) -> Result<Vec<Item>, E>
    where
        Item: 'a,
    {
        let mut union = self.concrete.clone();
        for &parameter in &self.parameters {
            union.extend_from_slice(selected(parameter)?);
        }
        sort_and_dedup(&mut union);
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
