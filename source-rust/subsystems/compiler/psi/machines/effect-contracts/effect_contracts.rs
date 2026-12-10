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

impl<Parameter: Ord + Copy> ContractDependency<bool, Vec<Parameter>> {
    /// Normalize an OR term associatively, commutatively and idempotently.
    /// `true` absorbs every binder projection.
    pub fn normalize(&mut self) {
        if self.concrete {
            self.parameters.clear();
        } else {
            self.parameters.sort_unstable();
            self.parameters.dedup();
        }
    }

    pub fn is_normalized(&self) -> bool {
        !(self.concrete && !self.parameters.is_empty())
            && self.parameters.windows(2).all(|pair| pair[0] < pair[1])
    }

    pub fn insert_parameter(&mut self, parameter: Parameter) {
        if self.concrete {
            return;
        }
        if let Err(position) = self.parameters.binary_search(&parameter) {
            self.parameters.insert(position, parameter);
        }
    }

    /// Join another normalized OR term into `self`, keeping canonical form.
    pub fn join(&mut self, other: &Self) {
        if self.concrete || other.concrete {
            self.concrete = true;
            self.parameters.clear();
            return;
        }
        if other.parameters.is_empty() {
            return;
        }
        self.parameters.extend_from_slice(&other.parameters);
        self.parameters.sort_unstable();
        self.parameters.dedup();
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
        self.concrete.sort_unstable();
        self.concrete.dedup();
        self.parameters.sort_unstable();
        self.parameters.dedup();
    }

    pub fn is_normalized(&self) -> bool {
        self.concrete.windows(2).all(|pair| pair[0] < pair[1])
            && self.parameters.windows(2).all(|pair| pair[0] < pair[1])
    }

    pub fn extend_concrete(&mut self, items: &[Item]) {
        if items.is_empty() {
            return;
        }
        self.concrete.extend_from_slice(items);
        self.concrete.sort_unstable();
        self.concrete.dedup();
    }

    pub fn insert_parameter(&mut self, parameter: Parameter) {
        if let Err(position) = self.parameters.binary_search(&parameter) {
            self.parameters.insert(position, parameter);
        }
    }

    /// Join another set-union term into `self`, keeping canonical form.
    pub fn join(&mut self, other: &Self) {
        self.extend_concrete(&other.concrete);
        if other.parameters.is_empty() {
            return;
        }
        self.parameters.extend_from_slice(&other.parameters);
        self.parameters.sort_unstable();
        self.parameters.dedup();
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
        union.sort_unstable();
        union.dedup();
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
