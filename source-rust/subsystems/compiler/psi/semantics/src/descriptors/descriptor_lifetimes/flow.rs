// Per-machine descriptor flow. Raw rows are stable through preparation and loan
// checking. A prepared version supplies only the rows changed by its analysis.
use super::{DescriptorFlowStep, DescriptorPosition};
use crate::descriptor_results::FlatIdMap;
use std::sync::Arc;

type Rows = FlatIdMap<DescriptorPosition, DescriptorFlowStep>;

/// Adaptation can edit rows until a reader shares this particular graph.
#[derive(Clone, Default)]
pub struct RawFlow(Arc<Rows>);

impl From<Rows> for RawFlow {
    fn from(rows: Rows) -> Self {
        Self(Arc::new(rows))
    }
}

impl FromIterator<(DescriptorPosition, DescriptorFlowStep)> for RawFlow {
    fn from_iter<T: IntoIterator<Item = (DescriptorPosition, DescriptorFlowStep)>>(
        iter: T,
    ) -> Self {
        Self::from(Rows::from_iter(iter))
    }
}

impl std::ops::Deref for RawFlow {
    type Target = Rows;
    fn deref(&self) -> &Rows {
        &self.0
    }
}

impl std::ops::DerefMut for RawFlow {
    fn deref_mut(&mut self) -> &mut Rows {
        Arc::make_mut(&mut self.0)
    }
}

/// Read either the original graph or a prepared version in the same dense
/// position order. Edits never change positions or edge numbering.
pub trait DescriptorSteps {
    fn len(&self) -> usize;
    fn contains_key(&self, at: &DescriptorPosition) -> bool {
        self.index_of(at).is_some()
    }
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn index_of(&self, at: &DescriptorPosition) -> Option<usize>;
    fn row(&self, index: usize) -> (&DescriptorPosition, &DescriptorFlowStep);
    fn get(&self, at: &DescriptorPosition) -> Option<&DescriptorFlowStep> {
        Some(self.row(self.index_of(at)?).1)
    }
    fn iter(&self) -> impl ExactSizeIterator<Item = (&DescriptorPosition, &DescriptorFlowStep)> {
        (0..self.len()).map(|index| self.row(index))
    }
}

impl DescriptorSteps for Rows {
    fn len(&self) -> usize {
        self.len()
    }
    fn index_of(&self, at: &DescriptorPosition) -> Option<usize> {
        self.as_slice()
            .binary_search_by_key(at, |(position, _)| *position)
            .ok()
    }
    fn row(&self, index: usize) -> (&DescriptorPosition, &DescriptorFlowStep) {
        let (position, step) = &self.as_slice()[index];
        (position, step)
    }
}

impl<T: DescriptorSteps> DescriptorSteps for Arc<T> {
    fn len(&self) -> usize {
        (**self).len()
    }
    fn index_of(&self, at: &DescriptorPosition) -> Option<usize> {
        (**self).index_of(at)
    }
    fn row(&self, index: usize) -> (&DescriptorPosition, &DescriptorFlowStep) {
        (**self).row(index)
    }
}

impl DescriptorSteps for RawFlow {
    fn len(&self) -> usize {
        self.0.len()
    }
    fn index_of(&self, at: &DescriptorPosition) -> Option<usize> {
        self.0.index_of(at)
    }
    fn row(&self, index: usize) -> (&DescriptorPosition, &DescriptorFlowStep) {
        self.0.row(index)
    }
}

/// No secondary index is allocated until a step changes. Keep overrides
/// packed so that editing one row never copies the raw graph.
#[derive(Clone, Default)]
pub struct PreparedFlow {
    raw: RawFlow,
    slots: Vec<usize>,
    edits: Vec<DescriptorFlowStep>,
}

impl PreparedFlow {
    pub(crate) fn new(raw: &RawFlow) -> Self {
        Self {
            raw: raw.clone(),
            slots: Vec::new(),
            edits: Vec::new(),
        }
    }

    pub(crate) fn replace(&mut self, index: usize, step: DescriptorFlowStep) {
        if self.slots.is_empty() {
            self.slots.resize(self.raw.len(), usize::MAX);
        }
        let slot = &mut self.slots[index];
        if *slot == usize::MAX {
            *slot = self.edits.len();
            self.edits.push(step);
        } else {
            self.edits[*slot] = step;
        }
    }

    pub(crate) fn compact(&mut self) {
        self.edits.shrink_to_fit();
    }

    pub fn get_mut(&mut self, at: &DescriptorPosition) -> Option<&mut DescriptorFlowStep> {
        let index = self.raw.index_of(at)?;
        if self.slots.is_empty() || self.slots[index] == usize::MAX {
            self.replace(index, self.raw.row(index).1.clone());
        }
        Some(&mut self.edits[self.slots[index]])
    }
}

impl DescriptorSteps for PreparedFlow {
    fn len(&self) -> usize {
        self.raw.len()
    }
    fn index_of(&self, at: &DescriptorPosition) -> Option<usize> {
        self.raw.index_of(at)
    }
    fn row(&self, index: usize) -> (&DescriptorPosition, &DescriptorFlowStep) {
        let (position, original) = self.raw.row(index);
        let step = match self.slots.get(index) {
            None | Some(&usize::MAX) => original,
            Some(&slot) => &self.edits[slot],
        };
        (position, step)
    }
}

impl std::ops::Index<&DescriptorPosition> for PreparedFlow {
    type Output = DescriptorFlowStep;
    fn index(&self, at: &DescriptorPosition) -> &Self::Output {
        self.get(at).expect("missing prepared descriptor position")
    }
}

impl<'a> IntoIterator for &'a RawFlow {
    type Item = (&'a DescriptorPosition, &'a DescriptorFlowStep);
    type IntoIter = <&'a Rows as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter {
        self.0.as_ref().into_iter()
    }
}

impl<'a> IntoIterator for &'a mut RawFlow {
    type Item = (&'a DescriptorPosition, &'a mut DescriptorFlowStep);
    type IntoIter = <&'a mut Rows as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter {
        Arc::make_mut(&mut self.0).into_iter()
    }
}
