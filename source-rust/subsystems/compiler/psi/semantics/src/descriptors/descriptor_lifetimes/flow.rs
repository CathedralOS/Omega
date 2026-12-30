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

    pub(crate) fn has_fallthroughs(&self) -> bool {
        (0..self.raw.len()).any(|index| self.row(index).1.fallthrough.is_some())
    }

    pub(crate) fn materialize_fallthroughs(&mut self) {
        let len = self.raw.len();
        for index in 0..len {
            let needs = match self.slots.get(index) {
                None | Some(&usize::MAX) => self.raw.row(index).1.fallthrough.is_some(),
                Some(&slot) => self.edits[slot].fallthrough.is_some(),
            };
            if needs {
                if self.slots.is_empty() || self.slots[index] == usize::MAX {
                    let mut step = self.raw.row(index).1.clone();
                    step.materialize_fallthrough();
                    self.replace(index, step);
                } else {
                    self.edits[self.slots[index]].materialize_fallthrough();
                }
            }
        }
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

#[cfg(test)]
mod fallthrough_tests {
    use super::*;
    use crate::descriptor_lifetimes::{DescriptorFlowEdge, FlowPredecessors, FlowSuccessors};
    use semantic_vocabulary::BlockId;

    #[test]
    fn flow_successors_fallthrough_matches_materialized_edges_and_hydrates_for_stage06() {
        let block = BlockId::new(1).expect("block 1");
        let p0 = (block, 0);
        let p1 = (block, 1);
        let p2 = (block, 2);

        let mut fallthrough_step = DescriptorFlowStep::default();
        fallthrough_step.set_fallthrough(p1);
        assert!(
            fallthrough_step.successors.is_empty(),
            "inline fallthrough must avoid heap Vec allocation"
        );
        assert_eq!(fallthrough_step.fallthrough, Some(p1));
        assert_eq!(fallthrough_step.successor_count(), 1);
        assert_eq!(fallthrough_step.plain_fallthrough_target(), Some(p1));
        assert!(matches!(
            fallthrough_step.flow_successors(),
            FlowSuccessors::Fallthrough(target) if target == p1
        ));

        let branch_step = DescriptorFlowStep {
            successors: vec![
                DescriptorFlowEdge {
                    bindings: Vec::new(),
                    borrowed_header_ends: std::sync::Arc::from([]),
                    definitions: Vec::new(),
                    edge: None,
                    effects: Vec::new(),
                    target: p2,
                    parameters: Vec::new(),
                },
                DescriptorFlowEdge {
                    bindings: Vec::new(),
                    borrowed_header_ends: std::sync::Arc::from([]),
                    definitions: Vec::new(),
                    edge: None,
                    effects: Vec::new(),
                    target: p0,
                    parameters: Vec::new(),
                },
            ],
            ..Default::default()
        };

        let mut compact_rows = Rows::default();
        compact_rows.insert(p0, fallthrough_step.clone());
        compact_rows.insert(p1, branch_step.clone());
        compact_rows.insert(p2, DescriptorFlowStep::default());
        let raw_flow = RawFlow::from(compact_rows);
        let compact_prepared = PreparedFlow::new(&raw_flow);
        assert!(compact_prepared.has_fallthroughs());

        let mut materialized_step = fallthrough_step;
        materialized_step.materialize_fallthrough();
        assert_eq!(materialized_step.fallthrough, None);
        assert_eq!(materialized_step.successors.len(), 1);
        assert_eq!(materialized_step.successors[0].target, p1);

        let mut hydrated = compact_prepared.clone();
        hydrated.materialize_fallthroughs();
        assert!(!hydrated.has_fallthroughs());
        assert_eq!(hydrated.get(&p0).unwrap().successors.len(), 1);
        assert_eq!(hydrated.get(&p0).unwrap().successors[0].target, p1);
        assert_eq!(hydrated.get(&p1).unwrap().successors.len(), 2);

        let compact_preds = FlowPredecessors::new(&compact_prepared);
        let hydrated_preds = FlowPredecessors::new(&hydrated);
        assert_eq!(compact_preds.positions(), hydrated_preds.positions());
        for position in [p0, p1, p2] {
            let compact_idx = compact_preds.position_index(position).unwrap() as usize;
            let hydrated_idx = hydrated_preds.position_index(position).unwrap() as usize;
            assert_eq!(compact_idx, hydrated_idx);
            let compact_sources: Vec<u32> = compact_preds
                .pred_edges_for(compact_idx)
                .iter()
                .map(|(src, _)| *src)
                .collect();
            let hydrated_sources: Vec<u32> = hydrated_preds
                .pred_edges_for(hydrated_idx)
                .iter()
                .map(|(src, _)| *src)
                .collect();
            assert_eq!(compact_sources, hydrated_sources);
        }
    }
}
