// Framed native body readback exposing per-instruction decoded effects to object and image readers.

use crate::{
    FunctionFragmentFrameApplication, ResolvedMachineLayout, TargetFrameLayoutPlan,
    TargetFrameProtocolEncodingPlan,
};
use register_homes::AllocationPublicationFacts;
use register_model::ValidatedPhysicalRegisterModel;
use std::sync::Arc;

/// A placed body exposes per-instruction effects to object and image readers.
///
/// ```compile_fail,E0609
/// fn original_encoding(body: &machine_code::placed_body::NativeBodyReadback) {
///     let _ = body.encoding.rows();
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeBodyReadback {
    // The target's register environment shares one validated register model
    // behind an `Arc`; every body keeps a handle rather than its own copy.
    pub environment: register_environment::ValidatedTargetRegisterEnvironment,
    pub instruction_effects: PlacedInstructionEffectsTable,
    pub layout: Arc<ResolvedMachineLayout>,
    pub frame: Arc<TargetFrameLayoutPlan>,
    pub protocol: Arc<TargetFrameProtocolEncodingPlan>,
    pub frame_application: Arc<FunctionFragmentFrameApplication>,
    pub allocation: Arc<AllocationPublicationFacts>,
}

impl NativeBodyReadback {
    /// The physical register model the body's bytes were encoded against.
    pub fn physical(&self) -> &ValidatedPhysicalRegisterModel {
        self.environment.physical()
    }
}

/// Compact per-instruction row indexing the shared footprint palette without
/// per-instruction `Arc` reference-count traffic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PlacedInstructionEffectEntry {
    pub machine: semantic_vocabulary::MachineId,
    pub instruction: selected_instructions::SelectedInstructionId,
    pub footprint_handle: crate::SelectedFormDecodedFootprintHandle,
}

#[derive(Debug, Clone, Copy)]
pub struct PlacedInstructionEffectRef<'a> {
    pub machine: semantic_vocabulary::MachineId,
    pub instruction: selected_instructions::SelectedInstructionId,
    footprint: Option<&'a crate::SelectedFormDecodedFootprint>,
}

impl<'a> PlacedInstructionEffectRef<'a> {
    #[inline]
    pub fn footprint(&self) -> Option<&'a crate::SelectedFormDecodedFootprint> {
        self.footprint
    }

    #[inline]
    pub fn effects(&self) -> Option<&'a selected_instructions::MachineEncodedEffects> {
        self.footprint.map(|footprint| &footprint.encoded)
    }
}

#[derive(Debug, Clone)]
pub struct PlacedInstructionEffectsTable {
    footprints: Arc<[Arc<crate::SelectedFormDecodedFootprint>]>,
    entries: Arc<[PlacedInstructionEffectEntry]>,
}

impl PlacedInstructionEffectsTable {
    pub fn from_source(
        encoding: &crate::SelectedFormEncoding,
        functions: &selected_instructions::SelectedFunctions,
    ) -> Self {
        let rows = encoding.rows();
        let decoded = encoding.encoded();
        let footprints = decoded.snapshot_footprints();
        let mut entries = Vec::with_capacity(rows.len());
        let mut cursor = 0usize;
        for function in functions.iter() {
            let count: usize = function
                .blocks
                .iter()
                .map(|block| block.instructions.len() + 1)
                .sum();
            let end = cursor.saturating_add(count).min(rows.len());
            for row in &rows[cursor..end] {
                entries.push(PlacedInstructionEffectEntry {
                    machine: function.machine,
                    instruction: row.instruction,
                    footprint_handle: row.footprint,
                });
            }
            cursor = end;
        }
        Self {
            footprints,
            entries: entries.into(),
        }
    }

    pub fn from_parts(
        footprints: Arc<[Arc<crate::SelectedFormDecodedFootprint>]>,
        entries: Arc<[PlacedInstructionEffectEntry]>,
    ) -> Self {
        Self {
            footprints,
            entries,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<PlacedInstructionEffectRef<'_>> {
        let entry = self.entries.get(index)?;
        Some(self.resolve(*entry))
    }

    #[inline]
    fn resolve(&self, entry: PlacedInstructionEffectEntry) -> PlacedInstructionEffectRef<'_> {
        let footprint = crate::SelectedFormEncodedRowStore::footprint_index(entry.footprint_handle)
            .and_then(|index| self.footprints.get(index))
            .map(Arc::as_ref);
        PlacedInstructionEffectRef {
            machine: entry.machine,
            instruction: entry.instruction,
            footprint,
        }
    }

    #[inline]
    pub fn iter(&self) -> PlacedInstructionEffectsIter<'_> {
        PlacedInstructionEffectsIter {
            table: self,
            index: 0,
        }
    }
}

impl PartialEq for PlacedInstructionEffectsTable {
    fn eq(&self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.entries, &other.entries)
            && Arc::ptr_eq(&self.footprints, &other.footprints)
        {
            return true;
        }
        if self.entries.len() != other.entries.len() {
            return false;
        }
        let same_palette = Arc::ptr_eq(&self.footprints, &other.footprints);
        self.entries.iter().zip(other.entries.iter()).all(|(a, b)| {
            if a.machine != b.machine || a.instruction != b.instruction {
                return false;
            }
            if same_palette && a.footprint_handle == b.footprint_handle {
                return true;
            }
            self.resolve(*a).footprint() == other.resolve(*b).footprint()
        })
    }
}

impl Eq for PlacedInstructionEffectsTable {}

pub struct PlacedInstructionEffectsIter<'a> {
    table: &'a PlacedInstructionEffectsTable,
    index: usize,
}

impl<'a> Iterator for PlacedInstructionEffectsIter<'a> {
    type Item = PlacedInstructionEffectRef<'a>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let row = self.table.get(self.index)?;
        self.index += 1;
        Some(row)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.table.len().saturating_sub(self.index);
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for PlacedInstructionEffectsIter<'_> {}
