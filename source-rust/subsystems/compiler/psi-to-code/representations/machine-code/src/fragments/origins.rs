// Pre-placement attribution and relocation obligations carried from selection into fragment emission.

use crate::FunctionFragmentControlProvenance;
use selected_instructions::{
    SelectedBlockId, SelectedImageAddressReference, SelectedInstructionId,
    SelectedInstructionProvenance,
};
use semantic_vocabulary::{BoundaryMachineId, MachineId, StructuralTypeId, WorkScheduleIdentity};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedFragmentEmissionError {
    MissingFunction(MachineId),
    MissingBlock(selected_instructions::SelectedBlockId),
    MissingInstruction(selected_instructions::SelectedInstructionId),
    OffsetOverflow,
    RootMismatch,
    ArtifactMismatch,
}

impl std::fmt::Display for ResolvedFragmentEmissionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "resolved fragment projection failed: {self:?}")
    }
}

impl std::error::Error for ResolvedFragmentEmissionError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FragmentOrigins {
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub selected: selected_instructions::SelectedInstructionPlanHandle,
    pub target: target::NativeTarget,
    pub entry: MachineId,
    pub functions: Vec<FragmentFunctionOrigin>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FragmentFunctionOrigin {
    pub entry_block: SelectedBlockId,
    pub machine: MachineId,
    pub attachment: Option<StructuralTypeId>,
    pub provenance: target_vocabulary::TerminalPsiProvenance,
    pub blocks: Vec<FragmentBlockOrigin>,
}
impl FragmentFunctionOrigin {
    pub fn block(&self, id: SelectedBlockId) -> Option<&FragmentBlockOrigin> {
        if let Some(block) = self.blocks.get(id.0 as usize)
            && block.id == id
        {
            return Some(block);
        }
        self.blocks.iter().find(|block| block.id == id)
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FragmentBlockOrigin {
    pub id: SelectedBlockId,
    pub instructions: Vec<FragmentInstructionOrigin>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FragmentInstructionMetadata {
    pub control: Result<FunctionFragmentControlProvenance, ResolvedFragmentEmissionError>,
    pub callee: Option<MachineId>,
    pub foreign: Option<(BoundaryMachineId, u32)>,
    pub image_reference: Option<SelectedImageAddressReference>,
    pub import_free: Result<bool, ResolvedFragmentEmissionError>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FragmentInstructionOrigin {
    pub id: SelectedInstructionId,
    pub provenance: Option<std::sync::Arc<SelectedInstructionProvenance>>, // `None` means empty provenance; avoids heap allocation for ordinary instructions.
    pub metadata: Option<std::sync::Arc<FragmentInstructionMetadata>>, // `None` means `control = None`, no call/image fixup, and `import_free = false`.
}

const DEFAULT_CONTROL: FunctionFragmentControlProvenance = FunctionFragmentControlProvenance::None;

impl FragmentInstructionOrigin {
    pub fn from_parts(
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
        control: Result<FunctionFragmentControlProvenance, ResolvedFragmentEmissionError>,
        callee: Option<MachineId>,
        foreign: Option<(BoundaryMachineId, u32)>,
        image_reference: Option<SelectedImageAddressReference>,
        import_free: Result<bool, ResolvedFragmentEmissionError>,
    ) -> Self {
        let provenance = (!provenance.is_empty()).then(|| std::sync::Arc::new(provenance));
        let metadata = (control != Ok(FunctionFragmentControlProvenance::None)
            || callee.is_some()
            || foreign.is_some()
            || image_reference.is_some()
            || import_free != Ok(false))
        .then(|| {
            std::sync::Arc::new(FragmentInstructionMetadata {
                control,
                callee,
                foreign,
                image_reference,
                import_free,
            })
        });
        Self {
            id,
            provenance,
            metadata,
        }
    }

    pub fn control(
        &self,
    ) -> Result<&FunctionFragmentControlProvenance, ResolvedFragmentEmissionError> {
        let Some(meta) = self.metadata.as_deref() else {
            return Ok(&DEFAULT_CONTROL);
        };
        meta.control.as_ref().map_err(Clone::clone)
    }

    pub fn callee(&self) -> Option<MachineId> {
        self.metadata.as_deref().and_then(|meta| meta.callee)
    }

    pub fn foreign(&self) -> Option<(BoundaryMachineId, u32)> {
        self.metadata.as_deref().and_then(|meta| meta.foreign)
    }

    pub fn image_reference(&self) -> Option<SelectedImageAddressReference> {
        self.metadata
            .as_deref()
            .and_then(|meta| meta.image_reference)
    }

    pub fn import_free(&self) -> Result<bool, ResolvedFragmentEmissionError> {
        let Some(meta) = self.metadata.as_deref() else {
            return Ok(false);
        };
        meta.import_free.clone()
    }

    pub fn provenance_clone(&self) -> SelectedInstructionProvenance {
        self.provenance.as_deref().cloned().unwrap_or_default()
    }

    pub fn provenance_matches(&self, other: &SelectedInstructionProvenance) -> bool {
        match self.provenance.as_deref() {
            Some(provenance) => provenance == other,
            None => other.is_empty(),
        }
    }
}
