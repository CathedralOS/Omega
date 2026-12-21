// Physical function frame recipes, target prologue/epilogue plans, and pre-encoding body carriers.
use frame_admission::frame_layout::ValidatedTargetFrameLayout;
use machine_code::{TargetFrameLayoutPlan, TargetFrameProtocolEncodingPolicy};
use post_allocation_machine::PostAllocationMachineProgram;
use std::sync::Arc;
use target::NativeTarget;
pub type PlannedTargetFrameProtocols<Origin> =
    crate::PhysicalRecipe<Origin, FrameProtocolInstructions>;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrameProtocolInstructions {
    pub frame_layout: Arc<TargetFrameLayoutPlan>,
    pub register_environment: register_model::TargetRegisterEnvironmentIdentity,
    pub physical_register_model: register_model::PhysicalRegisterModelIdentity,
    pub target: NativeTarget,
    pub policy: TargetFrameProtocolEncodingPolicy,
    pub functions: Vec<PlannedFrameFunction>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlannedFrameFunction {
    pub machine: semantic_vocabulary::MachineId,
    pub effects: calling_conventions::StateEffectsEvidence,
    pub recipe: FrameRecipe,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrameRecipe {
    X86(target_x86_64::X86_64FrameProtocolPlan),
    Aarch64(target_aarch64::Aarch64FrameProtocolPlan),
}

impl<Origin> PlannedTargetFrameProtocols<Origin> {
    // Fast-paths dense 1-based `MachineId` indexing (`id - 1`), falls back to binary search
    // on sorted slices longer than 4, and linearly scans small or unsorted function lists.
    pub fn function_effects(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<&calling_conventions::StateEffectsEvidence> {
        let functions = &self.instructions.functions;
        let probe = machine.get().saturating_sub(1) as usize;
        if let Some(function) = functions.get(probe)
            && function.machine == machine
        {
            return Some(&function.effects);
        }
        if functions.len() > 4 && functions.is_sorted_by_key(|function| function.machine) {
            return functions
                .binary_search_by_key(&machine, |function| function.machine)
                .ok()
                .map(|pos| &functions[pos].effects);
        }
        functions
            .iter()
            .find(|function| function.machine == machine)
            .map(|function| &function.effects)
    }
}

impl<Origin> PlannedTargetFrameProtocols<Origin> {
    pub fn frame_layout(&self) -> Arc<TargetFrameLayoutPlan> {
        Arc::clone(&self.instructions.frame_layout)
    }
    pub fn register_environment(&self) -> register_model::TargetRegisterEnvironmentIdentity {
        self.instructions.register_environment
    }
    pub fn physical_register_model(&self) -> register_model::PhysicalRegisterModelIdentity {
        self.instructions.physical_register_model
    }
    pub fn target(&self) -> NativeTarget {
        self.instructions.target
    }
    pub fn policy(&self) -> TargetFrameProtocolEncodingPolicy {
        self.instructions.policy
    }
    pub fn functions(&self) -> &[PlannedFrameFunction] {
        &self.instructions.functions
    }
}
impl PlannedFrameFunction {
    pub fn machine(&self) -> semantic_vocabulary::MachineId {
        self.machine
    }
    pub fn recipe(&self) -> &FrameRecipe {
        &self.recipe
    }
}
/// Complete physical instructions and stack geometry before any frame bytes
/// are encoded. Resource binding can inspect this form without emitting code.
#[derive(Debug)]
pub struct PhysicalFrameProgram<Origin> {
    pub instructions: PostAllocationMachineProgram,
    pub entry_cpu: std::sync::Arc<installation_admission::cpu::EntryCpu>,
    pub storage: Arc<machine_code::NonAuthoritativeCalleeSaveStoragePlan>,
    pub frame: ValidatedTargetFrameLayout,
    pub protocols: PlannedTargetFrameProtocols<Origin>,
}

/// All executable references and helper recipes selected for the framed body.
#[derive(Debug)]
pub struct PlannedFunctionBody<FrameOrigin, ImportOrigin> {
    pub frame: PhysicalFrameProgram<FrameOrigin>,
    pub private_references: Vec<function_identity::MachineFunctionIdentity>,
    pub imports: crate::imports::PhysicalImportProgram<ImportOrigin>,
    pub windows_internet: Option<crate::windows_internet::WindowsInternetProgram<ImportOrigin>>,
}
