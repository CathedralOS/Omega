/*
    External boundary effects, effect handler traits, boundary predicates,
    byte-buffer and scalar loans, crash outcomes, and host result binding.

    We stage pre-call byte and scalar buffers, validate normal and crashing
    host responses against declared boundary contracts, and commit authorized
    qualifications and buffer writebacks on completion.
*/

pub(crate) mod boundary_predicates;
#[path = "byte_buffers/byte_buffers.rs"]
pub(crate) mod byte_buffers;
pub(crate) mod crash_outcome;
pub(crate) mod normal_qualifications;
pub(crate) mod original_storage;
pub(crate) mod results;
pub(crate) mod scalar_loans;

pub(crate) use super::boundary_storage_inputs as storage_inputs;

use crate::boundary::effects::byte_buffers::TerminalBoundaryByteBuffer;
use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::effects::storage_inputs::TerminalBoundaryStorageBuffer;
use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, ServiceId};
use std::collections::BTreeMap;
use terminal_psi::{BoundaryMachineResult, CompletionReceipt};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalEffect {
    MemoryFence {
        operation: OperationId,
        kind: terminal_psi::MemoryFenceKind,
    },
    BoundaryCall {
        float_evaluation: crate::float_result_policy::FloatEvaluation,
        site: crate::TerminalEffectWait,
        arguments: Vec<TerminalScalarValue>,
        structural_arguments: Vec<TerminalStructuralValue>,
        byte_sequence_arguments: Vec<Option<Vec<u8>>>,
        completion_receipts: Vec<CompletionReceipt>,
        result: BoundaryMachineResult,
    },
    ComponentCall {
        site: crate::TerminalEffectWait,
        provider: terminal_psi::TerminalPsiIdentity,
        candidate: MachineId,
        instance_namespace: u64,
        effects: Vec<TerminalEffect>,
    },
    PortWrite {
        operation: OperationId,
        service: ServiceId,
        port: u16,
        value: u8,
    },
}

#[derive(Debug, Clone, Copy, Default)]
pub struct TerminalCallStorageRequirements<'handler> {
    pub arguments: &'handler [usize],
    pub original: bool,
}

/// Where a provider operation stands after its guest was discarded.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalAbandonedEffect {
    /// The operation completed or its cancellation was confirmed. The provider
    /// holds nothing more for it.
    Settled,
    /// The provider still holds the operation. `retained_bytes` is the storage
    /// it keeps pinned for it, which stays charged until it settles.
    Outstanding { retained_bytes: u64 },
}

pub trait TerminalEffectHandler {
    /// Ask the provider to cancel an operation whose guest was discarded.
    /// A request releases nothing by itself: the answer is `Settled` only when
    /// the provider confirms the operation can no longer touch what it was
    /// given. Without a cancellation contract this only checks for settlement.
    fn request_effect_cancellation(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<TerminalAbandonedEffect, TerminalEffectRejection> {
        self.settle_abandoned_effect(effect)
    }

    /// Consume a late completion of an operation whose guest was discarded,
    /// for settlement and cleanup only. The guest is never resumed and the
    /// effect is never handled. Without its own settlement contract a provider
    /// settles when it reports the same readiness and completion that
    /// resumption would have consumed.
    fn settle_abandoned_effect(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<TerminalAbandonedEffect, TerminalEffectRejection> {
        Ok(
            if self.poll_effect_readiness(effect)? && self.poll_host_computation(effect)? {
                TerminalAbandonedEffect::Settled
            } else {
                TerminalAbandonedEffect::Outstanding { retained_bytes: 0 }
            },
        )
    }

    fn resolve_provider_storage(
        &mut self,
        _request: &crate::TerminalProviderStorageRequest,
    ) -> Result<Option<crate::TerminalProviderStorageSupply>, TerminalEffectRejection> {
        Ok(None)
    }
    fn poll_host_computation(
        &mut self,
        _effect: &TerminalEffect,
    ) -> Result<bool, TerminalEffectRejection> {
        Ok(true)
    }

    fn poll_effect_readiness(
        &mut self,
        _effect: &TerminalEffect,
    ) -> Result<bool, TerminalEffectRejection> {
        Ok(true)
    }

    fn accepts_reference_results(&self, _boundary: BoundaryMachineId) -> bool {
        false
    }

    fn storage_requirements(
        &self,
        _boundary: BoundaryMachineId,
        _scalar_arguments: &[TerminalScalarValue],
    ) -> TerminalCallStorageRequirements<'_> {
        TerminalCallStorageRequirements::default()
    }
    fn prepare_original_storage(
        &mut self,
        _boundary: BoundaryMachineId,
        _requests: &[original_storage::TerminalOriginalStorageRequest],
    ) -> Result<original_storage::TerminalOriginalScalarBackings, TerminalEffectRejection> {
        Err(TerminalEffectRejection::new(
            "handler does not supply original storage homes",
        ))
    }

    fn handle_effect(&mut self, effect: &TerminalEffect) -> Result<(), TerminalEffectRejection>;

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if !storage_buffers.is_empty() {
            return Err(TerminalEffectRejection::new(
                "handler does not support boundary storage loans",
            ));
        }
        self.handle_effect_with_byte_buffers(effect, byte_buffers)
    }

    fn handle_effect_with_byte_buffers(
        &mut self,
        effect: &TerminalEffect,
        buffers: &mut [TerminalBoundaryByteBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if !buffers.is_empty() {
            return Err(TerminalEffectRejection::new(
                "handler does not support mutable boundary byte buffers",
            ));
        }
        self.handle_effect_result(effect)
    }

    fn handle_effect_result(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if matches!(
            effect,
            TerminalEffect::BoundaryCall {
                result: BoundaryMachineResult::Structural(_),
                ..
            }
        ) {
            return Err(TerminalEffectRejection::new(
                "handler does not supply structural boundary results",
            ));
        }
        self.handle_effect(effect)?;
        Ok(TerminalEffectResult::Unit)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalEffectRejection {
    pub reason: String,
    sponsor_exhausted: bool,
}

pub use psi_provider_selections::ProviderInstallationSelection;
pub use psi_target_layouts::{
    AdmittedTargetLayouts, TerminalTargetContext, admit_target_layouts, terminal_target_context,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalRuntimeSupplies {
    pub(crate) native_code_layouts:
        Option<std::sync::Arc<crate::TerminalNativeCodeLayoutEnvironment>>,
    pub(crate) provider_selections: Option<psi_provider_selections::AdmittedProviderSelections>,
    pub(crate) x86_flags: Option<TerminalX86FlagsEnvironment>,
    pub(crate) memory_ordering: Option<crate::TerminalMemoryOrderingEnvironment>,
    pub(crate) processor_state: Option<TerminalProcessorStateEnvironment>,
    pub(crate) entry: Option<terminal_psi::TargetMachineCallable>,
    pub(crate) code_identity: terminal_codec::TerminalExecutionIdentity,
    pub(crate) supplies: BTreeMap<BoundaryMachineId, AdmittedBoundarySupply>,
    pub(crate) folded_constant_target: Option<String>,
    pub(crate) target_machines: Option<TerminalTargetContext>,
    pub(crate) target_layouts: Option<std::sync::Arc<AdmittedTargetLayouts>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum AdmittedBoundarySupply {
    CheckedProvider(MachineId),
    ComponentProvider {
        provider: terminal_psi::TerminalPsiIdentity,
        provider_boundary: BoundaryMachineId,
        candidate: MachineId,
    },
    DeferredComponent,
    HostImport,
    ExternalCompletion,
}

#[derive(Debug, Clone, Copy)]
pub struct TerminalRuntimeSupplyRequest<'installation> {
    pub native_code_layouts: Option<&'installation crate::TerminalNativeCodeLayoutEnvironment>,
    pub x86_flags: Option<TerminalX86FlagsEnvironment>,
    pub memory_ordering: Option<crate::TerminalMemoryOrderingEnvironment>,
    pub entry: Option<terminal_psi::TargetMachineCallable>,
    pub installation: Option<&'installation psi_provider_selections::AdmittedProviderSelections>,
    pub host_imports: &'installation [BoundaryMachineId],
    /// Selected external leaves. The instance must still obtain authority for its process domain.
    pub external_completions: &'installation [BoundaryMachineId],
    pub target_machines: Option<&'installation TerminalTargetContext>,
    pub target_layouts: Option<&'installation AdmittedTargetLayouts>,
}

impl From<&psi_provider_selections::AdmittedProviderSelections> for TerminalRuntimeSupplies {
    fn from(selected: &psi_provider_selections::AdmittedProviderSelections) -> Self {
        Self {
            provider_selections: Some(selected.clone()),
            x86_flags: None,
            memory_ordering: None,
            processor_state: None,
            code_identity: selected.execution_identity().clone(),
            entry: None,
            supplies: selected
                .providers()
                .map(|(boundary, machine)| {
                    (boundary, AdmittedBoundarySupply::CheckedProvider(machine))
                })
                .collect(),
            folded_constant_target: selected.folded_constant_target().map(str::to_owned),
            target_machines: None,
            target_layouts: None,
            native_code_layouts: None,
        }
    }
}

impl TerminalRuntimeSupplies {
    pub fn native_code_layouts(&self) -> Option<&crate::TerminalNativeCodeLayoutEnvironment> {
        self.native_code_layouts.as_deref()
    }

    /// Bind compiler evaluation to the same provider installation and target
    /// that source consent admitted. Ordinary instantiation checks code custody;
    /// this join additionally prevents swapping another accepted supply set.
    pub fn require_compiler_evaluation(
        &self,
        code: terminal_codec::TerminalExecutionView<'_>,
        admission: &build_model::admission::AdmittedCompilerEvaluation,
        scalars: Option<&psi_scalar_applications::AdmittedScalarApplications>,
    ) -> Result<terminal_psi::TargetMachineCallable, String> {
        let entry = self
            .entry
            .or(code.module().entry)
            .ok_or("compiler evaluation has no selected callable")?;
        admission.require_invocation(code, admission.target(), entry)?;
        if self.code_identity != code.custody_identity()
            || self.provider_selections.as_ref() != Some(admission.providers())
            || self.target_machines.as_ref().is_some_and(|targets| {
                targets.terminal_psi() != code.identity()
                    || Some(targets.target()) != admission.target()
            })
            || self.target_layouts.as_ref().is_some_and(|layouts| {
                layouts.terminal_psi() != code.identity()
                    || Some(layouts.target()) != admission.target()
            })
            || self
                .supplies
                .values()
                .any(|supply| !matches!(supply, AdmittedBoundarySupply::CheckedProvider(_)))
            || self.native_code_layouts.is_some()
            || self.x86_flags.is_some()
            || self.memory_ordering.is_some()
            || self.processor_state.is_some()
        {
            return Err(
                "compile-time evaluation inputs do not match the expected invocation".into(),
            );
        }
        if let Some(scalars) = scalars {
            let primary = scalars.primary();
            if scalars.execution_identity() != &code.custody_identity()
                || primary.providers() != admission.providers()
                || primary.targets() != self.target_machines.as_ref()
                || primary.layouts() != self.target_layouts.as_deref()
            {
                return Err(
                    "compile-time evaluation scalar values do not match the expected invocation"
                        .into(),
                );
            }
        }
        Ok(entry)
    }

    pub fn with_component_provider(
        mut self,
        selected: &psi_provider_selections::AdmittedComponentProvider,
    ) -> Result<Self, TerminalInterpretError> {
        let boundary = selected.receiving_boundary();
        if selected.receiver() != &self.code_identity || self.supplies.contains_key(&boundary) {
            return Err(TerminalInterpretError::RuntimeSupplySelectionRejected {
                boundary,
                reason: "component selection names another receiver or an already selected slot",
            });
        }
        self.supplies.insert(
            boundary,
            AdmittedBoundarySupply::ComponentProvider {
                provider: selected.provider(),
                provider_boundary: selected.provider_boundary(),
                candidate: selected.candidate(),
            },
        );
        Ok(self)
    }

    pub const fn terminal_psi(&self) -> terminal_psi::TerminalPsiIdentity {
        self.code_identity.semantic()
    }

    /// Attach a host-supplied modeled processor-state environment for system/control
    /// registers, descriptor tables, MSRs, interrupt control, and port reads.
    pub fn with_processor_state(
        mut self,
        state: TerminalProcessorStateEnvironment,
    ) -> Result<Self, TerminalInterpretError> {
        if self
            .target_machines
            .as_ref()
            .is_none_or(|selected| !state.accepts_target(selected.target()))
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "processor-state environment requires its admitted matching target",
            ));
        }
        self.processor_state = Some(state);
        Ok(self)
    }
}

impl TerminalEffectRejection {
    pub fn new(reason: impl Into<String>) -> Self {
        Self {
            reason: reason.into(),
            sponsor_exhausted: false,
        }
    }

    /// The host could not supply the resources for this effect.
    pub fn sponsor_exhausted(reason: impl Into<String>) -> Self {
        Self {
            reason: reason.into(),
            sponsor_exhausted: true,
        }
    }

    pub fn exhaustion_reason(&self) -> Option<&str> {
        self.sponsor_exhausted.then_some(self.reason.as_str())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalX86FlagsEnvironment {
    rflags: u64,
}
impl TerminalX86FlagsEnvironment {
    pub fn new(rflags: u64) -> Result<Self, TerminalInterpretError> {
        if rflags & 2 == 0 || rflags & !0x3f7fd7 != 0 {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "invalid x86 flags environment: reserved RFLAGS bits",
            ));
        }
        Ok(Self { rflags })
    }
    pub fn snapshot(self) -> u64 {
        self.rflags & !((1 << 16) | (1 << 17))
    }

    pub(crate) fn restore_arithmetic_bits(&mut self, image: u64) {
        const ARITHMETIC: u64 = 0x8d5;
        self.rflags = (self.rflags & !ARITHMETIC) | (image & ARITHMETIC);
    }

    pub(crate) fn interrupts_enabled(self) -> bool {
        self.rflags & 0x200 != 0
    }

    pub(crate) fn set_interrupt_flag(&mut self, enabled: bool) {
        if enabled {
            self.rflags |= 0x200;
        } else {
            self.rflags &= !0x200;
        }
    }
}

/// Modeled x86-64 descriptor-table and segment-selector state supplied to Psi
/// execution when an assembly region exercises GDTR, TR, or segment-selector ops.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct TerminalDescriptorTableState {
    pub gdtr_limit: u16,
    pub gdtr_base: u64,
    pub task_register: u16,
    pub code_segment: u16,
    pub data_segment: u16,
    pub extra_segment: u16,
    pub stack_segment: u16,
    pub fs_segment: u16,
    pub gs_segment: u16,
}

impl TerminalDescriptorTableState {
    pub(crate) fn segment_selector(self, register: terminal_psi::SegmentRegister) -> u16 {
        match register {
            terminal_psi::SegmentRegister::Code => self.code_segment,
            terminal_psi::SegmentRegister::Data => self.data_segment,
            terminal_psi::SegmentRegister::Extra => self.extra_segment,
            terminal_psi::SegmentRegister::Stack => self.stack_segment,
            terminal_psi::SegmentRegister::Fs => self.fs_segment,
            terminal_psi::SegmentRegister::Gs => self.gs_segment,
        }
    }

    pub(crate) fn gdtr_bytes(self) -> [u8; 10] {
        let mut bytes = [0u8; 10];
        bytes[0..2].copy_from_slice(&self.gdtr_limit.to_le_bytes());
        bytes[2..10].copy_from_slice(&self.gdtr_base.to_le_bytes());
        bytes
    }

    pub(crate) fn load_gdtr_bytes(&mut self, bytes: [u8; 10]) {
        self.gdtr_limit = u16::from_le_bytes([bytes[0], bytes[1]]);
        self.gdtr_base = u64::from_le_bytes([
            bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], bytes[8], bytes[9],
        ]);
    }
}

/// Explicitly supplied target processor-state model for interpreted assembly
/// operations on system/control registers, descriptor tables, MSRs, interrupts,
/// and I/O ports. Only seeded registers and subsystems are admitted; unmodeled
/// registers reject explicitly instead of fabricating zero.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalProcessorStateEnvironment {
    target: terminal_psi::RegisterTargetApplicability,
    system_registers: BTreeMap<terminal_psi::SystemRegister, u64>,
    descriptor_tables: Option<TerminalDescriptorTableState>,
    model_specific_registers: Option<BTreeMap<u32, u64>>,
    port_inputs: Option<BTreeMap<u16, u8>>,
    interrupt_control: bool,
}

impl TerminalProcessorStateEnvironment {
    pub fn x86_64() -> Self {
        Self {
            target: terminal_psi::RegisterTargetApplicability::X86_64,
            system_registers: BTreeMap::new(),
            descriptor_tables: None,
            model_specific_registers: None,
            port_inputs: None,
            interrupt_control: false,
        }
    }

    pub fn aarch64() -> Self {
        Self {
            target: terminal_psi::RegisterTargetApplicability::Aarch64,
            system_registers: BTreeMap::new(),
            descriptor_tables: None,
            model_specific_registers: None,
            port_inputs: None,
            interrupt_control: false,
        }
    }

    pub fn with_system_register(
        mut self,
        register: terminal_psi::SystemRegister,
        value: u64,
    ) -> Result<Self, TerminalInterpretError> {
        if register == terminal_psi::SystemRegister::Rflags {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "RFLAGS is supplied through TerminalX86FlagsEnvironment",
            ));
        }
        if register.target_applicability() != self.target {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "system register does not belong to this processor-state target",
            ));
        }
        self.system_registers.insert(register, value);
        Ok(self)
    }

    pub fn with_descriptor_tables(
        mut self,
        state: TerminalDescriptorTableState,
    ) -> Result<Self, TerminalInterpretError> {
        if self.target != terminal_psi::RegisterTargetApplicability::X86_64 {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "descriptor tables require an x86-64 processor-state environment",
            ));
        }
        self.descriptor_tables = Some(state);
        Ok(self)
    }

    pub fn with_model_specific_register(
        mut self,
        index: u32,
        value: u64,
    ) -> Result<Self, TerminalInterpretError> {
        if self.target != terminal_psi::RegisterTargetApplicability::X86_64 {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "model-specific registers require an x86-64 processor-state environment",
            ));
        }
        self.model_specific_registers
            .get_or_insert_with(BTreeMap::new)
            .insert(index, value);
        Ok(self)
    }

    pub fn with_port_input(mut self, port: u16, value: u8) -> Result<Self, TerminalInterpretError> {
        if self.target != terminal_psi::RegisterTargetApplicability::X86_64 {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "port I/O inputs require an x86-64 processor-state environment",
            ));
        }
        self.port_inputs
            .get_or_insert_with(BTreeMap::new)
            .insert(port, value);
        Ok(self)
    }

    pub fn with_interrupt_control(mut self) -> Result<Self, TerminalInterpretError> {
        if self.target != terminal_psi::RegisterTargetApplicability::X86_64 {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "interrupt control requires an x86-64 processor-state environment",
            ));
        }
        self.interrupt_control = true;
        Ok(self)
    }

    pub fn system_register(&self, register: terminal_psi::SystemRegister) -> Option<u64> {
        self.system_registers.get(&register).copied()
    }

    pub fn descriptor_tables(&self) -> Option<TerminalDescriptorTableState> {
        self.descriptor_tables
    }

    pub fn model_specific_register(&self, index: u32) -> Option<u64> {
        self.model_specific_registers
            .as_ref()
            .and_then(|msrs| msrs.get(&index).copied())
    }

    pub(crate) fn accepts_target(&self, target: &str) -> bool {
        self.target.accepts_target_name(target)
    }

    pub(crate) fn supports_system_read(&self, register: terminal_psi::SystemRegister) -> bool {
        self.system_registers.contains_key(&register)
    }

    pub(crate) fn supports_system_write(&self, register: terminal_psi::SystemRegister) -> bool {
        register.write_intrinsic_name().is_some() && self.system_registers.contains_key(&register)
    }

    pub(crate) fn supports_descriptor_tables(&self) -> bool {
        self.descriptor_tables.is_some()
    }

    pub(crate) fn supports_msrs(&self) -> bool {
        self.model_specific_registers.is_some()
    }

    pub(crate) fn supports_port_read(&self) -> bool {
        self.port_inputs.is_some()
    }

    pub(crate) fn supports_interrupt_control(&self) -> bool {
        self.interrupt_control
    }

    pub(crate) fn write_system_register(
        &mut self,
        register: terminal_psi::SystemRegister,
        value: u64,
    ) -> bool {
        if register.write_intrinsic_name().is_none() {
            return false;
        }
        let Some(slot) = self.system_registers.get_mut(&register) else {
            return false;
        };
        *slot = value;
        true
    }

    pub(crate) fn descriptor_tables_mut(&mut self) -> Option<&mut TerminalDescriptorTableState> {
        self.descriptor_tables.as_mut()
    }

    pub(crate) fn write_model_specific_register(&mut self, index: u32, value: u64) -> bool {
        let Some(msrs) = self.model_specific_registers.as_mut() else {
            return false;
        };
        let Some(slot) = msrs.get_mut(&index) else {
            return false;
        };
        *slot = value;
        true
    }

    pub(crate) fn read_port_input(&self, port: u16) -> Option<u8> {
        self.port_inputs
            .as_ref()
            .and_then(|ports| ports.get(&port).copied())
    }
}
