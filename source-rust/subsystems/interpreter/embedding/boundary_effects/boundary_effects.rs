// External boundary effects, effect-handler dispatch, runtime supply binding,
// and host-supplied hardware-state environments for Terminal Psi execution.
//
// When a guest invokes an external boundary, we stage any mutable byte-buffer,
// scalar, or structural loans (via `byte_buffers`, `scalar_loans`, and
// `storage_inputs`), validate `scalar_requires` (via `boundary_predicates`),
// and dispatch a `TerminalEffect` to the host's `TerminalEffectHandler`. The
// handler receives either staged byte and storage loans or a guest memory view.
// Each invocation produces one explicit result or rejection.
//
// On return, we check normal responses against `scalar_ensures` and
// `normal_qualifications`, validate crash causes against `crash_outcome`, and
// commit writebacks and returned values (via `results`) only after every check
// passes.
//
// `TerminalRuntimeSupplies` binds the admitted providers, component providers,
// host imports, external completions, target layouts, and optional hardware
// models (`TerminalX86FlagsEnvironment`, `TerminalProcessorStateEnvironment`)
// that an instance may draw on.

// Scope boundary: this module owns effect dispatch contracts, runtime supply
// tables, and processor-state models. Concrete entry-input binding lives in
// `boundary_inputs`, and structural/original-residence loan staging lives in
// `boundary_storage_inputs`.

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
#[cfg(test)]
use language_core::cpu_features::TargetCpuFeaturePolicies;
use language_core::cpu_features::{CpuFeature, CpuFeatureArchitecture, CpuFeatureSet};
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, ServiceId};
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

/// Status of a provider operation after its guest instance was discarded.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalAbandonedEffect {
    /// Operation completed or was confirmed canceled; the provider holds nothing.
    Settled,
    /// Provider still holds the operation. `retained_bytes` stays charged until
    /// it finishes.
    Outstanding { retained_bytes: u64 },
}

/// Byte-level view of guest linear addresses assigned to local storage via
/// `address_of` and compiler-managed Wasm backing ranges.
pub trait TerminalGuestMemory {
    fn read_bytes(
        &mut self,
        address: u64,
        length: usize,
    ) -> Result<Option<Vec<u8>>, TerminalEffectRejection>;

    fn write_bytes(&mut self, address: u64, bytes: &[u8]) -> Result<bool, TerminalEffectRejection>;
}

/// Memory made available for the duration of one host effect. A Wasm
/// linear-memory view and staged boundary loans are mutually exclusive.
pub enum TerminalEffectMemory<'a> {
    Buffers {
        bytes: &'a mut [TerminalBoundaryByteBuffer],
        storage: &'a mut [TerminalBoundaryStorageBuffer],
    },
    Wasm(&'a mut dyn TerminalGuestMemory),
}

impl<'a> TerminalEffectMemory<'a> {
    pub fn empty() -> Self {
        Self::Buffers {
            bytes: &mut [],
            storage: &mut [],
        }
    }

    pub fn into_buffers(
        self,
    ) -> Result<
        (
            &'a mut [TerminalBoundaryByteBuffer],
            &'a mut [TerminalBoundaryStorageBuffer],
        ),
        TerminalEffectRejection,
    > {
        match self {
            Self::Buffers { bytes, storage } => Ok((bytes, storage)),
            Self::Wasm(_) => Err(TerminalEffectRejection::new(
                "handler does not accept guest linear memory",
            )),
        }
    }

    pub fn require_empty(self) -> Result<(), TerminalEffectRejection> {
        let (bytes, storage) = self.into_buffers()?;
        if !storage.is_empty() {
            return Err(TerminalEffectRejection::new(
                "handler does not support boundary storage loans",
            ));
        }
        if !bytes.is_empty() {
            return Err(TerminalEffectRejection::new(
                "handler does not support mutable boundary byte buffers",
            ));
        }
        Ok(())
    }
}

pub trait TerminalEffectHandler {
    /// Requests cancellation of an operation whose guest was discarded.
    /// Returns `Settled` only once the provider confirms it can no longer
    /// access guest data. Defaults to checking completion.
    fn request_effect_cancellation(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<TerminalAbandonedEffect, TerminalEffectRejection> {
        self.settle_abandoned_effect(effect)
    }

    /// Drains a late completion for cleanup after its guest was discarded.
    /// Never resumes the guest or handles the effect. Defaults to checking
    /// readiness and completion.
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

    fn admits_runtime_callable(
        &self,
        _contract: semantic_vocabulary::CallableContractId,
        _descriptor: semantic_vocabulary::MachineDescriptorId,
    ) -> bool {
        false
    }

    fn invoke_runtime_callable(
        &mut self,
        _contract: semantic_vocabulary::CallableContractId,
        _descriptor: semantic_vocabulary::MachineDescriptorId,
        _arguments: &[TerminalScalarValue],
        _byte_slices: &mut [crate::RuntimeCallableByteSliceArgument],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        Err(TerminalEffectRejection::new(
            "no runtime provider callable dispatcher is bound",
        ))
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

    /// Returns `true` when this boundary expects linear-memory reads/writes over
    /// guest storage exposed via `address_of` (e.g. WebAssembly WASI imports).
    fn uses_wasm_guest_memory(&self, _boundary: BoundaryMachineId) -> bool {
        false
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection>;
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalEffectRejection {
    pub reason: std::sync::Arc<str>,
    sponsor_exhausted: bool, // True when rejection stems from host resource/sponsor exhaustion rather than contract failure.
}

pub use psi_provider_selections::ProviderInstallationSelection;
pub use psi_target_layouts::{
    AdmittedTargetLayouts, TerminalTargetContext, admit_target_layouts, terminal_target_context,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalRuntimeSupplies {
    pub(crate) require_all_exit_sites: bool, // Forces checking dormant exit sites too; does not grant exit permission.
    pub(crate) native_code_layouts:
        Option<std::sync::Arc<crate::TerminalNativeCodeLayoutEnvironment>>,
    pub(crate) provider_selections: Option<psi_provider_selections::AdmittedProviderSelections>,
    pub(crate) x86_flags: Option<TerminalX86FlagsEnvironment>,
    pub(crate) memory_ordering: Option<crate::TerminalMemoryOrderingEnvironment>,
    pub(crate) processor_state: Option<TerminalProcessorStateEnvironment>,
    pub(crate) entry: Option<terminal_psi::TargetMachineCallable>,
    pub(crate) code_identity: terminal_codec::TerminalExecutionIdentity, // Custody identity the supplies were admitted for; mismatches reject.
    pub(crate) supplies: crate::SortedIdMap<BoundaryMachineId, AdmittedBoundarySupply>,
    pub(crate) folded_constant_target: Option<std::sync::Arc<str>>,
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
    /// Selected external leaves; the instance still needs process-domain permission.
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
            require_all_exit_sites: false,
            code_identity: selected.execution_identity().clone(),
            entry: None,
            supplies: crate::SortedIdMap::from_sorted_unique(
                selected
                    .providers()
                    .map(|(boundary, machine)| {
                        (boundary, AdmittedBoundarySupply::CheckedProvider(machine))
                    })
                    .collect(),
            ),
            folded_constant_target: selected.folded_constant_target().map(std::sync::Arc::from),
            target_machines: None,
            target_layouts: None,
            native_code_layouts: None,
        }
    }
}

impl TerminalRuntimeSupplies {
    /// Request the external exit requirements of the entire installed module,
    /// including dormant sites. This supplies no permission to exit. Each
    /// instance still needs its own delegation for each public requirement.
    pub fn require_all_exit_sites(&mut self) {
        self.require_all_exit_sites = true;
    }

    pub fn native_code_layouts(&self) -> Option<&crate::TerminalNativeCodeLayoutEnvironment> {
        self.native_code_layouts.as_deref()
    }

    /// Verifies that compile-time evaluation uses the exact provider set and
    /// target admitted by source consent, preventing supply substitution.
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
        if self.require_all_exit_sites
            || self.code_identity != code.custody_identity()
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

    pub fn terminal_psi(&self) -> terminal_psi::TerminalPsiIdentity {
        self.code_identity.semantic()
    }

    /// Attaches a host-supplied processor-state model for system/control
    /// registers, descriptor tables, MSRs, interrupt control, and port reads.
    pub fn with_processor_state(
        mut self,
        state: TerminalProcessorStateEnvironment,
    ) -> Result<Self, TerminalInterpretError> {
        if !self
            .target_machines
            .as_ref()
            .is_some_and(|selected| state.accepts_target(selected.target()))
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
    pub fn new(reason: impl Into<std::sync::Arc<str>>) -> Self {
        Self {
            reason: reason.into(),
            sponsor_exhausted: false,
        }
    }

    /// Rejects an effect because the host could not supply required resources.
    pub fn sponsor_exhausted(reason: impl Into<std::sync::Arc<str>>) -> Self {
        Self {
            reason: reason.into(),
            sponsor_exhausted: true,
        }
    }

    pub fn exhaustion_reason(&self) -> Option<&str> {
        self.sponsor_exhausted.then_some(self.reason.as_ref())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalX86FlagsEnvironment {
    rflags: u64, // Bit 1 is always set; all reserved bits outside 0x3f7fd7 are guaranteed 0.
}
impl TerminalX86FlagsEnvironment {
    pub fn new(rflags: u64) -> Result<Self, TerminalInterpretError> {
        // Architectural x86 RFLAGS requires bit 1 set and every bit outside
        // 0x3f7fd7 (defined status/control/system flags) cleared.
        if rflags & 2 == 0 || rflags & !0x3f7fd7 != 0 {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "invalid x86 flags environment: reserved RFLAGS bits",
            ));
        }
        Ok(Self { rflags })
    }
    pub fn snapshot(self) -> u64 {
        // PUSHF clears RF (bit 16) and VM (bit 17) in the pushed image.
        self.rflags & !((1 << 16) | (1 << 17))
    }

    pub(crate) fn restore_arithmetic_bits(&mut self, image: u64) {
        // CF (0), PF (2), AF (4), ZF (6), SF (7), and OF (11).
        const ARITHMETIC: u64 = 0x8d5;
        self.rflags = (self.rflags & !ARITHMETIC) | (image & ARITHMETIC);
    }

    pub(crate) fn interrupts_enabled(self) -> bool {
        // IF (bit 9).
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

/// Modeled x86-64 descriptor-table and segment-selector state for Psi
/// assembly regions using GDTR, TR, or segment-selector ops.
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

// Check endpoints before binary-searching the interior so small sorted tables
// (common for seeded registers/MSRs/ports) hit in O(1) without extra branches.
fn sorted_position<K: Ord, V>(rows: &[(K, V)], key: &K) -> Option<usize> {
    let first = rows.first()?;
    match key.cmp(&first.0) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => {}
    }
    let last_index = rows.len() - 1;
    if last_index == 0 {
        return None;
    }
    match key.cmp(&rows[last_index].0) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return None;
    }
    rows[1..last_index]
        .binary_search_by(|(existing, _)| existing.cmp(key))
        .ok()
        .map(|offset| offset + 1)
}

fn sorted_get<K: Ord, V: Copy>(rows: &[(K, V)], key: &K) -> Option<V> {
    sorted_position(rows, key).map(|index| rows[index].1)
}

fn sorted_get_mut<'a, K: Ord, V>(rows: &'a mut [(K, V)], key: &K) -> Option<&'a mut V> {
    let index = sorted_position(rows, key)?;
    Some(&mut rows[index].1)
}

fn sorted_insert<K: Ord, V>(rows: &mut Vec<(K, V)>, key: K, value: V) {
    if let Some((last_key, last_value)) = rows.last_mut() {
        match key.cmp(last_key) {
            std::cmp::Ordering::Greater => {
                rows.push((key, value));
                return;
            }
            std::cmp::Ordering::Equal => {
                *last_value = value;
                return;
            }
            std::cmp::Ordering::Less => {}
        }
    } else {
        rows.push((key, value));
        return;
    }
    let last_index = rows.len() - 1;
    if last_index == 0 {
        rows.push((key, value));
        rows.rotate_right(1);
        return;
    }
    match rows[0].0.cmp(&key) {
        std::cmp::Ordering::Equal => {
            rows[0].1 = value;
            return;
        }
        std::cmp::Ordering::Greater => {
            rows.push((key, value));
            rows.rotate_right(1);
            return;
        }
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        rows.push((key, value));
        rows[1..].rotate_right(1);
        return;
    }
    match rows[1..last_index].binary_search_by(|(existing, _)| existing.cmp(&key)) {
        Ok(offset) => rows[offset + 1].1 = value,
        Err(offset) => {
            let insert_at = offset + 1;
            rows.push((key, value));
            rows[insert_at..].rotate_right(1);
        }
    }
}

/// Host-supplied target processor-state model for interpreted assembly
/// (system/control registers, descriptor tables, MSRs, interrupts, I/O ports).
/// Only explicitly seeded registers are allowed; unmodeled reads reject.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalProcessorStateEnvironment {
    target: terminal_psi::RegisterTargetApplicability,
    cpu_features: Option<CpuFeatureSet>, // Cleared on CR0/CR4 writes because control-register changes can invalidate observed features.
    system_registers: Vec<(terminal_psi::SystemRegister, u64)>, // Sorted by register; never holds RFLAGS (owned by TerminalX86FlagsEnvironment).
    descriptor_tables: Option<TerminalDescriptorTableState>,    // x86-64 only.
    model_specific_registers: Option<Vec<(u32, u64)>>,          // Sorted by MSR index; x86-64 only.
    port_inputs: Option<Vec<(u16, u8)>>, // Sorted by port number; x86-64 only.
    interrupt_control: bool,             // x86-64 only.
}

impl TerminalProcessorStateEnvironment {
    pub fn x86_64() -> Self {
        Self {
            target: terminal_psi::RegisterTargetApplicability::X86_64,
            cpu_features: None,
            system_registers: Vec::new(),
            descriptor_tables: None,
            model_specific_registers: None,
            port_inputs: None,
            interrupt_control: false,
        }
    }

    pub fn aarch64() -> Self {
        Self {
            target: terminal_psi::RegisterTargetApplicability::Aarch64,
            cpu_features: None,
            system_registers: Vec::new(),
            descriptor_tables: None,
            model_specific_registers: None,
            port_inputs: None,
            interrupt_control: false,
        }
    }

    /// Supply the feature observations for this explicitly selected Psi target.
    pub fn with_cpu_features(
        mut self,
        features: CpuFeatureSet,
    ) -> Result<Self, TerminalInterpretError> {
        if !self.accepts_cpu_architecture(features.architecture()) {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "CPU feature set does not belong to this processor-state target",
            ));
        }
        self.cpu_features = Some(features);
        Ok(self)
    }

    pub(crate) fn runtime_cpu_supports(&self, feature: CpuFeature) -> Option<bool> {
        if !self.accepts_cpu_architecture(feature.architecture()) {
            return Some(false);
        }
        self.cpu_features?.supports(feature)
    }

    #[cfg(test)]
    pub fn cpu_supports(
        &self,
        policies: TargetCpuFeaturePolicies,
        feature: CpuFeature,
    ) -> Option<bool> {
        if !self.accepts_cpu_architecture(feature.architecture()) {
            return None;
        }
        policies.supports(feature, self.cpu_features)
    }

    fn accepts_cpu_architecture(&self, architecture: CpuFeatureArchitecture) -> bool {
        self.target
            == match architecture {
                CpuFeatureArchitecture::X86_64 => terminal_psi::RegisterTargetApplicability::X86_64,
                CpuFeatureArchitecture::Aarch64 => {
                    terminal_psi::RegisterTargetApplicability::Aarch64
                }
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
        sorted_insert(&mut self.system_registers, register, value);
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
        sorted_insert(
            self.model_specific_registers.get_or_insert_with(Vec::new),
            index,
            value,
        );
        Ok(self)
    }

    pub fn with_port_input(mut self, port: u16, value: u8) -> Result<Self, TerminalInterpretError> {
        if self.target != terminal_psi::RegisterTargetApplicability::X86_64 {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "port I/O inputs require an x86-64 processor-state environment",
            ));
        }
        sorted_insert(self.port_inputs.get_or_insert_with(Vec::new), port, value);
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
        sorted_get(&self.system_registers, &register)
    }

    pub fn descriptor_tables(&self) -> Option<TerminalDescriptorTableState> {
        self.descriptor_tables
    }

    pub fn model_specific_register(&self, index: u32) -> Option<u64> {
        self.model_specific_registers
            .as_deref()
            .and_then(|msrs| sorted_get(msrs, &index))
    }

    pub(crate) fn accepts_target(&self, target: &str) -> bool {
        self.target.accepts_target_name(target)
    }

    pub(crate) fn supports_system_read(&self, register: terminal_psi::SystemRegister) -> bool {
        sorted_get(&self.system_registers, &register).is_some()
    }

    pub(crate) fn supports_system_write(&self, register: terminal_psi::SystemRegister) -> bool {
        register.write_intrinsic_name().is_some()
            && sorted_get(&self.system_registers, &register).is_some()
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
        let Some(slot) = sorted_get_mut(&mut self.system_registers, &register) else {
            return false;
        };
        *slot = value;
        // Modifying CR0 or CR4 can toggle SIMD/ISA enablement (e.g. OSXSAVE),
        // so any previously seeded CPU feature observation is no longer valid.
        if matches!(
            register,
            terminal_psi::SystemRegister::Control(
                language_core::inline_assembly::AsmControlRegister::Cr0
                    | language_core::inline_assembly::AsmControlRegister::Cr4
            )
        ) {
            self.cpu_features = None;
        }
        true
    }

    pub(crate) fn descriptor_tables_mut(&mut self) -> Option<&mut TerminalDescriptorTableState> {
        self.descriptor_tables.as_mut()
    }

    pub(crate) fn write_model_specific_register(&mut self, index: u32, value: u64) -> bool {
        let Some(msrs) = self.model_specific_registers.as_deref_mut() else {
            return false;
        };
        let Some(slot) = sorted_get_mut(msrs, &index) else {
            return false;
        };
        *slot = value;
        true
    }

    pub(crate) fn read_port_input(&self, port: u16) -> Option<u8> {
        self.port_inputs
            .as_deref()
            .and_then(|ports| sorted_get(ports, &port))
    }
}

#[cfg(test)]
mod processor_state_tests {
    use super::*;

    #[test]
    fn x86_flags_and_descriptor_tables_enforce_reserved_bits_and_gdtr_encoding() {
        assert!(TerminalX86FlagsEnvironment::new(0).is_err());
        assert!(TerminalX86FlagsEnvironment::new(2 | (1 << 32)).is_err());
        let mut flags = TerminalX86FlagsEnvironment::new(2 | (1 << 16) | (1 << 17) | 0x200)
            .expect("valid RFLAGS");
        assert_eq!(flags.snapshot(), 2 | 0x200);
        assert!(flags.interrupts_enabled());
        flags.set_interrupt_flag(false);
        assert!(!flags.interrupts_enabled());
        flags.restore_arithmetic_bits(0xfff);
        assert_eq!(flags.snapshot(), 2 | 0x8d5);

        let mut table = TerminalDescriptorTableState {
            gdtr_limit: 0x1ff,
            gdtr_base: 0x0010_0000,
            code_segment: 0x08,
            ..Default::default()
        };
        let wire = table.gdtr_bytes();
        table.gdtr_limit = 0;
        table.gdtr_base = 0;
        table.load_gdtr_bytes(wire);
        assert_eq!(table.gdtr_limit, 0x1ff);
        assert_eq!(table.gdtr_base, 0x0010_0000);
        assert_eq!(
            table.segment_selector(terminal_psi::SegmentRegister::Code),
            0x08
        );
    }

    #[test]
    fn processor_state_resolves_runtime_cpu_features_from_its_supplied_set() {
        use language_core::cpu_features::{X86FeatureSet, X86TargetFeature};

        let requirements = TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::BASELINE_X86_64,
            disabled: X86FeatureSet::from_feature(X86TargetFeature::Avx512f),
        };
        let observed = CpuFeatureSet::X86_64(X86FeatureSet::from_feature(X86TargetFeature::Avx2));
        let unseeded = TerminalProcessorStateEnvironment::x86_64();
        let avx = CpuFeature::X86_64(X86TargetFeature::Avx);
        assert_eq!(unseeded.cpu_supports(requirements, avx), None);
        let control = terminal_psi::SystemRegister::Control(
            language_core::inline_assembly::AsmControlRegister::Cr4,
        );
        let mut state = unseeded
            .with_cpu_features(observed)
            .unwrap()
            .with_system_register(control, 0)
            .unwrap();
        assert_eq!(state.cpu_supports(requirements, avx), Some(true));
        assert_eq!(
            state.cpu_supports(requirements, CpuFeature::X86_64(X86TargetFeature::Avx512bw)),
            Some(false),
        );
        assert!(state.write_system_register(control, 1));
        assert_eq!(state.cpu_supports(requirements, avx), None);
        assert!(
            TerminalProcessorStateEnvironment::aarch64()
                .with_cpu_features(observed)
                .is_err()
        );
    }

    #[test]
    fn processor_state_maintains_sorted_msrs_and_ports() {
        let mut state = TerminalProcessorStateEnvironment::x86_64()
            .with_model_specific_register(0xC000_0080, 0x1)
            .unwrap()
            .with_model_specific_register(0x1B, 0x2)
            .unwrap()
            .with_port_input(0x3F8, 0x41)
            .unwrap();
        assert_eq!(state.model_specific_register(0x1B), Some(0x2));
        assert_eq!(state.model_specific_register(0xC000_0080), Some(0x1));
        assert!(state.write_model_specific_register(0x1B, 0x99));
        assert_eq!(state.model_specific_register(0x1B), Some(0x99));
        assert_eq!(state.read_port_input(0x3F8), Some(0x41));
        assert!(
            TerminalProcessorStateEnvironment::aarch64()
                .with_port_input(0x3F8, 0)
                .is_err()
        );
    }
}
