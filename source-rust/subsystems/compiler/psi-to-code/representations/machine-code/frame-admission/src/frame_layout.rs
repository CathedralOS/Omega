// We admit and seal non-authoritative callee-save storage plans
// (`ValidatedNonAuthoritativeCalleeSaveStorage`) and target frame layouts
// (`ValidatedTargetFrameLayout`). Callee-save storage is checked by keyed reconstruction
// against the target's `ValidatedPreservationStorageCatalog` and optimization work budget;
// target frame layouts are checked by alignment, overlap, red-zone, stack-probe, and unwind
// equations over `MachineFrameDemands` (including local slot overlays from `local_lifetimes`
// and high-end alignment-gap reuse via `LocalFramePadding`).
//
// Scope boundary: this module checks frame equations and seals validated plans; slot ordering
// and physical frame construction belong to the frame planner. On ordinary builds where the
// planner just derived the plan from the same roots, `seal_admitted_callee_save_storage` and
// `seal_derived_target_frame_layout` seal without re-running the identical derivation; audit
// paths that retain stage inputs call `validate_non_authoritative_callee_save_storage` and
// `validate_target_frame_demands` instead.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod local_lifetimes;
pub use local_lifetimes::{
    LocalOverlayScratch, local_storage_overlays, local_storage_overlays_with_scratch,
};

use std::sync::Arc;

pub use machine_code::{
    CalleeSaveFrameSlot, FrameUnwindPlan, FrameUnwindRestore,
    FunctionNonAuthoritativeCalleeSaveStorage, FunctionTargetFrameLayout,
    NonAuthoritativeCalleeSaveSlot, NonAuthoritativeCalleeSaveSlotId,
    NonAuthoritativeCalleeSaveStoragePlan, NonAuthoritativeCalleeSaveStoragePolicy,
    ReturnAddressFrameCustody, StackProbePlan, TargetFrameLayoutPlan, TargetFrameLayoutPolicy,
};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use post_allocation_machine::PostAllocationMachinePlan;
pub use register_environment::FrameAbiPreservationConvention;
use register_environment::{
    ValidatedTargetRegisterEnvironment, frame_abi_preservation_convention,
    selected_abi_preservation, selected_preservation_storage_catalog,
};
use register_homes::{
    AllocatedCalleeSavedRequirementPlan, AllocatedCalleeSavedRequirements,
    AllocatedCalleeSavedUnitRequirement,
};
use register_model::{RegisterUnitId, ValidatedPreservationStorageCatalog};
use selected_instructions::{FrameStorageSlotId, LocalStorageSlotId, MachineAlternativeFamily};
use target::{Architecture, NativeTarget, ObjectFormat};

pub const MAX_FRAME_BYTES: u64 = i32::MAX as u64; // Largest byte extent addressable by a non-negative signed 32-bit displacement.

/// Local stack slots at least this many bytes wide are placed on an
/// ABI-stack-aligned boundary (`stack_alignment`, 16 bytes on x86-64/AArch64)
/// so wide vector loads/stores into stack buffers avoid 8-byte-misaligned
/// cacheline-split penalties without changing ABI struct/array field layouts.
pub const WIDE_LOCAL_SLOT_ALIGNMENT_THRESHOLD_BYTES: u32 = 16;

/// Effective stack-frame placement alignment for a local storage slot.
///
/// Never exceeds `stack_alignment` (over-aligned slots with `alignment > stack_alignment`
/// still reserve `alignment - stack_alignment` extra bytes and round upward at runtime)
/// and never mutates the slot's recorded ABI `alignment_bytes`.
#[inline]
pub const fn local_slot_placement_alignment(
    byte_size: u32,
    alignment: u16,
    stack_alignment: u16,
) -> u64 {
    if byte_size >= WIDE_LOCAL_SLOT_ALIGNMENT_THRESHOLD_BYTES {
        stack_alignment as u64
    } else if alignment < stack_alignment {
        alignment as u64
    } else {
        stack_alignment as u64
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetFrameLayoutError {
    RootMismatch,
    UnsupportedPolicy,
    UnsupportedTarget,
    FunctionRosterMismatch,
    MissingStackPointerView,
    MissingLinkRegisterView,
    GeometryOverflow,
    NonCanonicalLayout,
    FrameExceedsAddressableExtent {
        machine_id: u64,
        frame_size_bytes: u64,
        outgoing_bytes: u64,
        largest_local: Option<(LocalStorageSlotId, u32)>,
    },
}

impl TargetFrameLayoutError {
    /// Report the responsible Psi machine and storage demand when a frame
    /// cannot be addressed by nonnegative i32 displacements. Only inspect
    /// the local roster on failure. Overlaid slots need no summation.
    pub fn oversized_frame(
        machine_id: u64,
        frame_size_bytes: u64,
        outgoing_bytes: u64,
        locals: &[machine_code::LocalStorageFrameSlot],
    ) -> Self {
        Self::FrameExceedsAddressableExtent {
            machine_id,
            frame_size_bytes,
            outgoing_bytes,
            largest_local: locals
                .iter()
                .max_by_key(|slot| slot.size_bytes)
                .map(|slot| (slot.id, slot.size_bytes)),
        }
    }
}

diagnostics::failed_display!(TargetFrameLayoutError, "target frame layout failed");

impl std::error::Error for TargetFrameLayoutError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NonAuthoritativeCalleeSaveStorageError {
    RootMismatch,
    UnsupportedPolicy,
    UnsupportedTargetCatalog,
    UnknownPreservedUnit(RegisterUnitId),
    NonCanonicalStorage,
    UsageMismatch,
    StorageGeometryOverflow,
    WorkOverflow,
    BudgetExceeded {
        required: OptimizationWorkUsage,
        budget: OptimizationWorkBudget,
    },
}

diagnostics::failed_display!(
    NonAuthoritativeCalleeSaveStorageError,
    "non-authoritative callee-save storage planning failed"
);

impl std::error::Error for NonAuthoritativeCalleeSaveStorageError {}

/// Checked callee-save storage. Frame layouts share this plan and compare it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedNonAuthoritativeCalleeSaveStorage {
    plan: Arc<NonAuthoritativeCalleeSaveStoragePlan>,
}

impl ValidatedNonAuthoritativeCalleeSaveStorage {
    pub fn into_plan(self) -> Arc<NonAuthoritativeCalleeSaveStoragePlan> {
        self.plan
    }
    pub fn plan(&self) -> &NonAuthoritativeCalleeSaveStoragePlan {
        &self.plan
    }
    pub fn shared_plan(&self) -> Arc<NonAuthoritativeCalleeSaveStoragePlan> {
        Arc::clone(&self.plan)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedTargetFrameLayout {
    demands: Arc<machine_code::frame_demands::MachineFrameDemands>,
    plan: Arc<TargetFrameLayoutPlan>,
}

impl ValidatedTargetFrameLayout {
    pub fn shared_demands(&self) -> Arc<machine_code::frame_demands::MachineFrameDemands> {
        Arc::clone(&self.demands)
    }

    pub fn plan(&self) -> &TargetFrameLayoutPlan {
        &self.plan
    }
    pub fn shared_plan(&self) -> Arc<TargetFrameLayoutPlan> {
        Arc::clone(&self.plan)
    }
    /// Whether `plan` is this checked plan. Shared plans compare by pointer
    /// first; a separately built copy must match field for field.
    pub fn has_plan(&self, plan: &Arc<TargetFrameLayoutPlan>) -> bool {
        self.plan == *plan
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameContinuationCustody {
    CallerActivationStack {
        return_address_size_bytes: u16,
    },
    LinkRegister {
        view: &'static str,
        saved_size_bytes: u16,
    },
}

impl FrameContinuationCustody {
    pub fn admits(self, custody: ReturnAddressFrameCustody) -> bool {
        matches!(
            (self, custody),
            (
                FrameContinuationCustody::CallerActivationStack { .. },
                ReturnAddressFrameCustody::CallerActivationStack { .. },
            ) | (
                FrameContinuationCustody::LinkRegister { .. },
                ReturnAddressFrameCustody::LiveLinkRegister { .. }
                    | ReturnAddressFrameCustody::SavedLinkRegister { .. },
            )
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameUnwindPolicy {
    pub abi: FrameAbiPreservationConvention,
    pub stack_pointer_view: &'static str,
    pub continuation: FrameContinuationCustody,
    pub preservation: FramePreservationPlacement,
}

/// Where a frame keeps its preserved registers and saved link register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FramePreservationPlacement {
    /// Above the local storage, at the top of the frame.
    AboveLocals,
    /// Directly above the outgoing-argument area, below the local storage.
    /// Windows ARM64 unwind codes describe a register saved at most 504
    /// bytes above the stack pointer, so its frames keep the save area low
    /// whatever their locals need.
    BelowLocals,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CallSiteStackContract {
    pub stack_alignment_bytes: u16,
    pub entry_residue_bytes: u64,
}

pub const fn stack_commit_granule_bytes(target: NativeTarget) -> Option<u64> {
    target.stack_commit_granule_bytes()
}

pub const fn frame_unwind_policy(target: NativeTarget) -> Option<FrameUnwindPolicy> {
    let Some(abi) = frame_abi_preservation_convention(target) else {
        return None;
    };
    let preservation = match (abi, target.object_format) {
        (FrameAbiPreservationConvention::DarwinAapcs64, ObjectFormat::Coff) => {
            FramePreservationPlacement::BelowLocals
        }
        (
            FrameAbiPreservationConvention::SystemVAMD64
            | FrameAbiPreservationConvention::MicrosoftX64
            | FrameAbiPreservationConvention::Aapcs64
            | FrameAbiPreservationConvention::DarwinAapcs64,
            ObjectFormat::Elf | ObjectFormat::MachO | ObjectFormat::Coff,
        ) => FramePreservationPlacement::AboveLocals,
        (
            FrameAbiPreservationConvention::SystemVAMD64
            | FrameAbiPreservationConvention::MicrosoftX64
            | FrameAbiPreservationConvention::Aapcs64
            | FrameAbiPreservationConvention::DarwinAapcs64,
            ObjectFormat::AlphaTape | ObjectFormat::WasmModule | ObjectFormat::WasmComponent,
        ) => return None,
    };
    let (stack_pointer_view, continuation) = match abi {
        FrameAbiPreservationConvention::SystemVAMD64
        | FrameAbiPreservationConvention::MicrosoftX64 => (
            "rsp",
            FrameContinuationCustody::CallerActivationStack {
                return_address_size_bytes: 8,
            },
        ),
        FrameAbiPreservationConvention::Aapcs64 | FrameAbiPreservationConvention::DarwinAapcs64 => {
            (
                "sp",
                FrameContinuationCustody::LinkRegister {
                    view: "x30",
                    saved_size_bytes: 8,
                },
            )
        }
    };
    Some(FrameUnwindPolicy {
        abi,
        stack_pointer_view,
        continuation,
        preservation,
    })
}

pub fn call_site_stack_contract(
    environment: &ValidatedTargetRegisterEnvironment,
    abi: FrameAbiPreservationConvention,
) -> Option<CallSiteStackContract> {
    let stack_alignment_bytes = selected_abi_preservation(environment)
        .ok()?
        .convention
        .stack_alignment;
    let target = environment.target();
    let entry_residue_bytes = match (target.architecture, abi) {
        (
            Architecture::X86_64,
            FrameAbiPreservationConvention::SystemVAMD64
            | FrameAbiPreservationConvention::MicrosoftX64,
        )
        | (
            Architecture::Aarch64,
            FrameAbiPreservationConvention::Aapcs64 | FrameAbiPreservationConvention::DarwinAapcs64,
        ) => u64::from(target.call_entry_stack_residue_bytes()?),
        (
            Architecture::X86_64,
            FrameAbiPreservationConvention::Aapcs64 | FrameAbiPreservationConvention::DarwinAapcs64,
        )
        | (
            Architecture::Aarch64,
            FrameAbiPreservationConvention::SystemVAMD64
            | FrameAbiPreservationConvention::MicrosoftX64,
        )
        | (
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64,
            FrameAbiPreservationConvention::SystemVAMD64
            | FrameAbiPreservationConvention::MicrosoftX64
            | FrameAbiPreservationConvention::Aapcs64
            | FrameAbiPreservationConvention::DarwinAapcs64,
        ) => return None,
    };
    Some(CallSiteStackContract {
        stack_alignment_bytes,
        entry_residue_bytes,
    })
}

#[derive(Clone, Copy)]
struct UnitMask<'a> {
    low: u128,
    has_high: bool,
    units: &'a [RegisterUnitId],
}

impl<'a> UnitMask<'a> {
    fn from_slice(units: &'a [RegisterUnitId]) -> Self {
        let mut low = 0u128;
        let mut has_high = false;
        for &unit in units {
            if (unit.0 as usize) < 128 {
                low |= 1u128 << unit.0;
            } else {
                has_high = true;
            }
        }
        Self {
            low,
            has_high,
            units,
        }
    }

    #[inline]
    fn contains(self, unit: &RegisterUnitId) -> bool {
        if (unit.0 as usize) < 128 {
            (self.low & (1u128 << unit.0)) != 0
        } else {
            self.has_high && self.units.contains(unit)
        }
    }
}

fn scan_function_frame_facts(
    function: &post_allocation_machine::PostAllocationMachineFunction,
    selected_function: Option<&selected_instructions::SelectedFunction>,
    target: NativeTarget,
    contracts: &selected_instructions::SelectedProgramContracts,
    stack_pointer_units: Option<UnitMask<'_>>,
    link_units: Option<UnitMask<'_>>,
) -> (Option<u16>, bool, bool, Vec<LocalStorageSlotId>) {
    let is_windows_x64 = target == NativeTarget::windows_x64();
    let mut has_call = false;
    let mut needs_windows_shadow = false;
    let mut writes_link_register = false;
    let mut uncommitted_stack = false;
    let mut loans = Vec::new();
    for instruction in function.instructions() {
        if matches!(
            instruction.alternative.key.family,
            MachineAlternativeFamily::CallScalar
                | MachineAlternativeFamily::InvokeNoNormal
                | MachineAlternativeFamily::CallUnit
                | MachineAlternativeFamily::CallAggregate
                | MachineAlternativeFamily::NormalizedForeignCall
        ) {
            has_call = true;
            if is_windows_x64 && !needs_windows_shadow {
                let is_private_call = selected_function
                    .and_then(|caller| caller.call(instruction.instruction))
                    .is_some_and(|contract| {
                        contract.call.call_plan.shadow_bytes == 0
                            && contract.call.target.machine().is_some_and(|callee| {
                                contracts.uses_private_windows_x64(target, callee)
                            })
                    });
                if !is_private_call {
                    needs_windows_shadow = true;
                }
            }
        }
        if !writes_link_register
            && let Some(units) = link_units
            && instruction
                .unit_defs
                .iter()
                .chain(&instruction.unit_clobbers)
                .any(|unit| units.contains(unit))
        {
            writes_link_register = true;
        }
        if !uncommitted_stack && let Some(units) = stack_pointer_units {
            let instruction_uses_uncommitted = match instruction.alternative.encoded.stack {
                selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 { .. }
                | selected_instructions::MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                    ..
                } => true,
                selected_instructions::MachineEncodedStackEffect::PopBytesV1 { .. } => false,
                selected_instructions::MachineEncodedStackEffect::UnchangedV1 => instruction
                    .unit_defs
                    .iter()
                    .chain(&instruction.unit_clobbers)
                    .any(|unit| units.contains(unit)),
            };
            if instruction_uses_uncommitted {
                uncommitted_stack = true;
            }
        }
        if let Some(post_allocation_machine::PhysicalAddressOperation::Frame(
            selected_instructions::FrameSlotAccess {
                access: selected_instructions::FrameSlotAccessKind::Address,
                slot: FrameStorageSlotId::Local(slot),
                ..
            },
        )) = instruction.address()
            && !matches!(slot, LocalStorageSlotId::Spill { .. })
        {
            loans.push(slot);
        }
    }
    if loans.len() > 1 {
        if !loans.is_sorted() {
            loans.sort_unstable();
        }
        loans.dedup();
    }
    let call_shadow = if !has_call {
        None
    } else if !is_windows_x64 {
        Some(0)
    } else if needs_windows_shadow {
        Some(32)
    } else {
        Some(0)
    };
    (call_shadow, writes_link_register, uncommitted_stack, loans)
}

pub fn uses_uncommitted_stack(
    function: &post_allocation_machine::PostAllocationMachineFunction,
    stack_pointer_units: &[RegisterUnitId],
) -> bool {
    function
        .instructions()
        .any(|instruction| match instruction.alternative.encoded.stack {
            selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 { .. }
            | selected_instructions::MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                ..
            } => true,
            selected_instructions::MachineEncodedStackEffect::PopBytesV1 { .. } => false,
            selected_instructions::MachineEncodedStackEffect::UnchangedV1 => instruction
                .unit_defs
                .iter()
                .chain(&instruction.unit_clobbers)
                .any(|unit| stack_pointer_units.contains(unit)),
        })
}

pub fn stable_address_loans(
    function: &post_allocation_machine::PostAllocationMachineFunction,
) -> Vec<LocalStorageSlotId> {
    let mut loans = Vec::new();
    for instruction in function.instructions() {
        let Some(post_allocation_machine::PhysicalAddressOperation::Frame(
            selected_instructions::FrameSlotAccess {
                access: selected_instructions::FrameSlotAccessKind::Address,
                slot: FrameStorageSlotId::Local(slot),
                ..
            },
        )) = instruction.address()
        else {
            continue;
        };
        if !matches!(slot, LocalStorageSlotId::Spill { .. }) {
            loans.push(slot);
        }
    }
    if loans.len() > 1 {
        if !loans.is_sorted() {
            loans.sort_unstable();
        }
        loans.dedup();
    }
    loans
}

pub fn unwind_restores(
    return_address: ReturnAddressFrameCustody,
    callee_save_slots: &[CalleeSaveFrameSlot],
) -> Vec<FrameUnwindRestore> {
    let mut restores = Vec::with_capacity(callee_save_slots.len() + 1);
    if let ReturnAddressFrameCustody::SavedLinkRegister {
        view,
        frame_offset_bytes,
        size_bytes,
    } = return_address
    {
        restores.push(FrameUnwindRestore {
            view,
            frame_offset_bytes,
            size_bytes: u64::from(size_bytes),
        });
    }
    restores.extend(
        callee_save_slots
            .iter()
            .rev()
            .map(|slot| FrameUnwindRestore {
                view: slot.storage_view,
                frame_offset_bytes: slot.frame_offset_bytes,
                size_bytes: slot.size_bytes,
            }),
    );
    restores
}

fn unwind_restores_match(
    return_address: ReturnAddressFrameCustody,
    callee_save_slots: &[CalleeSaveFrameSlot],
    actual: &[FrameUnwindRestore],
) -> bool {
    let saved_link = match return_address {
        ReturnAddressFrameCustody::SavedLinkRegister {
            view,
            frame_offset_bytes,
            size_bytes,
        } => Some(FrameUnwindRestore {
            view,
            frame_offset_bytes,
            size_bytes: u64::from(size_bytes),
        }),
        ReturnAddressFrameCustody::CallerActivationStack { .. }
        | ReturnAddressFrameCustody::LiveLinkRegister { .. } => None,
    };
    let expected_len = callee_save_slots.len() + usize::from(saved_link.is_some());
    if actual.len() != expected_len {
        return false;
    }
    let rest = if let Some(expected_link) = saved_link {
        if actual[0] != expected_link {
            return false;
        }
        &actual[1..]
    } else {
        actual
    };
    callee_save_slots
        .iter()
        .rev()
        .zip(rest)
        .all(|(slot, restore)| {
            restore.view == slot.storage_view
                && restore.frame_offset_bytes == slot.frame_offset_bytes
                && restore.size_bytes == slot.size_bytes
        })
}

pub fn committed_extent(row: &FunctionTargetFrameLayout) -> Option<u64> {
    let resident = row.red_zone_resident_bytes;
    let committed = row.frame_size_bytes.checked_sub(resident)?;
    if resident == 0 {
        return Some(committed);
    }
    (resident == row.frame_size_bytes
        && !row.contains_call
        && row.callee_save_slots.is_empty()
        && row.local_storage_slots.iter().all(|slot| {
            matches!(slot.id, LocalStorageSlotId::Spill { .. })
                && slot.alignment_bytes <= row.abi_stack_alignment_bytes
        }))
    .then_some(committed)
}

pub fn validate_non_authoritative_callee_save_storage(
    source: &AllocatedCalleeSavedRequirements,
    environment: &ValidatedTargetRegisterEnvironment,
    candidate: NonAuthoritativeCalleeSaveStoragePlan,
) -> Result<ValidatedNonAuthoritativeCalleeSaveStorage, NonAuthoritativeCalleeSaveStorageError> {
    let source_plan: &AllocatedCalleeSavedRequirementPlan = source;
    let catalog = selected_preservation_storage_catalog(environment)
        .map_err(|_| NonAuthoritativeCalleeSaveStorageError::UnsupportedTargetCatalog)?;
    if candidate.callee_saved_requirements != *source
        || candidate.register_environment != environment.identity()
        || candidate.physical_register_model != environment.physical().identity()
        || candidate.preservation_storage_catalog != catalog.identity()
        || candidate.target != environment.target()
        || candidate.abi != source_plan.abi
        || candidate.callee_saved_units != source_plan.callee_saved_units
        || source_plan.register_environment != environment.identity()
        || source_plan.physical_register_model != environment.physical().identity()
        || source_plan.target != environment.target()
    {
        return Err(NonAuthoritativeCalleeSaveStorageError::RootMismatch);
    }
    let replayed = admit_storage_plan(
        source,
        environment,
        candidate.policy,
        candidate.budget,
        reconstruct_storage_functions,
    )?;
    if candidate.usage != replayed.usage {
        return Err(NonAuthoritativeCalleeSaveStorageError::UsageMismatch);
    }
    if candidate.functions != replayed.functions {
        return Err(NonAuthoritativeCalleeSaveStorageError::NonCanonicalStorage);
    }
    Ok(seal_admitted_callee_save_storage(candidate))
}

/// Seal storage that `admit_storage_plan` just built from its roots.
///
/// `admit_storage_plan` fixes the roots and enforces the work budget, and the
/// derivation it ran rejects a requirement no storage group preserves. Replaying
/// the derivation would only compare it with itself; a body that retains its
/// stage inputs calls `validate_non_authoritative_callee_save_storage` instead.
pub fn seal_admitted_callee_save_storage(
    plan: NonAuthoritativeCalleeSaveStoragePlan,
) -> ValidatedNonAuthoritativeCalleeSaveStorage {
    ValidatedNonAuthoritativeCalleeSaveStorage {
        plan: Arc::new(plan),
    }
}

pub fn admit_storage_plan(
    source: &AllocatedCalleeSavedRequirements,
    environment: &ValidatedTargetRegisterEnvironment,
    policy: NonAuthoritativeCalleeSaveStoragePolicy,
    budget: OptimizationWorkBudget,
    functions: impl FnOnce(
        &AllocatedCalleeSavedRequirementPlan,
        &ValidatedPreservationStorageCatalog,
    ) -> Result<
        Vec<FunctionNonAuthoritativeCalleeSaveStorage>,
        NonAuthoritativeCalleeSaveStorageError,
    >,
) -> Result<NonAuthoritativeCalleeSaveStoragePlan, NonAuthoritativeCalleeSaveStorageError> {
    if policy != NonAuthoritativeCalleeSaveStoragePolicy::CanonicalTargetPreservationGroupsV1 {
        return Err(NonAuthoritativeCalleeSaveStorageError::UnsupportedPolicy);
    }
    let source_plan: &AllocatedCalleeSavedRequirementPlan = source;
    if source_plan.register_environment != environment.identity()
        || source_plan.physical_register_model != environment.physical().identity()
        || source_plan.target != environment.target()
    {
        return Err(NonAuthoritativeCalleeSaveStorageError::RootMismatch);
    }
    let preservation = selected_abi_preservation(environment)
        .map_err(|_| NonAuthoritativeCalleeSaveStorageError::UnsupportedTargetCatalog)?;
    let catalog = selected_preservation_storage_catalog(environment)
        .map_err(|_| NonAuthoritativeCalleeSaveStorageError::UnsupportedTargetCatalog)?;
    if source_plan.abi != preservation.kind
        || source_plan.callee_saved_units != preservation.convention.callee_saved
    {
        return Err(NonAuthoritativeCalleeSaveStorageError::RootMismatch);
    }
    let functions = functions(source_plan, &catalog)?;
    let usage = storage_usage(source_plan, &catalog, &functions)?;
    let ceiling = budget.for_extent(storage_extent(source_plan)?);
    if !usage.within(ceiling) {
        return Err(NonAuthoritativeCalleeSaveStorageError::BudgetExceeded {
            required: usage,
            budget: ceiling,
        });
    }
    Ok(NonAuthoritativeCalleeSaveStoragePlan {
        callee_saved_requirements: Arc::clone(source),
        register_environment: environment.identity(),
        physical_register_model: environment.physical().identity(),
        preservation_storage_catalog: catalog.identity(),
        target: environment.target(),
        abi: source_plan.abi,
        callee_saved_units: source_plan.callee_saved_units.clone(),
        policy,
        budget,
        usage,
        functions,
    })
}

fn reconstruct_storage_functions(
    source: &AllocatedCalleeSavedRequirementPlan,
    catalog: &ValidatedPreservationStorageCatalog,
) -> Result<Vec<FunctionNonAuthoritativeCalleeSaveStorage>, NonAuthoritativeCalleeSaveStorageError>
{
    let groups = &catalog.catalog().groups;
    let mut unit_groups = Vec::new();
    for (group_index, group) in groups.iter().enumerate() {
        for &unit in &group.preserved_units {
            unit_groups.push((unit, group_index));
        }
    }
    if unit_groups.len() > 1 {
        if !unit_groups.is_sorted_by_key(|&(unit, _)| unit) {
            unit_groups.sort_unstable_by_key(|&(unit, _)| unit);
        }
        if unit_groups.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(NonAuthoritativeCalleeSaveStorageError::NonCanonicalStorage);
        }
    }
    let mut grouped_requirements: Vec<(usize, AllocatedCalleeSavedUnitRequirement)> = Vec::new();
    source
        .functions
        .iter()
        .map(|function| {
            if function.modified_units.is_empty() {
                return Ok(FunctionNonAuthoritativeCalleeSaveStorage {
                    machine: function.machine,
                    abstract_area_bytes: 0,
                    abstract_area_alignment: 1,
                    slots: Vec::new(),
                });
            }
            grouped_requirements.clear();
            grouped_requirements.reserve(function.modified_units.len());
            for requirement in &function.modified_units {
                let unit_group_entry_index = unit_groups
                    .binary_search_by_key(&requirement.unit, |&(unit, _)| unit)
                    .map_err(|_| {
                        NonAuthoritativeCalleeSaveStorageError::UnknownPreservedUnit(
                            requirement.unit,
                        )
                    })?;
                grouped_requirements
                    .push((unit_groups[unit_group_entry_index].1, requirement.clone()));
            }
            if grouped_requirements.len() > 1
                && !grouped_requirements.is_sorted_by_key(|(group_index, _)| *group_index)
            {
                grouped_requirements.sort_by_key(|(group_index, _)| *group_index);
            }
            let mut slots = Vec::new();
            let mut extent = 0_u64;
            let mut max_alignment = 1_u64;
            let mut run_start = 0usize;
            while run_start < grouped_requirements.len() {
                let group_index = grouped_requirements[run_start].0;
                let mut run_end = run_start + 1;
                while run_end < grouped_requirements.len()
                    && grouped_requirements[run_end].0 == group_index
                {
                    run_end += 1;
                }
                let group = &groups[group_index];
                let modified_units: Vec<AllocatedCalleeSavedUnitRequirement> = grouped_requirements
                    [run_start..run_end]
                    .iter()
                    .map(|(_, req)| req.clone())
                    .collect();
                run_start = run_end;
                let alignment = group.alignment_bytes;
                let mask = alignment
                    .checked_sub(1)
                    .ok_or(NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow)?;
                let offset = extent
                    .checked_add(mask)
                    .map(|rounded| rounded & !mask)
                    .ok_or(NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow)?;
                extent = offset
                    .checked_add(group.size_bytes)
                    .ok_or(NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow)?;
                max_alignment = max_alignment.max(group.alignment_bytes);
                slots.push(NonAuthoritativeCalleeSaveSlot {
                    id: NonAuthoritativeCalleeSaveSlotId(u16::try_from(slots.len()).map_err(
                        |_| NonAuthoritativeCalleeSaveStorageError::StorageGeometryOverflow,
                    )?),
                    storage_group: group.id,
                    storage_view: group.storage_view,
                    preserved_units: group.preserved_units.clone(),
                    modified_units,
                    abstract_offset_bytes: offset,
                    size_bytes: group.size_bytes,
                    alignment_bytes: group.alignment_bytes,
                });
            }
            Ok(FunctionNonAuthoritativeCalleeSaveStorage {
                machine: function.machine,
                abstract_area_bytes: extent,
                abstract_area_alignment: max_alignment,
                slots,
            })
        })
        .collect()
}

fn storage_usage(
    source: &AllocatedCalleeSavedRequirementPlan,
    catalog: &ValidatedPreservationStorageCatalog,
    functions: &[FunctionNonAuthoritativeCalleeSaveStorage],
) -> Result<OptimizationWorkUsage, NonAuthoritativeCalleeSaveStorageError> {
    let function_count = count_storage(source.functions.len())?;
    let group_count = count_storage(catalog.catalog().groups.len())?;
    let preserved_unit_count = catalog
        .catalog()
        .groups
        .iter()
        .try_fold(0_u64, |total, group| {
            add_storage(total, count_storage(group.preserved_units.len())?)
        })?;
    let modified_unit_count = source.functions.iter().try_fold(0_u64, |total, function| {
        add_storage(total, count_storage(function.modified_units.len())?)
    })?;
    let witness_count = source
        .modified_units()
        .try_fold(0_u64, |total, requirement| {
            add_storage(total, count_storage(requirement.witnesses.len())?)
        })?;
    let slot_count = functions.iter().try_fold(0_u64, |total, function| {
        add_storage(total, count_storage(function.slots.len())?)
    })?;
    Ok(OptimizationWorkUsage {
        rule_evaluations: [1, function_count, modified_unit_count]
            .into_iter()
            .try_fold(0, add_storage)?,
        candidates: [group_count, modified_unit_count]
            .into_iter()
            .try_fold(0, add_storage)?,
        validation_steps: [
            1,
            group_count,
            preserved_unit_count,
            function_count,
            modified_unit_count,
            witness_count,
            slot_count,
        ]
        .into_iter()
        .try_fold(0, add_storage)?,
        commits: [
            1,
            function_count,
            slot_count,
            modified_unit_count,
            witness_count,
        ]
        .into_iter()
        .try_fold(0, add_storage)?,
        iterations: [
            1,
            group_count,
            preserved_unit_count,
            function_count,
            modified_unit_count,
            witness_count,
        ]
        .into_iter()
        .try_fold(0, add_storage)?,
    })
}

fn count_storage(value: usize) -> Result<u64, NonAuthoritativeCalleeSaveStorageError> {
    u64::try_from(value).map_err(|_| NonAuthoritativeCalleeSaveStorageError::WorkOverflow)
}

fn add_storage(left: u64, right: u64) -> Result<u64, NonAuthoritativeCalleeSaveStorageError> {
    left.checked_add(right)
        .ok_or(NonAuthoritativeCalleeSaveStorageError::WorkOverflow)
}

fn storage_extent(
    source: &AllocatedCalleeSavedRequirementPlan,
) -> Result<u64, NonAuthoritativeCalleeSaveStorageError> {
    source
        .functions
        .iter()
        .try_fold(count_storage(source.functions.len())?, |total, function| {
            function.modified_units.iter().try_fold(
                add_storage(total, count_storage(function.modified_units.len())?)?,
                |total, requirement| {
                    add_storage(total, count_storage(requirement.witnesses.len())?)
                },
            )
        })
}

pub fn prepare_frame_demands(
    machine: &Arc<PostAllocationMachinePlan>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<machine_code::frame_demands::MachineFrameDemands, TargetFrameLayoutError> {
    prepare_frame_demands_with_scratch(machine, environment, &mut LocalOverlayScratch::default())
}

/// The streaming allocator reuses the same overlay tables across functions.
fn resolve_demand_unit_masks(
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(Option<UnitMask<'_>>, Option<UnitMask<'_>>), TargetFrameLayoutError> {
    let policy = frame_unwind_policy(environment.target())
        .ok_or(TargetFrameLayoutError::UnsupportedTarget)?;
    let stack_pointer_units = environment
        .physical()
        .model()
        .view_named(policy.stack_pointer_view)
        .ok_or(TargetFrameLayoutError::MissingStackPointerView)?
        .units
        .as_slice();
    let link_units = match policy.continuation {
        FrameContinuationCustody::LinkRegister { view, .. } => Some(UnitMask::from_slice(
            environment
                .physical()
                .model()
                .view_named(view)
                .ok_or(TargetFrameLayoutError::MissingLinkRegisterView)?
                .units
                .as_slice(),
        )),
        FrameContinuationCustody::CallerActivationStack { .. } => None,
    };
    Ok((Some(UnitMask::from_slice(stack_pointer_units)), link_units))
}

fn build_function_frame_demands(
    target: NativeTarget,
    contracts: &selected_instructions::SelectedProgramContracts,
    function: &post_allocation_machine::PostAllocationMachineFunction<'_>,
    selected_function: Option<&selected_instructions::SelectedFunction>,
    stack_pointer_units: Option<UnitMask<'_>>,
    link_units: Option<UnitMask<'_>>,
    overlay_scratch: &mut LocalOverlayScratch,
) -> machine_code::frame_demands::FunctionFrameDemands {
    let (call_shadow_bytes, writes_link_register, uses_uncommitted_stack, stable_address_loans) =
        scan_function_frame_facts(
            function,
            selected_function,
            target,
            contracts,
            stack_pointer_units,
            link_units,
        );
    let private_windows_x64 = contracts.uses_private_windows_x64(target, function.machine);
    let local_overlays = local_lifetimes::local_storage_overlays_with_scratch(
        function,
        selected_function,
        overlay_scratch,
    );
    machine_code::frame_demands::FunctionFrameDemands {
        machine: function.machine,
        call_shadow_bytes,
        private_windows_x64,
        writes_link_register,
        uses_uncommitted_stack,
        stable_address_loans,
        local_overlays,
        local_storage_slots: function.local_storage_slots.to_vec(),
        outgoing_arguments: function.outgoing_arguments.to_vec(),
    }
}

/// Derive per-function frame demands directly from a single post-allocation
/// function without wrapping it in a synthetic `PostAllocationMachinePlan`.
pub fn prepare_function_frame_demands_with_scratch(
    target: NativeTarget,
    contracts: &selected_instructions::SelectedProgramContracts,
    function: &post_allocation_machine::PostAllocationMachineFunction<'_>,
    selected_function: Option<&selected_instructions::SelectedFunction>,
    environment: &ValidatedTargetRegisterEnvironment,
    overlay_scratch: &mut LocalOverlayScratch,
) -> Result<machine_code::frame_demands::FunctionFrameDemands, TargetFrameLayoutError> {
    let (stack_pointer_units, link_units) = resolve_demand_unit_masks(environment)?;
    Ok(build_function_frame_demands(
        target,
        contracts,
        function,
        selected_function,
        stack_pointer_units,
        link_units,
        overlay_scratch,
    ))
}

pub fn prepare_frame_demands_with_scratch(
    machine: &Arc<PostAllocationMachinePlan>,
    environment: &ValidatedTargetRegisterEnvironment,
    overlay_scratch: &mut LocalOverlayScratch,
) -> Result<machine_code::frame_demands::MachineFrameDemands, TargetFrameLayoutError> {
    use machine_code::frame_demands::*;
    let (stack_pointer_units, link_units) = if machine.functions().is_empty() {
        (None, None)
    } else {
        resolve_demand_unit_masks(environment)?
    };
    let mut build_demands = |function_index: usize| -> FunctionFrameDemands {
        let function = &machine.functions().at(function_index);
        let selected_function = machine
            .selected
            .functions
            .get(function_index)
            .filter(|selected_fn| selected_fn.machine == function.machine)
            .or_else(|| machine.selected.function(function.machine));
        build_function_frame_demands(
            machine.selected.target,
            &machine.selected.contracts,
            function,
            selected_function,
            stack_pointer_units,
            link_units,
            overlay_scratch,
        )
    };
    let function_count = machine.functions().len();
    let functions: Vec<FunctionFrameDemands> =
        (0..function_count).map(&mut build_demands).collect();
    Ok(MachineFrameDemands {
        plan: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(&machine.selected),
        homes: machine.homes.clone(),
        post_allocation_manifest: Arc::clone(&machine.post_allocation_manifest),
        target: machine.target,
        register_environment: machine.register_environment,
        physical_register_model: machine.physical_register_model,
        functions,
    })
}

pub fn validate_target_frame_demands(
    machine: Arc<machine_code::frame_demands::MachineFrameDemands>,
    requirements: &AllocatedCalleeSavedRequirements,
    storage: &ValidatedNonAuthoritativeCalleeSaveStorage,
    environment: &ValidatedTargetRegisterEnvironment,
    candidate: TargetFrameLayoutPlan,
) -> Result<ValidatedTargetFrameLayout, TargetFrameLayoutError> {
    validate_frame_roots(&machine, requirements, storage, environment, &candidate)?;
    validate_frame_layout_plan(&machine, requirements, storage, environment, &candidate)?;
    Ok(seal_validated_frame_layout(machine, candidate))
}

/// Seal a layout that frame planning just derived from these roots.
///
/// Frame planning already enforces the layout rules while it derives the plan,
/// so replaying them here would only compare the derivation with itself. A
/// body that retains its stage inputs calls `validate_target_frame_demands`
/// instead, which replays every rule.
pub fn seal_derived_target_frame_layout(
    machine: Arc<machine_code::frame_demands::MachineFrameDemands>,
    requirements: &AllocatedCalleeSavedRequirements,
    storage: &ValidatedNonAuthoritativeCalleeSaveStorage,
    environment: &ValidatedTargetRegisterEnvironment,
    candidate: TargetFrameLayoutPlan,
) -> Result<ValidatedTargetFrameLayout, TargetFrameLayoutError> {
    validate_frame_roots(&machine, requirements, storage, environment, &candidate)?;
    if candidate.functions.len() != machine.functions.len()
        || candidate
            .functions
            .iter()
            .zip(&machine.functions)
            .any(|(row, source)| row.machine != source.machine)
    {
        return Err(TargetFrameLayoutError::FunctionRosterMismatch);
    }
    Ok(seal_validated_frame_layout(machine, candidate))
}

fn validate_frame_roots(
    machine: &machine_code::frame_demands::MachineFrameDemands,
    requirements: &AllocatedCalleeSavedRequirements,
    storage: &ValidatedNonAuthoritativeCalleeSaveStorage,
    environment: &ValidatedTargetRegisterEnvironment,
    candidate: &TargetFrameLayoutPlan,
) -> Result<(), TargetFrameLayoutError> {
    if candidate.post_allocation_machine != machine.plan
        || candidate.callee_saved_requirements != *requirements
        || *candidate.callee_save_storage != *storage.plan()
        || candidate.register_environment != environment.identity()
        || candidate.physical_register_model != environment.physical().identity()
        || candidate.target != environment.target()
        || candidate.abi != requirements.abi
    {
        return Err(TargetFrameLayoutError::RootMismatch);
    }
    Ok(())
}

fn seal_validated_frame_layout(
    machine: Arc<machine_code::frame_demands::MachineFrameDemands>,
    candidate: TargetFrameLayoutPlan,
) -> ValidatedTargetFrameLayout {
    ValidatedTargetFrameLayout {
        demands: machine,
        plan: Arc::new(candidate),
    }
}

fn validate_frame_layout_plan(
    machine: &machine_code::frame_demands::MachineFrameDemands,
    requirements: &AllocatedCalleeSavedRequirements,
    storage: &ValidatedNonAuthoritativeCalleeSaveStorage,
    environment: &ValidatedTargetRegisterEnvironment,
    candidate: &TargetFrameLayoutPlan,
) -> Result<(), TargetFrameLayoutError> {
    use TargetFrameLayoutError as Error;
    let current = machine;
    let required: &AllocatedCalleeSavedRequirementPlan = requirements;
    let saved = storage.plan();
    if current.target != environment.target()
        || current.register_environment != environment.identity()
        || current.physical_register_model != environment.physical().identity()
        || required.selected != current.selected
        || required.homes != current.homes
        || required.post_allocation_manifest != current.post_allocation_manifest
        || required.register_environment != environment.identity()
        || required.physical_register_model != environment.physical().identity()
        || required.target != environment.target()
        || saved.callee_saved_requirements != *requirements
        || saved.register_environment != environment.identity()
        || saved.physical_register_model != environment.physical().identity()
        || saved.target != environment.target()
        || saved.abi != required.abi
    {
        return Err(Error::RootMismatch);
    }

    if current.functions.len() != required.functions.len()
        || current.functions.len() != saved.functions.len()
    {
        return Err(Error::FunctionRosterMismatch);
    }
    if candidate.functions.len() != current.functions.len() {
        return Err(Error::NonCanonicalLayout);
    }
    let call_site =
        call_site_stack_contract(environment, required.abi).ok_or(Error::UnsupportedTarget)?;
    if current.functions.is_empty() {
        return Ok(());
    }
    let unwind = frame_unwind_policy(environment.target()).ok_or(Error::UnsupportedTarget)?;
    if unwind.abi != required.abi {
        return Err(Error::UnsupportedTarget);
    }
    let probe_interval =
        stack_commit_granule_bytes(environment.target()).ok_or(Error::UnsupportedTarget)?;
    let red_zone_capacity = u64::from(
        selected_abi_preservation(environment)
            .map_err(|_| Error::UnsupportedTarget)?
            .convention
            .red_zone_bytes,
    );
    let physical = environment.physical().model();
    let stack = physical
        .view_named(unwind.stack_pointer_view)
        .ok_or(Error::MissingStackPointerView)?
        .id;
    let link_register = match unwind.continuation {
        FrameContinuationCustody::LinkRegister { view, .. } => Some(
            physical
                .view_named(view)
                .ok_or(Error::MissingLinkRegisterView)?
                .id,
        ),
        FrameContinuationCustody::CallerActivationStack { .. } => None,
    };
    for (((source, requirement), storage), row) in current
        .functions
        .iter()
        .zip(&required.functions)
        .zip(&saved.functions)
        .zip(&candidate.functions)
    {
        if source.machine != requirement.machine || source.machine != storage.machine {
            return Err(Error::FunctionRosterMismatch);
        }
        let calls = source.call_shadow_bytes.is_some();
        let shadow = u64::from(source.call_shadow_bytes.unwrap_or(0));
        let mut outgoing = shadow;
        let mut outgoing_entries = if source.outgoing_arguments.len() > 1 {
            Vec::with_capacity(source.outgoing_arguments.len())
        } else {
            Vec::new()
        };
        for slot in &source.outgoing_arguments {
            let start = u64::from(slot.abi_stack_byte_offset);
            let end = start
                + u64::from(
                    slot.reserved_byte_size(call_site.stack_alignment_bytes)
                        .ok_or(Error::GeometryOverflow)?,
                );
            // Each call's own calling policy validates its stack offsets against
            // its own `shadow_bytes`; an authored policy on Windows x86-64 may
            // place outgoing arguments below 32 while `outgoing` still reserves
            // the maximum shadow space of the function's calls.
            if !calls
                || slot.byte_size == 0
                || !slot.alignment.is_power_of_two()
                || !slot.abi_stack_byte_offset.is_multiple_of(u32::from(
                    slot.reservation_alignment(call_site.stack_alignment_bytes),
                ))
                || (slot.alignment > call_site.stack_alignment_bytes
                    && slot.id.role != selected_instructions::OutgoingArgumentSlotRole::ValueCopy)
                || end > u64::from(u32::MAX)
            {
                return Err(Error::NonCanonicalLayout);
            }
            if source.outgoing_arguments.len() > 1 {
                outgoing_entries.push((slot.id, start, end));
            }
            outgoing = outgoing.max(end);
        }
        if outgoing_entries.len() > 1
            && !outgoing_arguments_are_disjoint_and_unique(&mut outgoing_entries)
        {
            return Err(Error::NonCanonicalLayout);
        }
        let position = row
            .local_storage_positions(&source.local_storage_slots)
            .ok_or(Error::NonCanonicalLayout)?;
        let preservation_alignment = storage
            .slots
            .iter()
            .map(|slot| slot.alignment_bytes)
            .max()
            .unwrap_or(8)
            .max(8);
        if !preservation_alignment.is_power_of_two() {
            return Err(Error::NonCanonicalLayout);
        }
        let saves_link = matches!(
            unwind.continuation,
            FrameContinuationCustody::LinkRegister { .. }
        ) && (calls
            || source.writes_link_register
            || candidate.policy == TargetFrameLayoutPolicy::CanonicalSavedReturnAddressFrameV1);
        // Windows ARM64 frames keep preserved registers and the saved link
        // register directly above the outgoing area, then the locals.
        let low_preservation = match unwind.preservation {
            FramePreservationPlacement::AboveLocals => None,
            FramePreservationPlacement::BelowLocals => {
                let offset = if storage.slots.is_empty() {
                    outgoing
                } else {
                    outgoing
                        .checked_add(
                            (preservation_alignment - outgoing % preservation_alignment)
                                % preservation_alignment,
                        )
                        .ok_or(Error::GeometryOverflow)?
                };
                let end = storage
                    .abstract_area_bytes
                    .checked_add(offset)
                    .ok_or(Error::GeometryOverflow)?;
                let locals = match (saves_link, unwind.continuation) {
                    (
                        true,
                        FrameContinuationCustody::LinkRegister {
                            saved_size_bytes, ..
                        },
                    ) => {
                        let size = u64::from(saved_size_bytes);
                        end.checked_add((size - end % size) % size)
                            .and_then(|link| link.checked_add(size))
                            .ok_or(Error::GeometryOverflow)?
                    }
                    (
                        false,
                        FrameContinuationCustody::LinkRegister { .. }
                        | FrameContinuationCustody::CallerActivationStack { .. },
                    )
                    | (true, FrameContinuationCustody::CallerActivationStack { .. }) => end,
                };
                Some((offset, locals))
            }
        };
        let mut local_extent = low_preservation.map_or(outgoing, |(_, locals)| locals);
        let mut padding = LocalFramePadding::default();
        for (index, local) in source.local_storage_slots.iter().enumerate() {
            let placed =
                &row.local_storage_slots[position(index).ok_or(Error::NonCanonicalLayout)?];
            if local.byte_size == 0 || !local.alignment.is_power_of_two() {
                return Err(Error::NonCanonicalLayout);
            }
            if let Some(&backing) = source.local_overlays.get(index)
                && backing != machine_code::frame_demands::NO_LOCAL_OVERLAY
            {
                let backing = backing as usize;
                let home =
                    &row.local_storage_slots[position(backing).ok_or(Error::NonCanonicalLayout)?];
                if source
                    .local_overlays
                    .get(backing)
                    .copied()
                    .is_some_and(|owner| owner != machine_code::frame_demands::NO_LOCAL_OVERLAY)
                    || home.size_bytes < placed.size_bytes
                    || home.alignment_bytes < placed.alignment_bytes
                    || placed.frame_offset_bytes != home.frame_offset_bytes
                {
                    return Err(Error::NonCanonicalLayout);
                }
                continue;
            }
            if let Some(offset) = padding.take(placed, call_site.stack_alignment_bytes) {
                if placed.frame_offset_bytes != offset {
                    return Err(Error::NonCanonicalLayout);
                }
                continue;
            }
            if !minimal_aligned_extent(
                local_extent,
                placed.frame_offset_bytes,
                local_slot_placement_alignment(
                    local.byte_size,
                    local.alignment,
                    call_site.stack_alignment_bytes,
                ),
                0,
            ) {
                return Err(Error::NonCanonicalLayout);
            }
            padding.record(local_extent, placed.frame_offset_bytes);
            local_extent = placed
                .frame_offset_bytes
                .checked_add(placed.reserved_size_bytes(call_site.stack_alignment_bytes))
                .ok_or(Error::GeometryOverflow)?;
        }
        let loans = &source.stable_address_loans;
        if &row.stable_address_loans != loans {
            return Err(Error::NonCanonicalLayout);
        }
        if loans
            .iter()
            .any(|loan| row.local_storage_slot(*loan).is_none())
        {
            return Err(Error::NonCanonicalLayout);
        }
        let preservation_offset = if let Some((offset, _)) = low_preservation {
            offset
        } else if source.local_storage_slots.is_empty() && storage.slots.is_empty() {
            outgoing
        } else {
            let alignment = preservation_alignment;
            local_extent
                .checked_add((alignment - local_extent % alignment) % alignment)
                .ok_or(Error::GeometryOverflow)?
        };
        // The frame must cover everything below its top: the save area, and
        // for low preservation the locals above it.
        let frame_extent = if low_preservation.is_some() {
            local_extent
        } else {
            storage
                .abstract_area_bytes
                .checked_add(preservation_offset)
                .ok_or(Error::GeometryOverflow)?
        };
        let area = storage
            .abstract_area_bytes
            .checked_add(preservation_offset)
            .ok_or(Error::GeometryOverflow)?;
        if row.frame_size_bytes > MAX_FRAME_BYTES {
            return Err(Error::oversized_frame(
                row.machine.get(),
                row.frame_size_bytes,
                outgoing,
                &row.local_storage_slots,
            ));
        }
        let resident = row.red_zone_resident_bytes;
        let committed = committed_extent(row).ok_or(Error::NonCanonicalLayout)?;
        if resident != 0
            && (required.abi != FrameAbiPreservationConvention::SystemVAMD64
                || calls
                || source.uses_uncommitted_stack
                || !storage.slots.is_empty()
                || row.frame_size_bytes > red_zone_capacity)
        {
            return Err(Error::NonCanonicalLayout);
        }
        let touches = u64::from(row.stack_probe.touches);
        if row.stack_probe.interval_bytes != probe_interval
            || (touches == 0) != (committed <= probe_interval)
            || (touches != 0
                && !(touches
                    .checked_mul(probe_interval)
                    .is_some_and(|covered| covered >= committed)
                    && touches
                        .checked_sub(1)
                        .and_then(|earlier| earlier.checked_mul(probe_interval))
                        .is_some_and(|uncovered| uncovered < committed)))
        {
            return Err(Error::NonCanonicalLayout);
        }
        let effective_preservation_offset = match unwind.continuation {
            FrameContinuationCustody::CallerActivationStack { .. }
                if low_preservation.is_none() =>
            {
                top_aligned_preservation_offset(
                    preservation_offset,
                    area,
                    row.frame_size_bytes,
                    preservation_alignment,
                    !storage.slots.is_empty(),
                )
            }
            FrameContinuationCustody::CallerActivationStack { .. }
            | FrameContinuationCustody::LinkRegister { .. } => preservation_offset,
        };
        let effective_area = storage
            .abstract_area_bytes
            .checked_add(effective_preservation_offset)
            .ok_or(Error::GeometryOverflow)?;
        if row.machine != source.machine
            || row.contains_call != calls
            || row.pre_call_stack_alignment != call_site.stack_alignment_bytes
            || row.abi_stack_alignment_bytes != call_site.stack_alignment_bytes
            || row.outgoing_abi_area.byte_size != outgoing
            || u64::from(row.outgoing_abi_area.shadow_bytes) != shadow
            || row.callee_save_slots.len() != storage.slots.len()
            || row
                .callee_save_slots
                .iter()
                .zip(&storage.slots)
                .any(|(placed, abstract_slot)| {
                    placed.abstract_slot != abstract_slot.id
                        || placed.storage_view != abstract_slot.storage_view
                        || placed
                            .frame_offset_bytes
                            .checked_sub(effective_preservation_offset)
                            != Some(abstract_slot.abstract_offset_bytes)
                        || placed.size_bytes != abstract_slot.size_bytes
                        || placed.alignment_bytes != abstract_slot.alignment_bytes
                        || !save_region_is_disjoint(
                            placed.frame_offset_bytes,
                            placed.size_bytes,
                            placed.alignment_bytes,
                            effective_preservation_offset,
                            effective_area,
                        )
                })
        {
            return Err(Error::NonCanonicalLayout);
        }
        if row.stack_pointer != stack || !unwind.continuation.admits(row.return_address) {
            return Err(Error::NonCanonicalLayout);
        }
        match unwind.continuation {
            FrameContinuationCustody::CallerActivationStack {
                return_address_size_bytes,
            } => {
                let locals_need_aligned_activation =
                    source.local_storage_slots.iter().any(|slot| {
                        let required_alignment =
                            u64::from(slot.alignment).max(local_slot_placement_alignment(
                                slot.byte_size,
                                slot.alignment,
                                call_site.stack_alignment_bytes,
                            ));
                        !call_site
                            .entry_residue_bytes
                            .is_multiple_of(required_alignment)
                    });
                let (alignment, residue) = if calls
                    || locals_need_aligned_activation
                    || (required.abi == FrameAbiPreservationConvention::MicrosoftX64 && area != 0)
                {
                    (
                        u64::from(call_site.stack_alignment_bytes),
                        call_site.entry_residue_bytes,
                    )
                } else {
                    (8, 0)
                };
                if row.aarch64_dit_save_offset_bytes.is_some() {
                    return Err(Error::NonCanonicalLayout);
                }
                if !minimal_aligned_extent(area, row.frame_size_bytes, alignment, residue)
                    || row.return_address
                        != (ReturnAddressFrameCustody::CallerActivationStack {
                            post_prologue_offset_bytes: committed,
                            size_bytes: return_address_size_bytes,
                        })
                {
                    return Err(Error::NonCanonicalLayout);
                }
            }
            FrameContinuationCustody::LinkRegister {
                saved_size_bytes, ..
            } => {
                let link = link_register.expect("link register resolved for LinkRegister custody");
                let saved_size = u64::from(saved_size_bytes);
                if saves_link {
                    let ReturnAddressFrameCustody::SavedLinkRegister {
                        view,
                        frame_offset_bytes,
                        size_bytes,
                    } = row.return_address
                    else {
                        return Err(Error::NonCanonicalLayout);
                    };
                    let base_used = frame_offset_bytes
                        .checked_add(saved_size)
                        .ok_or(Error::GeometryOverflow)?
                        .max(frame_extent);
                    let used = match row.aarch64_dit_save_offset_bytes {
                        Some(dit_offset) => {
                            if !minimal_aligned_extent(base_used, dit_offset, 8, 0) {
                                return Err(Error::NonCanonicalLayout);
                            }
                            dit_offset.checked_add(8).ok_or(Error::GeometryOverflow)?
                        }
                        None => base_used,
                    };
                    if view != link
                        || size_bytes != saved_size_bytes
                        || !minimal_aligned_extent(area, frame_offset_bytes, saved_size, 0)
                        || !minimal_aligned_extent(
                            used,
                            row.frame_size_bytes,
                            u64::from(call_site.stack_alignment_bytes),
                            0,
                        )
                    {
                        return Err(Error::NonCanonicalLayout);
                    }
                } else {
                    let used = match row.aarch64_dit_save_offset_bytes {
                        Some(dit_offset) => {
                            if !minimal_aligned_extent(frame_extent, dit_offset, 8, 0) {
                                return Err(Error::NonCanonicalLayout);
                            }
                            dit_offset.checked_add(8).ok_or(Error::GeometryOverflow)?
                        }
                        None => frame_extent,
                    };
                    if row.return_address
                        != (ReturnAddressFrameCustody::LiveLinkRegister { view: link })
                        || !minimal_aligned_extent(
                            used,
                            row.frame_size_bytes,
                            u64::from(call_site.stack_alignment_bytes),
                            0,
                        )
                    {
                        return Err(Error::NonCanonicalLayout);
                    }
                }
            }
        }
        if !unwind_restores_match(
            row.return_address,
            &row.callee_save_slots,
            &row.unwind.restores,
        ) || row.unwind.released_bytes != committed
            || row.unwind.return_address != row.return_address
        {
            return Err(Error::NonCanonicalLayout);
        }
    }
    Ok(())
}

pub const fn top_aligned_preservation_offset(
    base_preservation_offset: u64,
    used_area_bytes: u64,
    frame_size_bytes: u64,
    preservation_alignment: u64,
    has_callee_saves: bool,
) -> u64 {
    if !has_callee_saves
        || preservation_alignment == 0
        || used_area_bytes < base_preservation_offset
    {
        return base_preservation_offset;
    }
    let Some(top_padding) = frame_size_bytes.checked_sub(used_area_bytes) else {
        return base_preservation_offset;
    };
    if top_padding != 0 && top_padding.is_multiple_of(preservation_alignment) {
        base_preservation_offset + top_padding
    } else {
        base_preservation_offset
    }
}

/// Keep the latest alignment gap between physical locals. Consume it from
/// the high end so any remainder stays contiguous. An overlay never owns
/// bytes and therefore neither creates nor consumes a gap.
#[derive(Default)]
pub struct LocalFramePadding {
    start: u64, // Inclusive low byte offset of the latest alignment gap.
    end: u64,   // Exclusive high byte offset; decremented as slots claim the suffix.
}

impl LocalFramePadding {
    pub fn record(&mut self, extent: u64, aligned: u64) {
        if extent < aligned {
            self.start = extent;
            self.end = aligned;
        }
    }

    pub fn take(
        &mut self,
        slot: &machine_code::LocalStorageFrameSlot,
        stack_alignment: u16,
    ) -> Option<u64> {
        let offset = self
            .end
            .checked_sub(slot.reserved_size_bytes(stack_alignment))?;
        let alignment =
            local_slot_placement_alignment(slot.size_bytes, slot.alignment_bytes, stack_alignment);
        if offset < self.start || !offset.is_multiple_of(alignment) {
            return None;
        }
        self.end = offset;
        Some(offset)
    }
}

pub const fn minimal_aligned_extent(used: u64, extent: u64, alignment: u64, residue: u64) -> bool {
    match extent.checked_sub(used) {
        Some(padding) => padding < alignment && extent % alignment == residue,
        None => false,
    }
}

pub const fn save_region_is_disjoint(
    offset: u64,
    size: u64,
    alignment: u64,
    outgoing: u64,
    end: u64,
) -> bool {
    if size == 0 || alignment == 0 || !offset.is_multiple_of(alignment) || offset < outgoing {
        return false;
    }
    match offset.checked_add(size) {
        Some(limit) => limit <= end,
        None => false,
    }
}

fn outgoing_arguments_are_disjoint_and_unique(
    entries: &mut [(selected_instructions::OutgoingArgumentSlotId, u64, u64)],
) -> bool {
    entries.sort_unstable_by_key(|&(slot_id, _, _)| slot_id);
    if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return false;
    }
    entries.sort_unstable_by_key(|&(slot_id, start, end)| (slot_id.invocation_site, start, end));
    !entries
        .windows(2)
        .any(|pair| pair[0].0.invocation_site == pair[1].0.invocation_site && pair[1].1 < pair[0].2)
}

#[cfg(test)]
mod tests {
    use super::{
        CallSiteStackContract, FrameAbiPreservationConvention, FrameContinuationCustody,
        FramePreservationPlacement, FrameUnwindPolicy, call_site_stack_contract,
        frame_unwind_policy, stack_commit_granule_bytes,
    };
    use crate::frame_protocol::{FrameProtocolCodec, frame_protocol_codec};
    use target::{Architecture, NativeTarget, ObjectFormat};

    #[test]
    fn all_six_hosted_targets_and_uefi_pin_exact_frame_abi_and_granule() {
        let x64_stack = FrameContinuationCustody::CallerActivationStack {
            return_address_size_bytes: 8,
        };
        let arm64_link = FrameContinuationCustody::LinkRegister {
            view: "x30",
            saved_size_bytes: 8,
        };
        let expected = [
            (
                NativeTarget::linux_x64(),
                FrameUnwindPolicy {
                    abi: FrameAbiPreservationConvention::SystemVAMD64,
                    stack_pointer_view: "rsp",
                    continuation: x64_stack,
                    preservation: FramePreservationPlacement::AboveLocals,
                },
                4_096_u64,
                8_u64,
                FrameProtocolCodec::X86_64,
            ),
            (
                NativeTarget::linux_arm64(),
                FrameUnwindPolicy {
                    abi: FrameAbiPreservationConvention::Aapcs64,
                    stack_pointer_view: "sp",
                    continuation: arm64_link,
                    preservation: FramePreservationPlacement::AboveLocals,
                },
                4_096,
                0,
                FrameProtocolCodec::Aarch64,
            ),
            (
                NativeTarget::macos_arm64(),
                FrameUnwindPolicy {
                    abi: FrameAbiPreservationConvention::DarwinAapcs64,
                    stack_pointer_view: "sp",
                    continuation: arm64_link,
                    preservation: FramePreservationPlacement::AboveLocals,
                },
                16_384,
                0,
                FrameProtocolCodec::Aarch64,
            ),
            (
                NativeTarget::macos_x64(),
                FrameUnwindPolicy {
                    abi: FrameAbiPreservationConvention::SystemVAMD64,
                    stack_pointer_view: "rsp",
                    continuation: x64_stack,
                    preservation: FramePreservationPlacement::AboveLocals,
                },
                4_096,
                8,
                FrameProtocolCodec::X86_64,
            ),
            (
                NativeTarget::windows_x64(),
                FrameUnwindPolicy {
                    abi: FrameAbiPreservationConvention::MicrosoftX64,
                    stack_pointer_view: "rsp",
                    continuation: x64_stack,
                    preservation: FramePreservationPlacement::AboveLocals,
                },
                4_096,
                8,
                FrameProtocolCodec::X86_64,
            ),
            (
                NativeTarget::windows_arm64(),
                FrameUnwindPolicy {
                    abi: FrameAbiPreservationConvention::DarwinAapcs64,
                    stack_pointer_view: "sp",
                    continuation: arm64_link,
                    preservation: FramePreservationPlacement::BelowLocals,
                },
                4_096,
                0,
                FrameProtocolCodec::Aarch64,
            ),
            (
                NativeTarget::uefi_x64(),
                FrameUnwindPolicy {
                    abi: FrameAbiPreservationConvention::MicrosoftX64,
                    stack_pointer_view: "rsp",
                    continuation: x64_stack,
                    preservation: FramePreservationPlacement::AboveLocals,
                },
                4_096,
                8,
                FrameProtocolCodec::X86_64,
            ),
        ];

        for hosted in NativeTarget::hosted_targets() {
            assert!(
                expected.iter().any(|(candidate, ..)| *candidate == hosted),
                "hosted target {hosted:?} must be pinned"
            );
        }

        for (target, policy, granule, residue, codec) in expected {
            assert_eq!(frame_unwind_policy(target), Some(policy), "{target:?}");
            assert_eq!(
                stack_commit_granule_bytes(target),
                Some(granule),
                "{target:?}"
            );
            assert_eq!(frame_protocol_codec(target), Some(codec), "{target:?}");
            let env = register_environment::baseline_target_register_environment(target).unwrap();
            assert_eq!(
                call_site_stack_contract(&env, policy.abi),
                Some(CallSiteStackContract {
                    stack_alignment_bytes: 16,
                    entry_residue_bytes: residue,
                }),
                "{target:?}"
            );
            // Cross-architecture ABI must fail closed.
            let wrong_abi = match codec {
                FrameProtocolCodec::X86_64 => FrameAbiPreservationConvention::Aapcs64,
                FrameProtocolCodec::Aarch64 => FrameAbiPreservationConvention::SystemVAMD64,
            };
            assert_eq!(
                call_site_stack_contract(&env, wrong_abi),
                None,
                "{target:?}"
            );
        }
    }

    #[test]
    fn unsupported_and_mismatched_target_pairs_fail_closed() {
        for target in [
            NativeTarget::alpha_bootstrap(),
            NativeTarget::wasm32_wasi(),
            NativeTarget::wasm32_freestanding(),
            NativeTarget::wasm32_wasi_p2(),
            NativeTarget::wasm64_wasi(),
            NativeTarget::wasm64_freestanding(),
            NativeTarget {
                architecture: Architecture::X86_64,
                object_format: ObjectFormat::WasmModule,
                pointer_size: 8,
                pointer_alignment: 8,
            },
            NativeTarget {
                architecture: Architecture::Aarch64,
                object_format: ObjectFormat::WasmComponent,
                pointer_size: 8,
                pointer_alignment: 8,
            },
        ] {
            assert_eq!(frame_unwind_policy(target), None, "{target:?}");
            assert_eq!(stack_commit_granule_bytes(target), None, "{target:?}");
            assert_eq!(frame_protocol_codec(target), None, "{target:?}");
        }
    }

    #[test]
    fn zero_alloc_unwind_restores_match_and_const_geometry_helpers() {
        use super::{
            CalleeSaveFrameSlot, NonAuthoritativeCalleeSaveSlotId, ReturnAddressFrameCustody,
            minimal_aligned_extent, save_region_is_disjoint, unwind_restores,
            unwind_restores_match,
        };
        use register_model::RegisterViewId;

        assert!(minimal_aligned_extent(16, 24, 16, 8));
        assert!(!minimal_aligned_extent(16, 40, 16, 8));
        assert_eq!(
            super::top_aligned_preservation_offset(0, 16, 24, 8, true),
            8
        );
        assert_eq!(
            super::top_aligned_preservation_offset(0, 24, 24, 8, true),
            0
        );
        assert_eq!(
            super::top_aligned_preservation_offset(32, 64, 72, 16, true),
            32
        );
        assert_eq!(
            super::top_aligned_preservation_offset(0, 16, 24, 8, false),
            0
        );
        assert!(save_region_is_disjoint(32, 8, 8, 32, 48));
        assert!(!save_region_is_disjoint(36, 8, 8, 32, 48));

        let ret = ReturnAddressFrameCustody::SavedLinkRegister {
            view: RegisterViewId(30),
            frame_offset_bytes: 16,
            size_bytes: 8,
        };
        let slots = [
            CalleeSaveFrameSlot {
                abstract_slot: NonAuthoritativeCalleeSaveSlotId(0),
                storage_view: RegisterViewId(19),
                frame_offset_bytes: 0,
                size_bytes: 8,
                alignment_bytes: 8,
            },
            CalleeSaveFrameSlot {
                abstract_slot: NonAuthoritativeCalleeSaveSlotId(1),
                storage_view: RegisterViewId(20),
                frame_offset_bytes: 8,
                size_bytes: 8,
                alignment_bytes: 8,
            },
        ];
        let mut expected = unwind_restores(ret, &slots);
        assert!(unwind_restores_match(ret, &slots, &expected));
        expected.swap(1, 2);
        assert!(!unwind_restores_match(ret, &slots, &expected));
    }

    #[test]
    fn uses_uncommitted_stack_detects_temporary_stack_and_stack_pointer_writes() {
        use register_model::{RegisterUnitId, RegisterUnitList, RegisterViewId};
        use selected_instructions::{
            MachineAlternative, MachineAlternativeApplicability, MachineAlternativeFamily,
            MachineAlternativeKey, MachineEncodedEffects, MachineEncodedStackEffect,
            MachineLatencyKnowledge, MachineSizeKnowledge, SelectedBlockId, SelectedInstructionId,
        };
        use semantic_vocabulary::MachineId;
        use std::sync::Arc;

        let rsp_view = RegisterViewId(4);
        let rsp_unit = RegisterUnitId(4);
        let rax_unit = RegisterUnitId(0);
        let make_function = |stack: MachineEncodedStackEffect, unit_defs: Vec<RegisterUnitId>| {
            let mut encoded = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
            encoded.stack = stack;
            let alternative = Arc::new(MachineAlternative {
                key: MachineAlternativeKey {
                    family: MachineAlternativeFamily::TaskRegisterRead,
                    variant: 0,
                },
                applicability: MachineAlternativeApplicability::Always,
                size: MachineSizeKnowledge::ExactBytes(4),
                latency: MachineLatencyKnowledge::StableBaselineUnavailable,
                encoded,
            });
            post_allocation_machine::MachineRows::from_editable(&[
                post_allocation_machine::editable::EditableFunction {
                    machine: MachineId::new(1).unwrap(),
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    blocks: vec![post_allocation_machine::editable::EditableBlock {
                        block: SelectedBlockId(0),
                        instructions: vec![
                            post_allocation_machine::editable::EditableInstruction {
                                instruction: SelectedInstructionId(0),
                                alternative,
                                operands: Vec::new(),
                                address: None,
                                implicit_unit_uses: RegisterUnitList::default(),
                                implicit_unit_defs: unit_defs.clone().into(),
                                implicit_unit_clobbers: RegisterUnitList::default(),
                                unit_uses: RegisterUnitList::default(),
                                unit_defs: unit_defs.into(),
                                unit_clobbers: RegisterUnitList::default(),
                            },
                        ],
                    }],
                },
            ])
        };

        // Ordinary instructions and `ret` (`PopBytesV1`) do not write below `rsp`.
        assert!(!super::uses_uncommitted_stack(
            &make_function(MachineEncodedStackEffect::UnchangedV1, vec![rax_unit])
                .functions()
                .at(0),
            &[rsp_unit],
        ));
        assert!(!super::uses_uncommitted_stack(
            &make_function(
                MachineEncodedStackEffect::PopBytesV1 {
                    stack_pointer: rsp_view,
                    byte_count: 8,
                },
                vec![rsp_unit],
            )
            .functions()
            .at(0),
            &[rsp_unit],
        ));

        // `TemporaryBytesV1` (e.g. directed rounding or `pushfq`), calls, and
        // non-return `rsp`-writing instructions (e.g. privilege exits) forbid red-zone storage.
        assert!(super::uses_uncommitted_stack(
            &make_function(
                MachineEncodedStackEffect::TemporaryBytesV1 {
                    stack_pointer: rsp_view,
                    byte_count: 16,
                },
                Vec::new(),
            )
            .functions()
            .at(0),
            &[rsp_unit],
        ));
        assert!(super::uses_uncommitted_stack(
            &make_function(
                MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                    stack_pointer: rsp_view,
                    return_address_byte_count: 8,
                },
                Vec::new(),
            )
            .functions()
            .at(0),
            &[rsp_unit],
        ));
        assert!(super::uses_uncommitted_stack(
            &make_function(MachineEncodedStackEffect::UnchangedV1, vec![rsp_unit])
                .functions()
                .at(0),
            &[rsp_unit],
        ));
    }

    #[test]
    fn committed_extent_rejects_over_aligned_red_zone_spills() {
        use machine_code::{
            FrameUnwindPlan, FunctionTargetFrameLayout, LocalStorageFrameSlot,
            OutgoingAbiFrameArea, ReturnAddressFrameCustody, StackProbePlan,
        };
        use register_model::RegisterViewId;
        use selected_instructions::{LocalStorageSlotId, VirtualRegisterId};
        use semantic_vocabulary::MachineId;

        let make_row = |alignment_bytes: u16, frame_size_bytes: u64| FunctionTargetFrameLayout {
            machine: MachineId::new(1).unwrap(),
            contains_call: false,
            stack_pointer: RegisterViewId(4),
            pre_call_stack_alignment: 16,
            frame_size_bytes,
            red_zone_resident_bytes: frame_size_bytes,
            abi_stack_alignment_bytes: 16,
            outgoing_abi_area: OutgoingAbiFrameArea {
                byte_size: 0,
                shadow_bytes: 0,
            },
            local_storage_slots: vec![LocalStorageFrameSlot {
                id: LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(0),
                },
                frame_offset_bytes: 0,
                size_bytes: u32::from(alignment_bytes),
                alignment_bytes,
            }],
            stable_address_loans: Vec::new(),
            callee_save_slots: Vec::new(),
            return_address: ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: 0,
                size_bytes: 8,
            },
            stack_probe: StackProbePlan {
                interval_bytes: 4_096,
                touches: 0,
            },
            unwind: FrameUnwindPlan {
                restores: Vec::new(),
                released_bytes: 0,
                return_address: ReturnAddressFrameCustody::CallerActivationStack {
                    post_prologue_offset_bytes: 0,
                    size_bytes: 8,
                },
            },
            allocated_facts: Default::default(),
            use_vex_xmm_saves: false,
            aarch64_dit_save_offset_bytes: None,
        };

        assert_eq!(super::committed_extent(&make_row(16, 24)), Some(0));
        assert_eq!(super::committed_extent(&make_row(32, 56)), None);
    }

    #[test]
    fn wide_local_slots_promote_placement_alignment_to_stack_alignment() {
        use machine_code::LocalStorageFrameSlot;
        use selected_instructions::{LocalStorageSlotId, VirtualRegisterId};

        // Narrow slots (< 16 bytes) retain their ABI alignment, capped at stack alignment.
        assert_eq!(super::local_slot_placement_alignment(1, 1, 16), 1);
        assert_eq!(super::local_slot_placement_alignment(8, 4, 16), 4);
        assert_eq!(super::local_slot_placement_alignment(8, 8, 16), 8);
        assert_eq!(super::local_slot_placement_alignment(15, 1, 16), 1);
        assert_eq!(super::local_slot_placement_alignment(8, 32, 16), 16);

        // Wide slots (>= 16 bytes) promote placement alignment to ABI stack alignment
        // (16 bytes) without exceeding stack alignment for over-aligned slots.
        assert_eq!(super::local_slot_placement_alignment(16, 1, 16), 16);
        assert_eq!(super::local_slot_placement_alignment(24, 4, 16), 16);
        assert_eq!(super::local_slot_placement_alignment(65_600, 4, 16), 16);
        assert_eq!(super::local_slot_placement_alignment(64, 64, 16), 16);
        assert_eq!(super::local_slot_placement_alignment(64, 4, 8), 8);

        // Padding reuse honors promoted 16-byte placement alignment for >= 16-byte slots.
        let mut padding = super::LocalFramePadding::default();
        padding.record(8, 24);
        let wide_byte_array = LocalStorageFrameSlot {
            id: LocalStorageSlotId::Spill {
                register: VirtualRegisterId(0),
            },
            frame_offset_bytes: 0,
            size_bytes: 16,
            alignment_bytes: 1,
        };
        assert_eq!(padding.take(&wide_byte_array, 16), None);

        let mut aligned_padding = super::LocalFramePadding::default();
        aligned_padding.record(16, 32);
        assert_eq!(aligned_padding.take(&wide_byte_array, 16), Some(16));
    }
}
