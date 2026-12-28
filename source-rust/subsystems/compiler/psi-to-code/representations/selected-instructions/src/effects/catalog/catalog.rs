// Target machine-effect catalog declarations (`MachineEffectCatalog`,
// `PreparedMachineEffectCatalog`), semantic kind inventory
// (`MachineSemanticKind`), alternative families (`MachineAlternativeFamily`),
// and catalog admission (`validate_machine_effect_catalog`).
//
// Each `MachineEffectDeclaration` pairs one `MachineSemanticKind` with its
// target `RegisterConstraintKey`, its declared barrier/memory/trap/call/cleanup
// surface, and one or more `MachineAlternative` encodings. `MachineSemanticKind::ALL`
// concatenates fixed variants, carrier families, and dynamic form tables
// (`TrappingForm`, `AtomicForm`, `IeeeFloatArithmeticForm`,
// `FloatResultPolicyForm`, `AccessorScalarForm`) into a single compile-time
// sorted array so catalog rosters and identity hashes stay canonical without
// runtime sorting.

// Trusted compiler-owned ISA builders obtain a process-cached
// `Arc<PreparedMachineEffectCatalog>` via `canonical_machine_effect_catalog`,
// avoiding redundant catalog construction and hashing per compile. Separately
// supplied or untrusted catalogs must enter through
// `validate_isa_machine_effect_catalog`, which runs `validate_machine_effect_catalog`
// (roster, duplicate-key, and per-declaration admission checks) and compares the
// result against the canonical target catalog.

mod alternative_family;
mod constraint_keys;
mod identity;
mod implicit_state;
mod semantic_kind;
pub use alternative_family::MachineAlternativeFamily;
pub use implicit_state::ImplicitMachineState;
pub use semantic_kind::MachineSemanticKind;
#[path = "validation/validation.rs"]
mod validation;

use register_model::PreparedRegisterConstraintCatalog;

use validation::validate_declaration;

use crate::SelectedConstraintKeys;
pub use identity::{
    MachineIdentityBytes, alternative_family_tag, encode_machine_alternative_identity,
    encode_machine_alternative_key_identity, encode_machine_encoded_effects_identity,
    machine_effect_catalog_identity, saturating_family_tag, trapping_family_tag,
};
use register_model::RegisterConstraintFamily::SystemCall;
use register_model::{RegisterConstraintCatalogIdentity, RegisterConstraintKey, RegisterViewId};
use target::NativeTarget;

pub fn validate_machine_effect_catalog(
    constraints: &PreparedRegisterConstraintCatalog,
    catalog: MachineEffectCatalog,
) -> Result<PreparedMachineEffectCatalog, MachineEffectCatalogValidationError> {
    if catalog.target.architecture != constraints.architecture() {
        return Err(MachineEffectCatalogValidationError::TargetArchitectureMismatch);
    }
    if catalog.register_constraints != constraints.identity() {
        return Err(MachineEffectCatalogValidationError::RegisterConstraintRootMismatch);
    }
    let mut selected = catalog.selected_keys.in_identity_order();
    if catalog.selected_keys.invoke_no_normal != catalog.selected_keys.ordinary_call_constraints() {
        return Err(MachineEffectCatalogValidationError::DeclarationRosterMismatch);
    }
    selected.sort_unstable();
    if selected.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(MachineEffectCatalogValidationError::DuplicateSelectedConstraintKey);
    }
    if catalog
        .declarations
        .windows(2)
        .any(|pair| pair[0].semantic > pair[1].semantic)
    {
        return Err(MachineEffectCatalogValidationError::NonCanonicalDeclarations);
    }
    let expected = catalog.selected_keys.declaration_keys();
    if catalog.declarations.len() != expected.len()
        || catalog
            .declarations
            .iter()
            .zip(&expected)
            .any(|(actual, (semantic, constraint))| {
                actual.semantic != *semantic || actual.constraint != *constraint
            })
    {
        return Err(MachineEffectCatalogValidationError::DeclarationRosterMismatch);
    }
    for declaration in &catalog.declarations {
        let row = constraints.constraint(declaration.constraint).ok_or(
            MachineEffectCatalogValidationError::UnknownConstraint(declaration.semantic),
        )?;
        validate_declaration(catalog.target.architecture, row, declaration)?;
    }
    let identity = machine_effect_catalog_identity(&catalog);
    Ok(PreparedMachineEffectCatalog::new(catalog, identity))
}

crate::identity::sha256_identity!(MachineEffectCatalogIdentity);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MachineAlternativeKey {
    pub family: MachineAlternativeFamily,
    pub variant: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MachineAlternativeApplicability {
    Always,
    ResultAliasesOperand {
        result: u16,
        operand: u16,
    },
    ResultAliasesOperandAndDistinctFromOperand {
        result: u16,
        aliased_operand: u16,
        distinct_operand: u16,
    },
    ResultAliasesOperands {
        result: u16,
        left: u16,
        right: u16,
    },
    ResultDistinctFromOperands {
        result: u16,
        left: u16,
        right: u16,
    },
    AtLeastOneOperandDoesNotAliasView {
        left: u16,
        right: u16,
        excluded_view: RegisterViewId,
    },
    OptimizationSelected {
        optimization: optimization_core::Optimization,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineMemoryEffect {
    PrivateCallbackMaterializationV1,
    CatalogFenceV1,
    AtomicFenceV1,
    TemporaryStackStorageV1,
    AtomicPointerV1,
    PackedBinary16BytesV1,
    PackedUnary16To16BytesV1,
    PackedUnary8To16BytesV1,
    PackedUnary16To8BytesV1,
    PackedUnary4To16BytesV1,
    PackedUnary16To4BytesV1,
    PackedVectorLoadBytesV1,
    PackedVectorStoreBytesV1,
    PackedTernary16BytesV1,
    CopyBytesV1,
    ScanByteSequenceV1,
    ReadEncodedScalarV1,
    WriteEncodedScalarV1,
    CompareByteSequencesV1,
    ZeroBytesV1,
    HostedWriteByteV1,
    TaskRegisterActivationV1,
    InstalledInterruptCpuCheckV1,
    InstalledInterruptTaskCommitV1,
    InstalledInterruptTablePublicationV1,

    SegmentDescriptorReloadV1,
    WritePointerV1,
    NoneV1,
    ReadPointerV1,
    WriteFrameStorageV1,
    ReadFrameStorageV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineTrapBehavior {
    ExplicitCrashV1,
    TrappingIntegerV1,
    HostedExitReturnedV1,
    HostedWriteFailureV1,
    NeverV1,
    MayArchitecturalFaultV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineBarrier {
    ExternalEffect,
    None,
    ControlFlow,
    Call,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineCallEffect {
    NoneV1,
    SupervisorNormalReturnV1,
    InternalNormalReturnV1 { pre_call_stack_alignment: u16 },
    InternalNoNormalV1 { pre_call_stack_alignment: u16 },
    ExternalNormalReturnV1 { pre_call_stack_alignment: u16 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineCleanupEffect {
    NoneV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineSizeKnowledge {
    ExactBytes(u16),
    EncoderResolved {
        minimum_bytes: u16,
        maximum_bytes: Option<u16>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineLatencyKnowledge {
    StableBaselineUnavailable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineEncodedEffects {
    pub implicit_state: ImplicitMachineState,
    pub external_operand_reads: Vec<u16>,
    pub external_operand_writes: Vec<u16>,
    pub implicit_unit_uses: Vec<register_model::RegisterUnitId>,
    pub implicit_unit_defs: Vec<register_model::RegisterUnitId>,
    pub implicit_unit_clobbers: Vec<register_model::RegisterUnitId>,
    pub memory: MachineEncodedMemoryEffect,
    pub stack: MachineEncodedStackEffect,
    pub trap: MachineEncodedTrapBehavior,
    pub control: MachineEncodedControlEffect,
}

impl MachineEncodedEffects {
    pub fn catalog_fence_v1() -> Self {
        Self {
            memory: MachineEncodedMemoryEffect::CatalogFenceV1,
            ..Self::fallthrough_v1(Vec::new(), Vec::new())
        }
    }

    pub fn atomic_fence_v1() -> Self {
        Self {
            memory: MachineEncodedMemoryEffect::AtomicFenceV1,
            ..Self::fallthrough_v1(Vec::new(), Vec::new())
        }
    }

    pub fn fallthrough_v1(
        external_operand_reads: Vec<u16>,
        external_operand_writes: Vec<u16>,
    ) -> Self {
        Self {
            external_operand_reads,
            external_operand_writes,
            implicit_state: ImplicitMachineState::None,
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: Vec::new(),
            memory: MachineEncodedMemoryEffect::NoneV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::NeverV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        }
    }

    pub fn supervisor_call_v1(row: &register_model::RegisterInstructionConstraint) -> Self {
        Self {
            external_operand_reads: row.operand_reads(),
            external_operand_writes: row.operand_writes(),
            implicit_state: ImplicitMachineState::None,
            implicit_unit_uses: row.implicit_uses.clone(),
            implicit_unit_defs: row.implicit_defs.clone(),
            implicit_unit_clobbers: row.clobbers.clone(),
            memory: MachineEncodedMemoryEffect::NoneV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::SupervisorCallV1,
        }
    }

    pub fn crash_v1(program_counter: &[register_model::RegisterUnitId]) -> Self {
        Self {
            implicit_unit_uses: program_counter.to_vec(),
            implicit_unit_defs: program_counter.to_vec(),
            trap: MachineEncodedTrapBehavior::ExplicitCrashV1,
            control: MachineEncodedControlEffect::CrashV1,
            ..Self::fallthrough_v1(Vec::new(), Vec::new())
        }
    }

    pub fn privileged_stop_v1(
        program_counter: &[register_model::RegisterUnitId],
        control_flags: &[register_model::RegisterUnitId],
    ) -> Self {
        Self {
            implicit_unit_uses: program_counter.to_vec(),
            implicit_unit_defs: program_counter.to_vec(),
            implicit_unit_clobbers: control_flags.to_vec(),
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::PrivilegedStopV1,
            ..Self::fallthrough_v1(Vec::new(), Vec::new())
        }
    }

    pub fn float_result_policy_v1(
        inputs: u16,
        clobbers: Vec<register_model::RegisterUnitId>,
        trapping: bool,
    ) -> Self {
        let mut effects = Self {
            implicit_unit_clobbers: clobbers,
            ..Self::fallthrough_v1((0..inputs).collect(), vec![inputs])
        };
        if trapping {
            effects.trap = MachineEncodedTrapBehavior::TrappingIntegerV1;
            effects.control = MachineEncodedControlEffect::FallThroughOrTrapV1;
        }
        effects
    }
}

pub use super::memory::MachineEncodedMemoryEffect;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineEncodedStackEffect {
    TemporaryBytesV1 {
        stack_pointer: RegisterViewId,
        byte_count: u16,
    },
    UnchangedV1,
    PopBytesV1 {
        stack_pointer: RegisterViewId,
        byte_count: u16,
    },
    CallReturnAddressLifecycleV1 {
        stack_pointer: RegisterViewId,
        return_address_byte_count: u16,
    },
}

impl MachineEncodedStackEffect {
    /// Saved caller registers, link, flags and sysctl output storage.
    pub const AARCH64_CPU_PROBE_BYTES: u16 = 688;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineEncodedTrapBehavior {
    ExplicitCrashV1,
    TrappingIntegerV1,
    HostedExitReturnedV1,
    HostedWriteFailureV1,
    NeverV1,
    MayArchitecturalFaultV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineEncodedControlEffect {
    CrashV1,
    FallThroughOrTrapV1,
    FallThroughOrStopV1,
    PrivilegedStopV1,
    HostedExitOrTrapV1,
    HostedWriteReturnOrTrapV1,
    FallThroughV1,
    AtomicRetryUntilCommitV1,
    ConditionalRelativeBranchV1,
    ReturnFromActivationStackV1,
    ReturnIndirectRegisterV1 { target: RegisterViewId },
    DirectRelativeCallV1,
    DirectRelativeTailCallV1,
    IndirectExternalCallV1,
    IndirectTableCallOrTrapV1,
    SupervisorCallV1,
    UnconditionalRelativeBranchV1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineAlternative {
    pub key: MachineAlternativeKey,
    pub applicability: MachineAlternativeApplicability,
    pub size: MachineSizeKnowledge,
    pub latency: MachineLatencyKnowledge,
    pub encoded: MachineEncodedEffects,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineEffectDeclaration {
    pub semantic: MachineSemanticKind,
    pub constraint: RegisterConstraintKey, // Must exist in the catalog's `PreparedRegisterConstraintCatalog`.
    pub memory: MachineMemoryEffect,
    pub trap: MachineTrapBehavior,
    pub barrier: MachineBarrier,
    pub call: MachineCallEffect,
    pub cleanup: MachineCleanupEffect,
    pub alternatives: std::sync::Arc<[std::sync::Arc<MachineAlternative>]>, // Non-empty, strictly sorted by `key`, all sharing `MachineAlternativeFamily::from(semantic)`.
}

impl MachineEffectDeclaration {
    pub fn prefetch_read(
        constraint: register_model::RegisterConstraintKey,
        size: MachineSizeKnowledge,
    ) -> Self {
        Self::single(
            MachineSemanticKind::PrefetchRead,
            constraint,
            MachineMemoryEffect::NoneV1,
            MachineTrapBehavior::NeverV1,
            MachineBarrier::ExternalEffect,
            MachineAlternativeFamily::PrefetchRead,
            size,
            MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new()),
        )
    }

    pub fn cpu_pause(constraint: register_model::RegisterConstraintKey, byte_count: u8) -> Self {
        Self::single(
            MachineSemanticKind::CpuPause,
            constraint,
            MachineMemoryEffect::NoneV1,
            MachineTrapBehavior::NeverV1,
            MachineBarrier::ExternalEffect,
            MachineAlternativeFamily::CpuPause,
            MachineSizeKnowledge::ExactBytes(byte_count.into()),
            MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new()),
        )
    }

    pub fn map_alternatives<E>(
        &mut self,
        mut transform: impl FnMut(&mut MachineAlternative) -> Result<(), E>,
    ) -> Result<(), E> {
        let updated = self
            .alternatives
            .iter()
            .map(|alternative| {
                let mut cloned = (**alternative).clone();
                transform(&mut cloned)?;
                Ok(std::sync::Arc::new(cloned))
            })
            .collect::<Result<Vec<_>, E>>()?;
        self.alternatives = std::sync::Arc::from(updated);
        Ok(())
    }

    pub fn edit_alternatives(&mut self, edit: impl FnOnce(&mut Vec<MachineAlternative>)) {
        let mut owned: Vec<MachineAlternative> = self
            .alternatives
            .iter()
            .map(|alternative| (**alternative).clone())
            .collect();
        edit(&mut owned);
        self.alternatives = owned.into_iter().map(std::sync::Arc::new).collect();
    }

    pub fn call(
        semantic: MachineSemanticKind,
        constraint: RegisterConstraintKey,
        pre_call_stack_alignment: u16,
        byte_count: u16,
        foreign_supervisor_bytes: Option<u16>,
        encoded: MachineEncodedEffects,
    ) -> Self {
        let mut alternative = MachineAlternative {
            key: MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(byte_count),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded,
        };
        let call = match foreign_supervisor_bytes {
            Some(supervisor_byte_count) if constraint.family == SystemCall => {
                alternative.size = MachineSizeKnowledge::ExactBytes(supervisor_byte_count);
                alternative.encoded.memory = MachineEncodedMemoryEffect::NoneV1;
                alternative.encoded.stack = MachineEncodedStackEffect::UnchangedV1;
                alternative.encoded.control = MachineEncodedControlEffect::SupervisorCallV1;
                MachineCallEffect::SupervisorNormalReturnV1
            }
            Some(_) => MachineCallEffect::ExternalNormalReturnV1 {
                pre_call_stack_alignment,
            },
            None if matches!(
                semantic,
                MachineSemanticKind::InvokeNoNormal | MachineSemanticKind::TailCall
            ) =>
            {
                MachineCallEffect::InternalNoNormalV1 {
                    pre_call_stack_alignment,
                }
            }
            None => MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment,
            },
        };
        Self {
            semantic,
            constraint,
            memory: MachineMemoryEffect::NoneV1,
            trap: MachineTrapBehavior::NeverV1,
            barrier: MachineBarrier::Call,
            call,
            cleanup: MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from([std::sync::Arc::new(alternative)]),
        }
    }

    pub fn single(
        semantic: MachineSemanticKind,
        constraint: RegisterConstraintKey,
        memory: MachineMemoryEffect,
        trap: MachineTrapBehavior,
        barrier: MachineBarrier,
        family: MachineAlternativeFamily,
        size: MachineSizeKnowledge,
        encoded: MachineEncodedEffects,
    ) -> Self {
        Self {
            semantic,
            constraint,
            memory,
            trap,
            barrier,
            call: MachineCallEffect::NoneV1,
            cleanup: MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from([std::sync::Arc::new(MachineAlternative {
                key: MachineAlternativeKey { family, variant: 0 },
                applicability: MachineAlternativeApplicability::Always,
                size,
                latency: MachineLatencyKnowledge::StableBaselineUnavailable,
                encoded,
            })]),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineEffectCatalog {
    pub target: NativeTarget,
    pub register_constraints: RegisterConstraintCatalogIdentity, // Must match the `PreparedRegisterConstraintCatalog` passed to validation.
    pub selected_keys: SelectedConstraintKeys,
    pub declarations: Vec<MachineEffectDeclaration>, // Sorted by `semantic` and matching `selected_keys.declaration_keys()` 1:1.
}

impl MachineEffectCatalog {
    pub fn declaration(
        &self,
        constraint: RegisterConstraintKey,
    ) -> Option<&MachineEffectDeclaration> {
        self.declarations
            .iter()
            .find(|declaration| declaration.constraint == constraint)
    }

    pub fn declaration_by_semantic(
        &self,
        semantic: MachineSemanticKind,
    ) -> Option<&MachineEffectDeclaration> {
        self.declarations
            .binary_search_by_key(&semantic, |declaration| declaration.semantic)
            .ok()
            .map(|index| &self.declarations[index])
    }

    pub fn declaration_by_semantic_mut(
        &mut self,
        semantic: MachineSemanticKind,
    ) -> Option<&mut MachineEffectDeclaration> {
        let index = self
            .declarations
            .binary_search_by_key(&semantic, |declaration| declaration.semantic)
            .ok()?;
        Some(&mut self.declarations[index])
    }
}

#[derive(Debug, Clone, Copy)]
enum DeclarationSlot {
    Empty,
    Unique(u32),
    Ambiguous,
}

#[derive(Debug)]
struct DeclarationLookupIndex {
    by_constraint: Box<[(u64, DeclarationSlot)]>,
    constraint_mask: usize,
    by_pair: Box<[(MachineSemanticKind, RegisterConstraintKey, DeclarationSlot)]>,
    pair_mask: usize,
}

impl DeclarationLookupIndex {
    #[inline]
    fn pack_constraint(key: RegisterConstraintKey) -> u64 {
        (u64::from(key.family.tag()) << 32) | u64::from(key.variant)
    }

    #[inline]
    fn hash_constraint(packed: u64) -> usize {
        let mixed = packed.wrapping_mul(0x517c_c1b7_2722_0a95);
        (mixed ^ (mixed >> 32)) as usize
    }

    #[inline]
    fn hash_pair(semantic: MachineSemanticKind, constraint: RegisterConstraintKey) -> usize {
        struct SemanticKeyHasher(u64);
        impl std::hash::Hasher for SemanticKeyHasher {
            #[inline]
            fn finish(&self) -> u64 {
                self.0
            }
            #[inline]
            fn write(&mut self, bytes: &[u8]) {
                for &byte in bytes {
                    self.0 = (self.0.rotate_left(5) ^ u64::from(byte))
                        .wrapping_mul(0x517c_c1b7_2722_0a95);
                }
            }
            #[inline]
            fn write_u8(&mut self, value: u8) {
                self.0 =
                    (self.0.rotate_left(5) ^ u64::from(value)).wrapping_mul(0x517c_c1b7_2722_0a95);
            }
            #[inline]
            fn write_u16(&mut self, value: u16) {
                self.0 =
                    (self.0.rotate_left(5) ^ u64::from(value)).wrapping_mul(0x517c_c1b7_2722_0a95);
            }
            #[inline]
            fn write_u32(&mut self, value: u32) {
                self.0 =
                    (self.0.rotate_left(5) ^ u64::from(value)).wrapping_mul(0x517c_c1b7_2722_0a95);
            }
            #[inline]
            fn write_u64(&mut self, value: u64) {
                self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x517c_c1b7_2722_0a95);
            }
            #[inline]
            fn write_usize(&mut self, value: usize) {
                self.write_u64(value as u64);
            }
        }
        let mut hasher = SemanticKeyHasher(0);
        std::hash::Hash::hash(&semantic, &mut hasher);
        let packed = Self::pack_constraint(constraint);
        let mixed = (hasher.0 ^ packed.wrapping_mul(0x517c_c1b7_2722_0a95).rotate_left(17))
            .wrapping_mul(0x517c_c1b7_2722_0a95);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn build(rows: &[MachineEffectDeclaration]) -> Self {
        let slot_count = (rows.len().saturating_mul(2)).max(8).next_power_of_two();
        let mask = slot_count - 1;
        let mut by_constraint = vec![(0u64, DeclarationSlot::Empty); slot_count];
        let mut by_pair: Vec<(MachineSemanticKind, RegisterConstraintKey, DeclarationSlot)> = vec![
                (
                    MachineSemanticKind::ALL[0],
                    RegisterConstraintKey {
                        family: SystemCall,
                        variant: 0,
                    },
                    DeclarationSlot::Empty,
                );
                slot_count
            ];
        for (row_index, row) in rows.iter().enumerate() {
            let row_u32 = u32::try_from(row_index).expect("declaration row fits u32");
            let packed = Self::pack_constraint(row.constraint);
            let mut cslot = Self::hash_constraint(packed) & mask;
            loop {
                match by_constraint[cslot] {
                    (_, DeclarationSlot::Empty) => {
                        by_constraint[cslot] = (packed, DeclarationSlot::Unique(row_u32));
                        break;
                    }
                    (existing, DeclarationSlot::Unique(_)) if existing == packed => {
                        by_constraint[cslot].1 = DeclarationSlot::Ambiguous;
                        break;
                    }
                    (existing, DeclarationSlot::Ambiguous) if existing == packed => break,
                    (_, DeclarationSlot::Unique(_) | DeclarationSlot::Ambiguous) => {
                        cslot = (cslot + 1) & mask;
                    }
                }
            }
            let mut pslot = Self::hash_pair(row.semantic, row.constraint) & mask;
            loop {
                match by_pair[pslot] {
                    (_, _, DeclarationSlot::Empty) => {
                        by_pair[pslot] = (
                            row.semantic,
                            row.constraint,
                            DeclarationSlot::Unique(row_u32),
                        );
                        break;
                    }
                    (existing_sem, existing_con, DeclarationSlot::Unique(_))
                        if existing_sem == row.semantic && existing_con == row.constraint =>
                    {
                        by_pair[pslot].2 = DeclarationSlot::Ambiguous;
                        break;
                    }
                    (existing_sem, existing_con, DeclarationSlot::Ambiguous)
                        if existing_sem == row.semantic && existing_con == row.constraint =>
                    {
                        break;
                    }
                    (_, _, DeclarationSlot::Unique(_) | DeclarationSlot::Ambiguous) => {
                        pslot = (pslot + 1) & mask;
                    }
                }
            }
        }
        Self {
            by_constraint: by_constraint.into_boxed_slice(),
            constraint_mask: mask,
            by_pair: by_pair.into_boxed_slice(),
            pair_mask: mask,
        }
    }

    #[inline]
    fn find<'a>(
        &self,
        rows: &'a [MachineEffectDeclaration],
        semantic: MachineSemanticKind,
        constraint: RegisterConstraintKey,
    ) -> Option<Option<&'a MachineEffectDeclaration>> {
        let packed = Self::pack_constraint(constraint);
        let mut cslot = Self::hash_constraint(packed) & self.constraint_mask;
        loop {
            match self.by_constraint[cslot] {
                (_, DeclarationSlot::Empty) => return None,
                (existing, DeclarationSlot::Unique(row_index)) if existing == packed => {
                    let row = &rows[row_index as usize];
                    return (row.semantic == semantic).then_some(Some(row));
                }
                (existing, DeclarationSlot::Ambiguous) if existing == packed => break,
                (_, DeclarationSlot::Unique(_) | DeclarationSlot::Ambiguous) => {
                    cslot = (cslot + 1) & self.constraint_mask;
                }
            }
        }
        let mut pslot = Self::hash_pair(semantic, constraint) & self.pair_mask;
        loop {
            match self.by_pair[pslot] {
                (_, _, DeclarationSlot::Empty) => return None,
                (existing_sem, existing_con, DeclarationSlot::Unique(row_index))
                    if existing_sem == semantic && existing_con == constraint =>
                {
                    return Some(Some(&rows[row_index as usize]));
                }
                (existing_sem, existing_con, DeclarationSlot::Ambiguous)
                    if existing_sem == semantic && existing_con == constraint =>
                {
                    return Some(None);
                }
                (_, _, DeclarationSlot::Unique(_) | DeclarationSlot::Ambiguous) => {
                    pslot = (pslot + 1) & self.pair_mask;
                }
            }
        }
    }
}

/// Identity-bound machine effects prepared by their trusted ISA producer or checked on receipt.
/// Preparation alone does not claim independent validation of the ISA description.
#[derive(Debug, Clone)]
pub struct PreparedMachineEffectCatalog {
    catalog: MachineEffectCatalog,
    identity: MachineEffectCatalogIdentity,
    declaration_index: std::sync::Arc<std::sync::OnceLock<DeclarationLookupIndex>>,
}

impl Eq for PreparedMachineEffectCatalog {}

impl PartialEq for PreparedMachineEffectCatalog {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity && self.catalog == other.catalog
    }
}

impl PreparedMachineEffectCatalog {
    fn new(catalog: MachineEffectCatalog, identity: MachineEffectCatalogIdentity) -> Self {
        Self {
            catalog,
            identity,
            declaration_index: std::sync::Arc::new(std::sync::OnceLock::new()),
        }
    }

    pub const fn catalog(&self) -> &MachineEffectCatalog {
        &self.catalog
    }

    pub const fn identity(&self) -> MachineEffectCatalogIdentity {
        self.identity
    }

    #[inline]
    pub fn find_declaration(
        &self,
        semantic: MachineSemanticKind,
        constraint: RegisterConstraintKey,
    ) -> Option<Option<&MachineEffectDeclaration>> {
        let index = self
            .declaration_index
            .get_or_init(|| DeclarationLookupIndex::build(&self.catalog.declarations));
        index.find(&self.catalog.declarations, semantic, constraint)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineEffectCatalogValidationError {
    TargetArchitectureMismatch,
    RegisterConstraintRootMismatch,
    DuplicateSelectedConstraintKey,
    NonCanonicalDeclarations,
    DeclarationRosterMismatch,
    UnknownConstraint(MachineSemanticKind),
    NonCanonicalAlternatives(MachineSemanticKind),
    EmptyAlternatives(MachineSemanticKind),
    AlternativeFamilyMismatch(MachineSemanticKind),
    InvalidAlternativeApplicability(MachineSemanticKind),
    InvalidEncodedEffects(MachineSemanticKind),
    InvalidSizeKnowledge(MachineSemanticKind),
    BarrierMismatch(MachineSemanticKind),
}

impl std::fmt::Display for MachineEffectCatalogValidationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "invalid machine-effect catalog: {self:?}")
    }
}

impl std::error::Error for MachineEffectCatalogValidationError {}

fn standard_effect_target_slot(target: NativeTarget) -> Option<usize> {
    if target == NativeTarget::linux_x64() {
        Some(0)
    } else if target == NativeTarget::macos_x64() {
        Some(1)
    } else if target == NativeTarget::windows_x64() {
        Some(2)
    } else if target == NativeTarget::uefi_x64() {
        Some(3)
    } else if target == NativeTarget::linux_arm64() {
        Some(4)
    } else if target == NativeTarget::macos_arm64() {
        Some(5)
    } else if target == NativeTarget::windows_arm64() {
        Some(6)
    } else {
        None
    }
}

/// Reuses the compiler-owned ISA catalog and its identity without replaying its producer.
/// The builder must be the target's trusted ISA owner, not a decoder of supplied data.
/// Separately supplied catalogs enter through `validate_isa_machine_effect_catalog`.
pub fn canonical_machine_effect_catalog<E>(
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
    build: impl FnOnce(
        NativeTarget,
        &PreparedRegisterConstraintCatalog,
    ) -> Result<MachineEffectCatalog, E>,
) -> Result<std::sync::Arc<PreparedMachineEffectCatalog>, E> {
    let constraint_identity = constraints.identity();
    if let Some(slot) = standard_effect_target_slot(target) {
        type StandardEntry = (
            RegisterConstraintCatalogIdentity,
            std::sync::Arc<PreparedMachineEffectCatalog>,
        );
        static STANDARD_CATALOGS: [std::sync::OnceLock<StandardEntry>; 7] =
            [const { std::sync::OnceLock::new() }; 7];
        if let Some((seen_identity, retained)) = STANDARD_CATALOGS[slot].get() {
            if *seen_identity == constraint_identity {
                return Ok(retained.clone());
            }
        } else {
            let catalog = build(target, constraints)?;
            let identity = machine_effect_catalog_identity(&catalog);
            let built = std::sync::Arc::new(PreparedMachineEffectCatalog::new(catalog, identity));
            let entry =
                STANDARD_CATALOGS[slot].get_or_init(|| (constraint_identity, built.clone()));
            if entry.0 == constraint_identity {
                return Ok(entry.1.clone());
            }
            return Ok(built);
        }
    }
    type Canonical = (
        NativeTarget,
        RegisterConstraintCatalogIdentity,
        std::sync::Arc<PreparedMachineEffectCatalog>,
    );
    static CANONICAL: std::sync::OnceLock<std::sync::Mutex<Vec<Canonical>>> =
        std::sync::OnceLock::new();
    let registry = CANONICAL.get_or_init(Default::default);
    if let Some(catalog) = registry.lock().ok().and_then(|entries| {
        entries
            .iter()
            .find(|(seen_target, seen_identity, _)| {
                *seen_target == target && *seen_identity == constraint_identity
            })
            .map(|(_, _, catalog)| catalog.clone())
    }) {
        return Ok(catalog);
    }
    let catalog = build(target, constraints)?;
    let identity = machine_effect_catalog_identity(&catalog);
    let catalog = std::sync::Arc::new(PreparedMachineEffectCatalog::new(catalog, identity));
    if let Ok(mut entries) = registry.lock() {
        // Concurrent cold preparations may finish together; publish one retained
        // value so every caller borrows the same catalog rather than a second copy.
        if let Some((_, _, retained)) = entries.iter().find(|(seen_target, seen_identity, _)| {
            *seen_target == target && *seen_identity == constraint_identity
        }) {
            return Ok(retained.clone());
        }
        entries.push((target, constraint_identity, catalog.clone()));
    }
    Ok(catalog)
}

#[derive(Debug)]
pub enum IsaCatalogValidation<E> {
    ArchitectureMismatch,
    Structural(MachineEffectCatalogValidationError),
    SemanticMismatch,
    Builder(E),
}

pub fn validate_isa_machine_effect_catalog<E>(
    architecture: target::Architecture,
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
    catalog: MachineEffectCatalog,
    build: impl Fn(NativeTarget, &PreparedRegisterConstraintCatalog) -> Result<MachineEffectCatalog, E>,
) -> Result<PreparedMachineEffectCatalog, IsaCatalogValidation<E>> {
    if target.architecture != architecture || constraints.architecture() != architecture {
        return Err(IsaCatalogValidation::ArchitectureMismatch);
    }
    let canonical = canonical_machine_effect_catalog(target, constraints, build)
        .map_err(IsaCatalogValidation::Builder)?;
    let validated = validate_machine_effect_catalog(constraints, catalog)
        .map_err(IsaCatalogValidation::Structural)?;
    if validated.catalog() != canonical.catalog() {
        return Err(IsaCatalogValidation::SemanticMismatch);
    }
    Ok(validated)
}

#[macro_export]
macro_rules! isa_machine_effect_catalog_plumbing {
    ($error:ident, $validate:ident, $architecture:expr, $label:literal, $build:path) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum $error {
            TargetArchitectureMismatch,
            UnsupportedTargetAbi,
            Structural($crate::MachineEffectCatalogValidationError),
            TargetSemanticMismatch,
        }

        impl std::fmt::Display for $error {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "invalid {} machine effects: {:?}", $label, self)
            }
        }

        impl std::error::Error for $error {}

        pub fn $validate(
            target: ::target::NativeTarget,
            constraints: &::register_model::PreparedRegisterConstraintCatalog,
            catalog: $crate::MachineEffectCatalog,
        ) -> Result<$crate::PreparedMachineEffectCatalog, $error> {
            $crate::validate_isa_machine_effect_catalog(
                $architecture,
                target,
                constraints,
                catalog,
                $build,
            )
            .map_err(|failure| match failure {
                $crate::IsaCatalogValidation::ArchitectureMismatch => {
                    $error::TargetArchitectureMismatch
                }
                $crate::IsaCatalogValidation::Structural(error) => $error::Structural(error),
                $crate::IsaCatalogValidation::SemanticMismatch => $error::TargetSemanticMismatch,
                $crate::IsaCatalogValidation::Builder(error) => error,
            })
        }
    };
}
