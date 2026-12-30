#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We own the shared admission check (`admit`), unresolved relocation fixup carrier
// (`Fixup`), and validated template record (`Template`) for `NormalizedForeignCall`
// selected instructions across x86-64 and AArch64. When a backend encodes or
// validates an unresolved normalized foreign call, we verify that the target is
// supported, the physical register model identity is canonical, the instruction
// kind's `{boundary, ordinal}` matches the retained record and names a symbolic
// import (or a callback-free fixed activation matching `provider_execution`), the
// evaluated register operand views and accesses match the roster row, and the
// single admitted alternative carries the exact declared machine effects.

// Scope boundary: we centralize normalized-foreign-call template admission and
// carriers here so x86-64 and AArch64 cannot diverge in how they authenticate
// foreign-call records, operand views, or effect footprints before emitting
// architecture-specific call sequences and callback materialization groups. Only
// the terminal call bytes, callback destination encodings, and relocation fixup
// kinds remain with the individual instruction-set crates.

// Provenance: `isa-aarch64` and `isa-x86_64` instantiate `Fixup` and `Template`
// with their architecture-specific fixup kind, state, and callback destination
// types, and call `admit` from their `selected_form_encoding` foreign-call
// encoders and validators.

use register_model::{
    PhysicalRegisterModelIdentity, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterViewId, ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    MachineAlternativeKey, MachineEffectDeclaration, MachineEncodedEffects,
    SelectedInstructionKind, SelectedNormalizedForeignCall,
};
use semantic_vocabulary::BoundaryMachineId;
use target::NativeTarget;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    UnsupportedTarget,
    NonCanonicalPhysicalModel,
    InstructionKindMismatch,
    AlternativeMismatch,
    OperandViewMismatch,
    EffectMismatch,
    MalformedTemplate,
    FixupMismatch,
}

impl std::fmt::Display for Error {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "invalid normalized-foreign-call template: {self:?}"
        )
    }
}

impl std::error::Error for Error {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fixup<Kind, State, Callback> {
    pub kind: Kind, // Architecture-specific relocation kind for the terminal import call.
    pub state: State, // Architecture-specific fixup state for the unresolved import field.
    pub boundary: BoundaryMachineId, // Boundary machine owning the foreign call declaration.
    pub ordinal: u32, // Roster ordinal of the selected foreign call within the boundary.
    pub opcode_byte_offset: u16, // Byte offset of the terminal call instruction within the template.
    pub patch_byte_offset: u16,  // Byte offset of the relocation patch field within the template.
    pub reference_byte_offset: u16, // Byte offset used as the relocation reference origin.
    pub patch_byte_width: u8,    // Width in bytes of the relocation patch field.
    pub callbacks: Vec<Callback>, // Private callback address materializations in roster order.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Template<Fixup> {
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: Vec<RegisterViewId>,
    effects: MachineEncodedEffects,
    bytes: Vec<u8>,
    fixup: Fixup,
}

impl<Fixup> Template<Fixup> {
    pub fn new(
        kind: SelectedInstructionKind,
        alternative: MachineAlternativeKey,
        operand_views: &[RegisterViewId],
        effects: &MachineEncodedEffects,
        bytes: &[u8],
        fixup: Fixup,
    ) -> Self {
        Self::from_owned(
            kind,
            alternative,
            operand_views.to_vec(),
            effects.clone(),
            bytes.to_vec(),
            fixup,
        )
    }

    pub const fn from_owned(
        kind: SelectedInstructionKind,
        alternative: MachineAlternativeKey,
        operand_views: Vec<RegisterViewId>,
        effects: MachineEncodedEffects,
        bytes: Vec<u8>,
        fixup: Fixup,
    ) -> Self {
        Self {
            kind,
            alternative,
            operand_views,
            effects,
            bytes,
            fixup,
        }
    }

    pub const fn kind(&self) -> SelectedInstructionKind {
        self.kind
    }

    pub const fn alternative(&self) -> MachineAlternativeKey {
        self.alternative
    }

    pub fn operand_views(&self) -> &[RegisterViewId] {
        &self.operand_views
    }

    pub const fn effects(&self) -> &MachineEncodedEffects {
        &self.effects
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub const fn fixup(&self) -> &Fixup {
        &self.fixup
    }
}

pub fn admit(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    effects: &MachineEncodedEffects,
    record: &SelectedNormalizedForeignCall,
    accepts_target: impl Fn(NativeTarget) -> bool,
    canonical_physical_identity: impl Fn() -> PhysicalRegisterModelIdentity,
    constraint: impl Fn(&SelectedNormalizedForeignCall) -> Option<RegisterInstructionConstraint>,
    declaration: impl Fn(
        &SelectedNormalizedForeignCall,
        &RegisterInstructionConstraint,
    ) -> Option<MachineEffectDeclaration>,
) -> Result<(BoundaryMachineId, u32), Error> {
    if !accepts_target(target) {
        return Err(Error::UnsupportedTarget);
    }
    if physical.identity() != canonical_physical_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    let SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } = kind else {
        return Err(Error::InstructionKindMismatch);
    };
    if record.call.boundary != boundary
        || record.call.binding.native_target() != Some(target)
        || (record.call.binding.import_locator().is_none()
            && !record.call.binding.fixed_activation().is_some_and(|fixed| {
                fixed.boundary == boundary
                    && record.call.callbacks.is_empty()
                    && record
                        .call
                        .binding
                        .matches_execution(record.call.provider_execution)
            }))
        || operand_views.len() != operand_accesses.len()
    {
        return Err(Error::OperandViewMismatch);
    }
    let row = constraint(record).ok_or(Error::OperandViewMismatch)?;
    if row.operands.len() != operand_views.len()
        || row
            .operands
            .iter()
            .zip(operand_views.iter().zip(operand_accesses))
            .any(|(operand, (view, access))| {
                operand.fixed_view != Some(*view) || operand.access != *access
            })
    {
        return Err(Error::OperandViewMismatch);
    }
    let declared = declaration(record, &row).ok_or(Error::EffectMismatch)?;
    let [expected] = &*declared.alternatives else {
        return Err(Error::AlternativeMismatch);
    };
    if alternative != expected.key {
        return Err(Error::AlternativeMismatch);
    }
    if effects != &expected.encoded {
        return Err(Error::EffectMismatch);
    }
    Ok((boundary, ordinal))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarCallFixup<Kind, State> {
    pub kind: Kind,
    pub state: State,
    pub callee: semantic_vocabulary::MachineId,
    pub opcode_byte_offset: u16,
    pub patch_byte_offset: u16,
    pub reference_byte_offset: u16,
    pub patch_byte_width: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarCallTemplate<const BYTE_COUNT: usize, Fixup> {
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: Vec<RegisterViewId>,
    effects: MachineEncodedEffects,
    bytes: [u8; BYTE_COUNT],
    fixup: Fixup,
}

impl<const BYTE_COUNT: usize, Fixup: Copy> ScalarCallTemplate<BYTE_COUNT, Fixup> {
    pub fn new(
        kind: SelectedInstructionKind,
        alternative: MachineAlternativeKey,
        operand_views: &[RegisterViewId],
        effects: &MachineEncodedEffects,
        bytes: [u8; BYTE_COUNT],
        fixup: Fixup,
    ) -> Self {
        Self {
            kind,
            alternative,
            operand_views: operand_views.to_vec(),
            effects: effects.clone(),
            bytes,
            fixup,
        }
    }

    pub const fn kind(&self) -> SelectedInstructionKind {
        self.kind
    }

    pub const fn alternative(&self) -> MachineAlternativeKey {
        self.alternative
    }

    pub fn operand_views(&self) -> &[RegisterViewId] {
        &self.operand_views
    }

    pub const fn effects(&self) -> &MachineEncodedEffects {
        &self.effects
    }

    pub const fn bytes(&self) -> &[u8; BYTE_COUNT] {
        &self.bytes
    }

    pub const fn fixup(&self) -> Fixup {
        self.fixup
    }
}

pub fn row_matches_views(
    row: &RegisterInstructionConstraint,
    operand_views: &[RegisterViewId],
) -> bool {
    row.operands.len() == operand_views.len()
        && row
            .operands
            .iter()
            .zip(operand_views)
            .all(|(operand, view)| operand.fixed_view == Some(*view))
}

pub fn admit_dynamic_call<'effects>(
    physical: &ValidatedPhysicalRegisterModel,
    canonical_identity: PhysicalRegisterModelIdentity,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    selector_register_name: &str,
    operand_views: &'effects [RegisterViewId],
    effects: &'effects MachineEncodedEffects,
) -> Result<
    (
        u64,
        Vec<RegisterViewId>,
        std::borrow::Cow<'effects, MachineEncodedEffects>,
        usize,
    ),
    Error,
> {
    if physical.identity() != canonical_identity {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    let code_offset = kind
        .call_target()
        .and_then(|target| target.indirect_code_offset())
        .ok_or(Error::InstructionKindMismatch)?;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let family = match kind {
        SelectedInstructionKind::CallUnit { .. } => {
            selected_instructions::MachineAlternativeFamily::CallUnit
        }
        SelectedInstructionKind::CallScalar { .. } => {
            selected_instructions::MachineAlternativeFamily::CallScalar
        }
        SelectedInstructionKind::CallAggregate { .. } => {
            selected_instructions::MachineAlternativeFamily::CallAggregate
        }
        _ => return Err(Error::InstructionKindMismatch),
    };
    if alternative != (MachineAlternativeKey { family, variant: 1 }) {
        return Err(Error::AlternativeMismatch);
    }
    let selector_view = physical
        .model()
        .view_named(selector_register_name)
        .ok_or(Error::OperandViewMismatch)?
        .id;
    let (ordinary_views, abi_effects) =
        selected_instructions::calls::private_inputs::ordinary_operands(
            physical,
            operand_views,
            effects,
        )
        .ok_or(Error::OperandViewMismatch)?;
    let mut stripped_views = ordinary_views.into_owned();
    let selector_position = stripped_views
        .iter()
        .position(|view| *view == selector_view)
        .ok_or(Error::OperandViewMismatch)?;
    stripped_views.remove(selector_position);
    Ok((code_offset, stripped_views, abi_effects, selector_position))
}

pub fn verify_dynamic_call_effects(
    physical: &ValidatedPhysicalRegisterModel,
    baseline: &MachineEncodedEffects,
    selector_position: usize,
    abi_effects: &MachineEncodedEffects,
) -> Result<(), Error> {
    if selector_position != baseline.external_operand_reads.len() {
        return Err(Error::OperandViewMismatch);
    }
    let expected = selected_instructions::calls::dynamic::encoded_effects(
        baseline,
        physical.model().architecture,
    )
    .ok_or(Error::EffectMismatch)?;
    if abi_effects != &expected {
        return Err(Error::EffectMismatch);
    }
    Ok(())
}

/// Validates a `SaveFloatingControl` or `RestoreFloatingControl` boundary slot
/// request and returns `(is_restore, byte_offset)`.
pub fn floating_control_request(
    physical: &ValidatedPhysicalRegisterModel,
    canonical_identity: PhysicalRegisterModelIdentity,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    max_displacement: i64,
) -> Option<(bool, u32)> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let semantic = match kind {
        SelectedInstructionKind::SaveFloatingControl { slot }
            if matches!(
                slot.expand(),
                selected_instructions::LocalStorageSlotId::Boundary { .. }
            ) =>
        {
            selected_instructions::MachineSemanticKind::SaveFloatingControl
        }
        SelectedInstructionKind::RestoreFloatingControl { slot }
            if matches!(
                slot.expand(),
                selected_instructions::LocalStorageSlotId::Boundary { .. }
            ) =>
        {
            selected_instructions::MachineSemanticKind::RestoreFloatingControl
        }
        _ => return None,
    };
    if physical.identity() != canonical_identity
        || !operands.is_empty()
        || alternative
            != (MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            })
        || !(0..=max_displacement).contains(&displacement)
        || displacement % 8 != 0
    {
        return None;
    }
    let offset = u32::try_from(displacement).ok()?;
    Some((
        semantic == selected_instructions::MachineSemanticKind::RestoreFloatingControl,
        offset,
    ))
}
