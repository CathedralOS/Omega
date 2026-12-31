// Relocation-free object plans and fail-closed structural validation over dense text-section symbols, imports, and patch fields.

use crate::object_target_policy;
use machine_code::{
    PlacedNormalizedForeignCallResolution, SelectedFormNormalizedForeignCallFixupKind,
};
use optimization_core::OptimizationSelectionIdentity;
use semantic_vocabulary::{BoundaryMachineId, MachineId, WorkScheduleIdentity};
use target::NativeTarget;
use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ObjectLocalSymbolId(u64); // 1-based dense ordinal; 0 is rejected by `new`.

impl ObjectLocalSymbolId {
    pub const fn new(value: u64) -> Option<Self> {
        if value == 0 { None } else { Some(Self(value)) }
    }

    pub fn at(preceding: usize, index: usize) -> Option<Self> {
        u64::try_from(preceding)
            .ok()?
            .checked_add(u64::try_from(index).ok()?)?
            .checked_add(1)
            .and_then(Self::new)
    }

    pub const fn get(self) -> u64 {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocationFreeObjectSymbolPolicy {
    PrivateSemanticMachineSymbolsV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocationFreeObjectSymbolLinkage {
    ObjectLocalV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocationFreeObjectSymbolRole {
    SemanticEntryV1,
    PrivateFunctionV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocationFreeObjectRelocationRequirements {
    ProvenNoneForFullyResolvedInternalControlV1,
    UnresolvedNormalizedForeignImportFieldsV1,
    UnresolvedObjectSymbolFieldsV1,
}

#[derive(Debug, Clone, Eq)]
pub struct RelocationFreeObjectTextSection {
    pub name: std::sync::Arc<str>,
    pub alignment: u64,
    pub byte_count: u64,
    pub(crate) placement: std::sync::Arc<machine_code::RelocationFreeTextSectionPlacement>,
}

impl RelocationFreeObjectTextSection {
    pub fn new(
        name: impl Into<std::sync::Arc<str>>,
        alignment: u64,
        byte_count: u64,
        placement: std::sync::Arc<machine_code::RelocationFreeTextSectionPlacement>,
    ) -> Self {
        Self {
            name: name.into(),
            alignment,
            byte_count,
            placement,
        }
    }

    pub fn bytes(&self) -> &[u8] {
        &self.placement.bytes
    }
}

// Object equality compares the section's contents. Placement evidence is
// checked independently against its source when replay is requested.
impl PartialEq for RelocationFreeObjectTextSection {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.alignment == other.alignment
            && self.byte_count == other.byte_count
            && (std::sync::Arc::ptr_eq(&self.placement, &other.placement)
                || self.bytes() == other.bytes())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelocationFreeFunctionSymbol {
    pub symbol: ObjectLocalSymbolId,
    pub source_function_index: u64,
    pub machine: MachineId,
    pub name: std::sync::Arc<str>,
    pub section_offset: u64,
    pub byte_count: u64,
    pub linkage: RelocationFreeObjectSymbolLinkage,
    pub role: RelocationFreeObjectSymbolRole,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelocationFreeObjectNormalizedImport {
    pub symbol: ObjectLocalSymbolId,
    pub boundary: BoundaryMachineId,
    pub ordinal: u32,
    pub name: std::sync::Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelocationFreeObjectUnresolvedForeignCall {
    pub symbol: ObjectLocalSymbolId,
    pub resolution: PlacedNormalizedForeignCallResolution,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelocationFreeObjectPlan {
    pub psi: TerminalPsiIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub selected: selected_instructions::SelectedInstructionPlanHandle,
    pub selections: OptimizationSelectionIdentity,
    pub target: NativeTarget,
    pub text_section: RelocationFreeObjectTextSection,
    pub symbol_policy: RelocationFreeObjectSymbolPolicy,
    pub symbols: Vec<RelocationFreeFunctionSymbol>, // Dense, contiguous intervals covering `[0, text_section.byte_count)` with 1-based IDs.
    pub semantic_entry: MachineId,
    pub semantic_entry_symbol: ObjectLocalSymbolId, // Must match the single `SemanticEntryV1` row in `symbols`.
    pub normalized_imports: Vec<RelocationFreeObjectNormalizedImport>, // Strictly sorted by `(boundary, ordinal)`; IDs continue after `symbols.len()`.
    pub unresolved_normalized_foreign_calls: Vec<RelocationFreeObjectUnresolvedForeignCall>,
    pub unresolved_fixed_activation_calls: Vec<PlacedNormalizedForeignCallResolution>,
    pub unresolved_image_addresses: Vec<machine_code::PlacedImageAddress>,
    pub relocation_record_count: u64, // Must equal the exact count of unresolved patch fields required by `relocation_requirements`.
    pub relocation_requirements: RelocationFreeObjectRelocationRequirements,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelocationFreeObjectError {
    NonCanonicalTarget,
    WrongTextSectionName,
    WrongTextSectionAlignment,
    TextSectionLengthMismatch,
    EmptySymbolTable,
    NonCanonicalSymbolId,
    NonCanonicalSourceFunctionIndex,
    DuplicateMachine,
    DuplicateSymbolName,
    NonCanonicalSymbolName,
    ReservedProcessEntryName,
    SymbolIntervalOverflow,
    NonDenseSymbolInterval,
    SymbolOutsideTextSection,
    WrongSemanticEntryRole,
    MissingSemanticEntry,
    MultipleSemanticEntries,
    WrongSemanticEntrySymbol,
    RelocationsPresent,
    UnresolvedForeignCallsMissing,
    RelocationCountMismatch,
    InvalidFixedActivationField,
    NonCanonicalForeignImportId,
    NonCanonicalForeignImportOrder,
    NonCanonicalForeignImportName,
    UnknownForeignImportSymbol,
    ForeignImportCoordinateMismatch,
    UnusedForeignImport,
    ForeignFieldOutsideTextSection,
    ForeignFieldByteWidthMismatch,
    ImageAddressesMissing,
    ImageFieldOutsideTextSection,
    LengthOverflow,
}

pub fn canonical_private_machine_symbol_name(machine: MachineId) -> String {
    format!("__omega_terminal_machine_{}", machine.get())
}

pub fn canonical_normalized_foreign_import_symbol_name(
    boundary: BoundaryMachineId,
    ordinal: u32,
) -> String {
    format!(
        "__omega_terminal_normalized_foreign_import_{}_{}",
        boundary.get(),
        ordinal
    )
}

fn matches_decimal_u64(text: &str, value: u64) -> bool {
    let mut buffer = [0u8; 20];
    let mut remaining = value;
    let mut start = buffer.len();
    loop {
        start -= 1;
        buffer[start] = b'0' + (remaining % 10) as u8;
        remaining /= 10;
        if remaining == 0 {
            break;
        }
    }
    text.as_bytes() == &buffer[start..]
}

fn matches_canonical_private_machine_symbol_name(name: &str, machine: MachineId) -> bool {
    name.strip_prefix("__omega_terminal_machine_")
        .is_some_and(|rest| matches_decimal_u64(rest, machine.get()))
}

fn matches_canonical_normalized_foreign_import_symbol_name(
    name: &str,
    boundary: BoundaryMachineId,
    ordinal: u32,
) -> bool {
    name.strip_prefix("__omega_terminal_normalized_foreign_import_")
        .and_then(|rest| rest.split_once('_'))
        .is_some_and(|(boundary_text, ordinal_text)| {
            matches_decimal_u64(boundary_text, boundary.get())
                && matches_decimal_u64(ordinal_text, u64::from(ordinal))
        })
}

#[inline]
const fn foreign_field_byte_width(kind: SelectedFormNormalizedForeignCallFixupKind) -> u8 {
    match kind {
        SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1 => 4,
        SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1 => 4,
    }
}

pub fn validate_relocation_free_object(
    object: &RelocationFreeObjectPlan,
) -> Result<(), RelocationFreeObjectError> {
    let policy = object_target_policy(object.target);
    if object.target.pointer_size != 8 || object.target.pointer_alignment != 8 {
        return Err(RelocationFreeObjectError::NonCanonicalTarget);
    }
    if object.text_section.name.as_ref() != policy.text_section_name {
        return Err(RelocationFreeObjectError::WrongTextSectionName);
    }
    if object.text_section.alignment != policy.text_section_alignment {
        return Err(RelocationFreeObjectError::WrongTextSectionAlignment);
    }
    if u64::try_from(object.text_section.bytes().len())
        .map_err(|_| RelocationFreeObjectError::LengthOverflow)?
        != object.text_section.byte_count
    {
        return Err(RelocationFreeObjectError::TextSectionLengthMismatch);
    }
    if object.symbols.is_empty() {
        return Err(RelocationFreeObjectError::EmptySymbolTable);
    }
    match object.relocation_requirements {
        RelocationFreeObjectRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1 => {
            if object.relocation_record_count != 0
                || !object.normalized_imports.is_empty()
                || !object.unresolved_normalized_foreign_calls.is_empty()
                || !object.unresolved_fixed_activation_calls.is_empty()
                || !object.unresolved_image_addresses.is_empty()
            {
                return Err(RelocationFreeObjectError::RelocationsPresent);
            }
        }
        RelocationFreeObjectRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1 => {
            if object.unresolved_normalized_foreign_calls.is_empty()
                || object.normalized_imports.is_empty()
            {
                return Err(RelocationFreeObjectError::UnresolvedForeignCallsMissing);
            }
            if !object.unresolved_image_addresses.is_empty()
                || !object.unresolved_fixed_activation_calls.is_empty()
            {
                return Err(RelocationFreeObjectError::RelocationsPresent);
            }
            if object.relocation_record_count
                != u64::try_from(object.unresolved_normalized_foreign_calls.len())
                    .map_err(|_| RelocationFreeObjectError::LengthOverflow)?
            {
                return Err(RelocationFreeObjectError::RelocationCountMismatch);
            }
        }
        RelocationFreeObjectRelocationRequirements::UnresolvedObjectSymbolFieldsV1 => {
            if object.unresolved_image_addresses.is_empty()
                && object.unresolved_fixed_activation_calls.is_empty()
            {
                return Err(RelocationFreeObjectError::ImageAddressesMissing);
            }
            if object.unresolved_normalized_foreign_calls.is_empty()
                != object.normalized_imports.is_empty()
            {
                return Err(RelocationFreeObjectError::UnresolvedForeignCallsMissing);
            }
            if object.relocation_record_count
                != u64::try_from(
                    object.unresolved_normalized_foreign_calls.len()
                        + object.unresolved_image_addresses.len()
                        + object.unresolved_fixed_activation_calls.len(),
                )
                .map_err(|_| RelocationFreeObjectError::LengthOverflow)?
            {
                return Err(RelocationFreeObjectError::RelocationCountMismatch);
            }
            for fields in object
                .unresolved_image_addresses
                .iter()
                .map(|address| address.fields)
            {
                let last_field = match fields {
                    machine_code::ImageAddressFields::X86_64Relative32 { patch_offset } => {
                        patch_offset
                    }
                    machine_code::ImageAddressFields::Aarch64PageAddress {
                        page_patch_offset,
                        page_offset_patch_offset,
                    } => page_patch_offset.max(page_offset_patch_offset),
                };
                if last_field
                    .checked_add(4)
                    .is_none_or(|end| end > object.text_section.byte_count)
                {
                    return Err(RelocationFreeObjectError::ImageFieldOutsideTextSection);
                }
            }
        }
    }

    fn hash_machine_id(machine: MachineId) -> usize {
        let mut mixed = machine.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (mixed ^ (mixed >> 31)) as usize
    }

    fn hash_symbol_name(name: &str) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in name.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
        hash as usize
    }

    // Small-object fast path: keep <= 8 keys inline on the stack with linear
    // scan, and promote to an open-addressed 1-based bucket table (`0` = empty)
    // only when an object has more than 8 symbols or names.
    enum FlatUniqueSet<K: Copy + Eq> {
        Empty,
        Inline {
            len: usize,
            entries: [K; 8],
        },
        Heap {
            entries: Vec<K>,
            buckets: Vec<usize>,
        },
    }

    impl<K: Copy + Eq> FlatUniqueSet<K> {
        fn with_capacity(expected: usize) -> Self {
            if expected <= 8 {
                Self::Empty
            } else {
                Self::Heap {
                    entries: Vec::with_capacity(expected),
                    buckets: vec![0usize; (expected * 2).next_power_of_two()],
                }
            }
        }

        fn insert(&mut self, key: K, hash_of: impl Fn(K) -> usize) -> bool {
            match self {
                Self::Empty => {
                    *self = Self::Inline {
                        len: 1,
                        entries: [key; 8],
                    };
                    true
                }
                Self::Inline { len, entries } => {
                    if entries[..*len].contains(&key) {
                        return false;
                    }
                    if *len < entries.len() {
                        entries[*len] = key;
                        *len += 1;
                        return true;
                    }
                    let mut heap_entries = Vec::with_capacity(16);
                    heap_entries.extend_from_slice(&entries[..*len]);
                    heap_entries.push(key);
                    let mut buckets = vec![0usize; 32];
                    let mask = buckets.len() - 1;
                    for (entry_index, &entry_key) in heap_entries.iter().enumerate() {
                        let mut slot = hash_of(entry_key) & mask;
                        while buckets[slot] != 0 {
                            slot = (slot + 1) & mask;
                        }
                        buckets[slot] = entry_index + 1;
                    }
                    *self = Self::Heap {
                        entries: heap_entries,
                        buckets,
                    };
                    true
                }
                Self::Heap { entries, buckets } => {
                    if (entries.len() + 1) * 2 > buckets.len() {
                        let bucket_count = buckets.len() * 2;
                        let mask = bucket_count - 1;
                        let mut new_buckets = vec![0usize; bucket_count];
                        for (entry_index, &entry_key) in entries.iter().enumerate() {
                            let mut slot = hash_of(entry_key) & mask;
                            while new_buckets[slot] != 0 {
                                slot = (slot + 1) & mask;
                            }
                            new_buckets[slot] = entry_index + 1;
                        }
                        *buckets = new_buckets;
                    }
                    let mask = buckets.len() - 1;
                    let mut slot = hash_of(key) & mask;
                    loop {
                        let entry = buckets[slot];
                        if entry == 0 {
                            entries.push(key);
                            buckets[slot] = entries.len();
                            return true;
                        }
                        if entries[entry - 1] == key {
                            return false;
                        }
                        slot = (slot + 1) & mask;
                    }
                }
            }
        }
    }

    let mut machines = FlatUniqueSet::<MachineId>::with_capacity(object.symbols.len());
    let mut names = FlatUniqueSet::<&str>::with_capacity(
        object.symbols.len() + object.normalized_imports.len(),
    );
    let mut cursor = 0_u64;
    let mut entry_count = 0_u64;
    for (index, symbol) in object.symbols.iter().enumerate() {
        let ordinal = ObjectLocalSymbolId::at(0, index)
            .ok_or(RelocationFreeObjectError::LengthOverflow)?
            .get();
        if symbol.symbol.get() != ordinal {
            return Err(RelocationFreeObjectError::NonCanonicalSymbolId);
        }
        if symbol.source_function_index != ordinal - 1 {
            return Err(RelocationFreeObjectError::NonCanonicalSourceFunctionIndex);
        }
        if !machines.insert(symbol.machine, hash_machine_id) {
            return Err(RelocationFreeObjectError::DuplicateMachine);
        }
        if !names.insert(symbol.name.as_ref(), hash_symbol_name) {
            return Err(RelocationFreeObjectError::DuplicateSymbolName);
        }
        if !matches_canonical_private_machine_symbol_name(&symbol.name, symbol.machine) {
            return Err(RelocationFreeObjectError::NonCanonicalSymbolName);
        }
        if symbol.name.as_ref() == "main" || symbol.name.as_ref() == "_main" {
            return Err(RelocationFreeObjectError::ReservedProcessEntryName);
        }
        if symbol.section_offset != cursor {
            return Err(RelocationFreeObjectError::NonDenseSymbolInterval);
        }
        cursor = cursor
            .checked_add(symbol.byte_count)
            .ok_or(RelocationFreeObjectError::SymbolIntervalOverflow)?;
        if cursor > object.text_section.byte_count {
            return Err(RelocationFreeObjectError::SymbolOutsideTextSection);
        }
        let is_entry = symbol.machine == object.semantic_entry;
        if is_entry {
            entry_count = entry_count
                .checked_add(1)
                .ok_or(RelocationFreeObjectError::LengthOverflow)?;
        }
        let expected_role = if is_entry {
            RelocationFreeObjectSymbolRole::SemanticEntryV1
        } else {
            RelocationFreeObjectSymbolRole::PrivateFunctionV1
        };
        if symbol.role != expected_role {
            return Err(RelocationFreeObjectError::WrongSemanticEntryRole);
        }
        if is_entry && symbol.symbol != object.semantic_entry_symbol {
            return Err(RelocationFreeObjectError::WrongSemanticEntrySymbol);
        }
    }
    if cursor != object.text_section.byte_count {
        return Err(RelocationFreeObjectError::NonDenseSymbolInterval);
    }
    match entry_count {
        0 => return Err(RelocationFreeObjectError::MissingSemanticEntry),
        1 => {}
        _ => return Err(RelocationFreeObjectError::MultipleSemanticEntries),
    }

    let mut last_coordinate = None;
    for (index, import) in object.normalized_imports.iter().enumerate() {
        let expected = ObjectLocalSymbolId::at(object.symbols.len(), index)
            .ok_or(RelocationFreeObjectError::LengthOverflow)?;
        if import.symbol != expected {
            return Err(RelocationFreeObjectError::NonCanonicalForeignImportId);
        }
        let coordinate = (import.boundary.get(), import.ordinal);
        if let Some(last) = last_coordinate
            && coordinate <= last
        {
            return Err(RelocationFreeObjectError::NonCanonicalForeignImportOrder);
        }
        last_coordinate = Some(coordinate);
        if !matches_canonical_normalized_foreign_import_symbol_name(
            &import.name,
            import.boundary,
            import.ordinal,
        ) {
            return Err(RelocationFreeObjectError::NonCanonicalForeignImportName);
        }
        if !names.insert(import.name.as_ref(), hash_symbol_name) {
            return Err(RelocationFreeObjectError::DuplicateSymbolName);
        }
    }
    if !object.unresolved_fixed_activation_calls.is_empty() {
        let expected_fixed_kind = match object.target.architecture {
            target::Architecture::X86_64 => {
                SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1
            }
            target::Architecture::Aarch64 => {
                SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1
            }
            target::Architecture::Riscv64 | target::Architecture::Alpha | target::Architecture::Wasm32 | target::Architecture::Wasm64 => {
                return Err(RelocationFreeObjectError::InvalidFixedActivationField);
            }
        };
        for field in &object.unresolved_fixed_activation_calls {
            if field.state
                != machine_code::NormalizedForeignCallResolutionState::UnresolvedFixedActivationFieldV1
                || field.kind != expected_fixed_kind
                || field.field_byte_width != 4
                || field.addend != 0
                || !field.callback_materializations.is_empty()
                || field
                    .field_section_offset
                    .checked_add(4)
                    .is_none_or(|end| end > object.text_section.byte_count)
            {
                return Err(RelocationFreeObjectError::InvalidFixedActivationField);
            }
        }
    }
    let import_base = u64::try_from(object.symbols.len())
        .ok()
        .and_then(|count| count.checked_add(1));
    // Track whether every declared import is actually referenced: use a single
    // u64 bitset for <= 64 imports and only allocate a `Vec<bool>` beyond that.
    let mut used_inline: u64 = 0;
    let mut used_overflow = if object.normalized_imports.len() > 64 {
        vec![false; object.normalized_imports.len()]
    } else {
        Vec::new()
    };
    let mut used_count = 0usize;
    for field in &object.unresolved_normalized_foreign_calls {
        let Some(index) = import_base
            .and_then(|base| field.symbol.get().checked_sub(base))
            .and_then(|offset| usize::try_from(offset).ok())
            .filter(|&index| index < object.normalized_imports.len())
        else {
            return Err(RelocationFreeObjectError::UnknownForeignImportSymbol);
        };
        let import = &object.normalized_imports[index];
        if (import.boundary.get(), import.ordinal)
            != (field.resolution.boundary.get(), field.resolution.ordinal)
        {
            return Err(RelocationFreeObjectError::ForeignImportCoordinateMismatch);
        }
        if used_overflow.is_empty() {
            let bit = 1u64 << index;
            if (used_inline & bit) == 0 {
                used_inline |= bit;
                used_count += 1;
            }
        } else if !used_overflow[index] {
            used_overflow[index] = true;
            used_count += 1;
        }
        if field.resolution.field_byte_width != foreign_field_byte_width(field.resolution.kind) {
            return Err(RelocationFreeObjectError::ForeignFieldByteWidthMismatch);
        }
        let field_end = field
            .resolution
            .field_section_offset
            .checked_add(u64::from(field.resolution.field_byte_width))
            .ok_or(RelocationFreeObjectError::ForeignFieldOutsideTextSection)?;
        if field_end > object.text_section.byte_count {
            return Err(RelocationFreeObjectError::ForeignFieldOutsideTextSection);
        }
    }
    if used_count != object.normalized_imports.len() {
        return Err(RelocationFreeObjectError::UnusedForeignImport);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use machine_code::NormalizedForeignCallResolutionState;
    use selected_instructions::{SelectedBlockId, SelectedInstructionId};
    use semantic_vocabulary::OperationId;
    use terminal_psi::{SemanticFingerprint, VocabularyMarker};

    use super::{
        BoundaryMachineId, MachineId, NativeTarget, ObjectLocalSymbolId,
        OptimizationSelectionIdentity, PlacedNormalizedForeignCallResolution,
        RelocationFreeFunctionSymbol, RelocationFreeObjectError,
        RelocationFreeObjectNormalizedImport, RelocationFreeObjectPlan,
        RelocationFreeObjectRelocationRequirements, RelocationFreeObjectSymbolLinkage,
        RelocationFreeObjectSymbolPolicy, RelocationFreeObjectSymbolRole,
        RelocationFreeObjectTextSection, RelocationFreeObjectUnresolvedForeignCall,
        SelectedFormNormalizedForeignCallFixupKind, TerminalPsiIdentity, WorkScheduleIdentity,
        canonical_normalized_foreign_import_symbol_name, canonical_private_machine_symbol_name,
        validate_relocation_free_object,
    };

    use machine_code::{
        PlacedFunctionFragment, RelocationFreeTextSectionPlacement, TextSectionPlacementPolicy,
        TextSectionRelocationRequirements,
    };

    fn text_with_target(target: NativeTarget) -> RelocationFreeTextSectionPlacement {
        let machine = MachineId::new(7).unwrap();
        RelocationFreeTextSectionPlacement {
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([4; 32]),
            },
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            selected: selected_instructions::SelectedInstructionPlanHandle::of(
                &selected_instructions::test_support::placeholder_plan(5),
            ),
            target,
            semantic_entry: machine,
            semantic_entry_offset: 0,
            policy: TextSectionPlacementPolicy::DenseValidatedFragmentOrderNoPaddingV1,
            section_alignment: crate::object_target_policy(target).text_section_alignment,
            byte_count: 4,
            bytes: vec![0x20, 0, 0, 0xb5],
            functions: vec![PlacedFunctionFragment {
                source_function_index: 0,
                machine,
                section_offset: 0,
                byte_count: 4,
                blocks: vec![],
            }],
            resolved_internal_machine_calls: vec![],
            relocation_requirements:
                TextSectionRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1,
            unresolved_normalized_foreign_calls: vec![],
            unresolved_image_addresses: Vec::new(),
        }
    }

    fn plan() -> RelocationFreeObjectPlan {
        let machine = MachineId::new(7).unwrap();
        RelocationFreeObjectPlan {
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([4; 32]),
            },
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            selected: selected_instructions::SelectedInstructionPlanHandle::of(
                &selected_instructions::test_support::placeholder_plan(5),
            ),
            selections: OptimizationSelectionIdentity::from_bytes([6; 32]),
            target: NativeTarget::linux_arm64(),
            text_section: RelocationFreeObjectTextSection {
                name: ".text".into(),
                alignment: 4,
                byte_count: 4,
                placement: std::sync::Arc::new(text_with_target(NativeTarget::linux_arm64())),
            },
            symbol_policy:
                RelocationFreeObjectSymbolPolicy::PrivateSemanticMachineSymbolsV1,
            symbols: vec![RelocationFreeFunctionSymbol {
                symbol: ObjectLocalSymbolId::new(1).unwrap(),
                source_function_index: 0,
                machine,
                name: canonical_private_machine_symbol_name(machine).into(),
                section_offset: 0,
                byte_count: 4,
                linkage: RelocationFreeObjectSymbolLinkage::ObjectLocalV1,
                role: RelocationFreeObjectSymbolRole::SemanticEntryV1,
            }],
            semantic_entry: machine,
            semantic_entry_symbol: ObjectLocalSymbolId::new(1).unwrap(),
            normalized_imports: vec![],
            unresolved_normalized_foreign_calls: vec![],
            unresolved_fixed_activation_calls: vec![],
            unresolved_image_addresses: Vec::new(),
            relocation_record_count: 0,
            relocation_requirements:
                RelocationFreeObjectRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1,
        }
    }

    fn literal_plan() -> RelocationFreeObjectPlan {
        let mut object = plan();
        std::sync::Arc::make_mut(&mut object.text_section.placement).bytes =
            [0x9000_0000_u32, 0x9100_0000_u32]
                .iter()
                .flat_map(|word| word.to_le_bytes())
                .collect();
        object.text_section.byte_count = 8;
        object.symbols[0].byte_count = 8;
        object.unresolved_image_addresses = vec![machine_code::PlacedImageAddress {
            machine: object.semantic_entry,
            block: SelectedBlockId(0),
            instruction: SelectedInstructionId(0),
            reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                operation: semantic_vocabulary::OperationId::new(11).unwrap(),
                place: semantic_vocabulary::PlaceId::new(2).unwrap(),
            },
            operation: semantic_vocabulary::OperationId::new(11).unwrap(),
            instruction_function_offset: 0,
            instruction_section_offset: 0,
            instruction_byte_count: 8,
            fields: machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset: 0,
                page_offset_patch_offset: 4,
            },
        }];
        object.relocation_record_count = 1;
        object.relocation_requirements =
            RelocationFreeObjectRelocationRequirements::UnresolvedObjectSymbolFieldsV1;
        object
    }

    #[test]
    fn byte_literal_addresses_bind_their_requirement() {
        let object = literal_plan();
        let mut unrequired = object.clone();
        unrequired.relocation_requirements =
            RelocationFreeObjectRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1;
        unrequired.relocation_record_count = 0;
        assert_eq!(
            validate_relocation_free_object(&unrequired),
            Err(RelocationFreeObjectError::RelocationsPresent)
        );
        let mut missing = object.clone();
        missing.unresolved_image_addresses.clear();
        assert_eq!(
            validate_relocation_free_object(&missing),
            Err(RelocationFreeObjectError::ImageAddressesMissing)
        );
        let mut outside = object;
        outside.unresolved_image_addresses[0].fields =
            machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset: 4,
                page_offset_patch_offset: 8,
            };
        assert_eq!(
            validate_relocation_free_object(&outside),
            Err(RelocationFreeObjectError::ImageFieldOutsideTextSection)
        );
    }

    #[test]
    fn object_validation_rejects_process_name_relocation_and_interval_corruption() {
        let mut object = plan();
        object.symbols[0].name = "main".into();
        assert_eq!(
            validate_relocation_free_object(&object),
            Err(RelocationFreeObjectError::NonCanonicalSymbolName)
        );

        let mut object = plan();
        object.relocation_record_count = 1;
        assert_eq!(
            validate_relocation_free_object(&object),
            Err(RelocationFreeObjectError::RelocationsPresent)
        );

        let mut object = plan();
        object.symbols[0].section_offset = 1;
        assert_eq!(
            validate_relocation_free_object(&object),
            Err(RelocationFreeObjectError::NonDenseSymbolInterval)
        );

        let mut object = plan();
        object.target.pointer_size = 4;
        assert_eq!(
            validate_relocation_free_object(&object),
            Err(RelocationFreeObjectError::NonCanonicalTarget)
        );
    }

    #[test]
    fn two_function_object_keeps_dense_intervals_and_nonzero_entry() {
        let mut object = plan();
        let first_machine = MachineId::new(7).unwrap();
        let entry_machine = MachineId::new(8).unwrap();
        object.text_section.byte_count = 8;
        std::sync::Arc::make_mut(&mut object.text_section.placement)
            .bytes
            .extend_from_slice(&[0xc0, 0x03, 0x5f, 0xd6]);
        object.semantic_entry = entry_machine;
        object.semantic_entry_symbol = ObjectLocalSymbolId::new(2).unwrap();
        object.symbols = vec![
            RelocationFreeFunctionSymbol {
                symbol: ObjectLocalSymbolId::new(1).unwrap(),
                source_function_index: 0,
                machine: first_machine,
                name: canonical_private_machine_symbol_name(first_machine).into(),
                section_offset: 0,
                byte_count: 4,
                linkage: RelocationFreeObjectSymbolLinkage::ObjectLocalV1,
                role: RelocationFreeObjectSymbolRole::PrivateFunctionV1,
            },
            RelocationFreeFunctionSymbol {
                symbol: ObjectLocalSymbolId::new(2).unwrap(),
                source_function_index: 1,
                machine: entry_machine,
                name: canonical_private_machine_symbol_name(entry_machine).into(),
                section_offset: 4,
                byte_count: 4,
                linkage: RelocationFreeObjectSymbolLinkage::ObjectLocalV1,
                role: RelocationFreeObjectSymbolRole::SemanticEntryV1,
            },
        ];

        assert_eq!(
            object
                .symbols
                .iter()
                .map(|symbol| (symbol.symbol.get(), symbol.source_function_index))
                .collect::<Vec<_>>(),
            vec![(1, 0), (2, 1)]
        );
        assert_eq!(object.symbols[0].section_offset, 0);
        assert_eq!(object.symbols[1].section_offset, 4);
        assert_ne!(object.symbols[0].name, object.symbols[1].name);
        assert_eq!(object.semantic_entry_symbol, object.symbols[1].symbol);

        object.symbols.swap(0, 1);
        assert_eq!(
            validate_relocation_free_object(&object),
            Err(RelocationFreeObjectError::NonCanonicalSymbolId)
        );
    }

    #[test]
    fn foreign_import_plan_rejects_unsorted_unused_and_mismatched_rows() {
        let boundary = BoundaryMachineId::new(3).unwrap();
        let import = |ordinal: u32, id: u64| RelocationFreeObjectNormalizedImport {
            symbol: ObjectLocalSymbolId::new(id).unwrap(),
            boundary,
            ordinal,
            name: canonical_normalized_foreign_import_symbol_name(boundary, ordinal).into(),
        };
        let field = |symbol: u64, ordinal: u32, instruction: u32| {
            RelocationFreeObjectUnresolvedForeignCall {
                symbol: ObjectLocalSymbolId::new(symbol).unwrap(),
                resolution: PlacedNormalizedForeignCallResolution {
                    kind: SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
                    state: NormalizedForeignCallResolutionState::UnresolvedImportFieldV1,
                    caller: MachineId::new(7).unwrap(),
                    block: SelectedBlockId(0),
                    instruction: SelectedInstructionId(instruction),
                    invocation_site: OperationId::new(11).unwrap().into(),
                    boundary,
                    ordinal,
                    call_function_offset: 0,
                    call_section_offset: 0,
                    call_byte_count: 4,
                    opcode_function_offset: 0,
                    opcode_section_offset: 0,
                    field_function_offset: 0,
                    field_section_offset: 0,
                    next_instruction_function_offset: 4,
                    next_instruction_section_offset: 4,
                    field_byte_width: 4,
                    addend: 0,
                    callback_materializations: Vec::new(),
                },
            }
        };
        let mut object = plan();
        object.relocation_requirements =
            RelocationFreeObjectRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1;
        object.normalized_imports = vec![import(1, 2), import(2, 3)];
        object.unresolved_normalized_foreign_calls = vec![field(2, 1, 0), field(3, 2, 1)];
        object.relocation_record_count = 2;
        assert_eq!(validate_relocation_free_object(&object), Ok(()));

        let mut unordered = object.clone();
        unordered.normalized_imports = vec![import(2, 2), import(1, 3)];
        assert_eq!(
            validate_relocation_free_object(&unordered),
            Err(RelocationFreeObjectError::NonCanonicalForeignImportOrder)
        );

        let mut unused = object.clone();
        unused.normalized_imports.push(import(9, 4));
        assert_eq!(
            validate_relocation_free_object(&unused),
            Err(RelocationFreeObjectError::UnusedForeignImport)
        );

        let mut mismatched = object.clone();
        mismatched.unresolved_normalized_foreign_calls[1]
            .resolution
            .ordinal = 7;
        assert_eq!(
            validate_relocation_free_object(&mismatched),
            Err(RelocationFreeObjectError::ForeignImportCoordinateMismatch)
        );

        let mut unknown = object.clone();
        unknown.unresolved_normalized_foreign_calls[1].symbol =
            ObjectLocalSymbolId::new(1).unwrap();
        assert_eq!(
            validate_relocation_free_object(&unknown),
            Err(RelocationFreeObjectError::UnknownForeignImportSymbol)
        );

        let mut miscounted = object.clone();
        miscounted.relocation_record_count = 3;
        assert_eq!(
            validate_relocation_free_object(&miscounted),
            Err(RelocationFreeObjectError::RelocationCountMismatch)
        );
    }

    #[test]
    fn canonical_name_matchers_and_overflow_import_tracking_fail_closed() {
        let machine = MachineId::new(7).unwrap();
        let boundary = BoundaryMachineId::new(3).unwrap();
        assert!(super::matches_canonical_private_machine_symbol_name(
            "__omega_terminal_machine_7",
            machine,
        ));
        assert!(!super::matches_canonical_private_machine_symbol_name(
            "__omega_terminal_machine_07",
            machine,
        ));
        assert!(!super::matches_canonical_private_machine_symbol_name(
            "__omega_terminal_machine_7x",
            machine,
        ));
        assert!(
            super::matches_canonical_normalized_foreign_import_symbol_name(
                "__omega_terminal_normalized_foreign_import_3_0",
                boundary,
                0,
            )
        );
        assert!(
            !super::matches_canonical_normalized_foreign_import_symbol_name(
                "__omega_terminal_normalized_foreign_import_3_00",
                boundary,
                0,
            )
        );
        assert!(
            !super::matches_canonical_normalized_foreign_import_symbol_name(
                "__omega_terminal_normalized_foreign_import_3_0_1",
                boundary,
                0,
            )
        );

        // Exercise > 8 function symbols (FlatUniqueSet heap path) and > 64 imports (overflow tracking).
        let function_count = 10usize;
        let import_count = 70usize;
        let mut text = text_with_target(NativeTarget::linux_x64());
        text.byte_count = (function_count * 4) as u64;
        text.bytes = vec![0x90; function_count * 4];
        text.functions = (0..function_count)
            .map(|index| PlacedFunctionFragment {
                source_function_index: index as u64,
                machine: MachineId::new((index + 1) as u64).unwrap(),
                section_offset: (index * 4) as u64,
                byte_count: 4,
                blocks: Vec::new(),
            })
            .collect();
        text.semantic_entry = MachineId::new(1).unwrap();
        let text = std::sync::Arc::new(text);

        let symbols = (0..function_count)
            .map(|index| {
                let func_machine = MachineId::new((index + 1) as u64).unwrap();
                RelocationFreeFunctionSymbol {
                    symbol: ObjectLocalSymbolId::at(0, index).unwrap(),
                    source_function_index: index as u64,
                    machine: func_machine,
                    name: canonical_private_machine_symbol_name(func_machine).into(),
                    section_offset: (index * 4) as u64,
                    byte_count: 4,
                    linkage: RelocationFreeObjectSymbolLinkage::ObjectLocalV1,
                    role: if index == 0 {
                        RelocationFreeObjectSymbolRole::SemanticEntryV1
                    } else {
                        RelocationFreeObjectSymbolRole::PrivateFunctionV1
                    },
                }
            })
            .collect::<Vec<_>>();
        let normalized_imports = (0..import_count)
            .map(|index| RelocationFreeObjectNormalizedImport {
                symbol: ObjectLocalSymbolId::at(function_count, index).unwrap(),
                boundary,
                ordinal: index as u32,
                name: canonical_normalized_foreign_import_symbol_name(boundary, index as u32)
                    .into(),
            })
            .collect::<Vec<_>>();
        let unresolved_normalized_foreign_calls = (0..import_count)
            .map(|index| RelocationFreeObjectUnresolvedForeignCall {
                symbol: ObjectLocalSymbolId::at(function_count, index).unwrap(),
                resolution: PlacedNormalizedForeignCallResolution {
                    kind: SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
                    state: NormalizedForeignCallResolutionState::UnresolvedImportFieldV1,
                    caller: MachineId::new(1).unwrap(),
                    block: SelectedBlockId(0),
                    instruction: SelectedInstructionId(index as u32),
                    invocation_site: OperationId::new((index + 1) as u64).unwrap().into(),
                    boundary,
                    ordinal: index as u32,
                    call_function_offset: 0,
                    call_section_offset: 0,
                    call_byte_count: 4,
                    opcode_function_offset: 0,
                    opcode_section_offset: 0,
                    field_function_offset: 0,
                    field_section_offset: 0,
                    next_instruction_function_offset: 4,
                    next_instruction_section_offset: 4,
                    field_byte_width: 4,
                    addend: 0,
                    callback_materializations: Vec::new(),
                },
            })
            .collect::<Vec<_>>();

        let object = RelocationFreeObjectPlan {
            psi: text.psi,
            work_schedule: text.work_schedule,
            selected: text.selected.clone(),
            selections: OptimizationSelectionIdentity::from_bytes([9; 32]),
            target: text.target,
            text_section: RelocationFreeObjectTextSection::new(
                ".text".to_owned(),
                text.section_alignment,
                text.byte_count,
                std::sync::Arc::clone(&text),
            ),
            symbol_policy: RelocationFreeObjectSymbolPolicy::PrivateSemanticMachineSymbolsV1,
            symbols,
            semantic_entry: text.semantic_entry,
            semantic_entry_symbol: ObjectLocalSymbolId::new(1).unwrap(),
            normalized_imports,
            unresolved_normalized_foreign_calls,
            unresolved_fixed_activation_calls: Vec::new(),
            unresolved_image_addresses: Vec::new(),
            relocation_record_count: import_count as u64,
            relocation_requirements:
                RelocationFreeObjectRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1,
        };
        assert_eq!(validate_relocation_free_object(&object), Ok(()));

        let mut unused_tail = object.clone();
        unused_tail.unresolved_normalized_foreign_calls.pop();
        unused_tail.relocation_record_count -= 1;
        assert_eq!(
            validate_relocation_free_object(&unused_tail),
            Err(RelocationFreeObjectError::UnusedForeignImport)
        );

        let mut duplicate_machine = object;
        duplicate_machine.symbols[9].machine = MachineId::new(2).unwrap();
        duplicate_machine.symbols[9].name =
            canonical_private_machine_symbol_name(MachineId::new(2).unwrap()).into();
        assert_eq!(
            validate_relocation_free_object(&duplicate_machine),
            Err(RelocationFreeObjectError::DuplicateMachine)
        );
    }
}
