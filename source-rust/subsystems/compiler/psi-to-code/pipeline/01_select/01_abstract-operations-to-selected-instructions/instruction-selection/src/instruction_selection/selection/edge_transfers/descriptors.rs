// Plans and emits whole-value structural descriptor copies across control-flow
// edges, either directly when source and destination slots are disjoint or via
// temporary `EdgeSnapshot` local slots.

use super::emission::{Emission, provenance};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::edge_transfers::{invalid, stored_transport};
use crate::instruction_selection::selection::extent_copy;
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedInstructionKind, SelectedLocalStorageSlot,
    SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
    SelectedStructuralBinding, VirtualRegisterId,
};
use semantic_vocabulary::PlaceId;

pub(crate) struct Snapshot {
    pointer: VirtualRegisterId, // Address of the temporary `EdgeSnapshot` local slot holding the copied bytes.
    byte_size: u32,
    source_byte_offset: u32, // Original offset within the source place, preserved for memory-access lineage.
}

/// Flat open-addressed set of `(EdgeId, binding_index)` pairs avoiding O(N^2)
/// linear duplicate scans when materializing `EdgeSnapshot` local slots.
/// `EdgeId` is `NonZeroU64`, so `edge_raw == 0` marks an empty slot.
#[derive(Default)]
pub(crate) struct EdgeSnapshotSet {
    slots: Vec<(u64, u32)>,
    count: usize,
}

impl EdgeSnapshotSet {
    pub(crate) fn from_existing_slots(slots: &[SelectedLocalStorageSlot]) -> Self {
        let mut set = Self::default();
        for existing in slots {
            if let LocalStorageSlotId::EdgeSnapshot {
                edge,
                binding_index,
            } = existing.id
            {
                let _ = set.insert(edge, binding_index);
            }
        }
        set
    }

    #[inline]
    fn hash(edge_raw: u64, binding_index: u32) -> usize {
        let mixed = (edge_raw ^ (u64::from(binding_index).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
            .wrapping_mul(0x517c_c1b7_2722_0a95);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn grow(&mut self) {
        let new_len = (self.slots.len().saturating_mul(2)).max(16);
        let mask = new_len - 1;
        let mut new_slots = vec![(0u64, 0u32); new_len];
        for &(edge_raw, binding_index) in &self.slots {
            if edge_raw == 0 {
                continue;
            }
            let mut slot_index = Self::hash(edge_raw, binding_index) & mask;
            while new_slots[slot_index].0 != 0 {
                slot_index = (slot_index + 1) & mask;
            }
            new_slots[slot_index] = (edge_raw, binding_index);
        }
        self.slots = new_slots;
    }

    /// Returns `true` if inserted, `false` if already present.
    #[inline]
    pub(crate) fn insert(&mut self, edge: semantic_vocabulary::EdgeId, binding_index: u32) -> bool {
        if self.count.saturating_mul(2) >= self.slots.len() {
            self.grow();
        }
        let edge_raw = edge.get();
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash(edge_raw, binding_index) & mask;
        loop {
            let entry = self.slots[slot_index];
            if entry.0 == 0 {
                self.slots[slot_index] = (edge_raw, binding_index);
                self.count += 1;
                return true;
            }
            if entry.0 == edge_raw && entry.1 == binding_index {
                return false;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }
}

pub(crate) fn snapshot(
    emission: &mut Emission<'_>,
    slots: &mut Vec<SelectedLocalStorageSlot>,
    bindings: &[SelectedStructuralBinding],
    seen_edge_snapshots: &mut EdgeSnapshotSet,
) -> Result<Vec<Snapshot>, SelectedInstructionError> {
    let function = emission.function;
    let mut snapshots = Vec::new();
    for (binding_index, binding) in bindings.iter().enumerate() {
        let Some((argument, source_byte_offset, _, byte_size, alignment)) =
            stored_transport(binding.transport)
        else {
            continue;
        };
        let binding_index_u32 = u32::try_from(binding_index).map_err(|_| invalid(function))?;
        let slot = LocalStorageSlotId::EdgeSnapshot {
            edge: emission.edge,
            binding_index: binding_index_u32,
        };
        if !seen_edge_snapshots.insert(emission.edge, binding_index_u32) {
            return Err(invalid(function));
        }
        slots.push(SelectedLocalStorageSlot {
            id: slot,
            byte_size: byte_size.max(1), // Keep snapshot slots non-zero so frame layout assigns a valid address.
            alignment,
            reason: selected_instructions::StackSlotReason::EdgeTransferScratch(emission.edge),
        });
        let pointer = frame_address(emission, slot, binding.semantic.argument.place)?;
        copy(
            emission,
            CopyExtent {
                source: argument,
                source_offset: source_byte_offset,
                destination: pointer,
                byte_size,
                lineage_place: binding.semantic.argument.place,
                lineage_offset: source_byte_offset,
                read_binding: Some(binding),
                write_local: Some((binding.semantic.argument.place, slot)),
            },
        )?;
        snapshots.push(Snapshot {
            pointer,
            byte_size,
            source_byte_offset,
        });
    }
    Ok(snapshots)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ResolvedSourceSlot {
    Unseen,
    Parameter,
    Unique(LocalStorageSlotId),
    Ambiguous,
}

/// Dense `SelectedInstructionId -> ResolvedSourceSlot` table built once from
/// the immutable pre-bridge `memory_accesses` prefix so `plan_direct_stores`
/// resolves every binding in O(1) instead of rescanning all memory accesses.
pub(crate) struct AddressLocalIndex {
    slots: Vec<ResolvedSourceSlot>,
}

impl AddressLocalIndex {
    pub(crate) fn build(memory: &[SelectedMemoryAccess]) -> Self {
        let mut max_inst_id = 0usize;
        let mut any = false;
        for access in memory {
            if matches!(access.role, SelectedMemoryAccessRole::AddressLocal { .. }) {
                max_inst_id = max_inst_id.max(access.instruction.0 as usize);
                any = true;
            }
        }
        if !any {
            return Self { slots: Vec::new() };
        }
        let mut slots = vec![ResolvedSourceSlot::Unseen; max_inst_id + 1];
        for access in memory {
            let SelectedMemoryAccessRole::AddressLocal { slot } = access.role else {
                continue;
            };
            let entry = &mut slots[access.instruction.0 as usize];
            *entry = match *entry {
                ResolvedSourceSlot::Unseen => ResolvedSourceSlot::Unique(slot),
                ResolvedSourceSlot::Unique(_) | ResolvedSourceSlot::Ambiguous => {
                    ResolvedSourceSlot::Ambiguous
                }
                ResolvedSourceSlot::Parameter => ResolvedSourceSlot::Parameter,
            };
        }
        Self { slots }
    }

    #[inline]
    fn resolve(
        &self,
        instruction: selected_instructions::SelectedInstructionId,
    ) -> ResolvedSourceSlot {
        match self.slots.get(instruction.0 as usize).copied() {
            Some(slot) => slot,
            None => ResolvedSourceSlot::Ambiguous,
        }
    }
}

/// Result of verifying that stored structural bindings on an edge can be
/// copied directly without an intermediate snapshot slot, along with the
/// per-binding self-copy no-op mask (same slot, offset 0).
pub(crate) struct DirectDescriptorPlan {
    inline_self_noop_bits: u64, // Bitmask of zero-offset self-copies for binding indices 0..64.
    overflow_self_noop: Vec<bool>, // Overflow flags for binding indices >= 64.
}

impl DirectDescriptorPlan {
    fn is_self_noop(&self, binding_index: usize) -> bool {
        if binding_index < 64 {
            (self.inline_self_noop_bits & (1u64 << binding_index)) != 0
        } else {
            self.overflow_self_noop
                .get(binding_index - 64)
                .copied()
                .unwrap_or(false)
        }
    }

    fn mark_self_noop(&mut self, binding_index: usize) {
        if binding_index < 64 {
            self.inline_self_noop_bits |= 1u64 << binding_index;
        } else {
            let overflow_index = binding_index - 64;
            if overflow_index >= self.overflow_self_noop.len() {
                self.overflow_self_noop.resize(overflow_index + 1, false);
            }
            self.overflow_self_noop[overflow_index] = true;
        }
    }
}

#[derive(Clone, Copy)]
struct PendingBindingSlot {
    binding_index: usize,
    source_byte_offset: u32,
    destination: LocalStorageSlotId,
    resolved: ResolvedSourceSlot,
}

/// A parallel copy of descriptors needs the snapshot pass only when one
/// binding reads a slot another binding writes. When every source is a
/// known slot or parameter and no source is another binding's destination,
/// each descriptor is copied straight into its destination.
///
/// Resolves all binding source instructions in O(1) via `address_index`, and
/// records zero-offset self-copies so `store_direct_planned` avoids rescanning
/// `memory`.
pub(crate) fn plan_direct_stores_indexed(
    registers: &[selected_instructions::VirtualRegister],
    address_index: &AddressLocalIndex,
    bindings: &[SelectedStructuralBinding],
) -> Option<DirectDescriptorPlan> {
    // Avoid heap allocation on the common case of <= 8 whole-value structural
    // bindings per edge; spill to `overflow_entries` only if an edge exceeds that.
    const INLINE_CAP: usize = 8;
    let empty_entry = PendingBindingSlot {
        binding_index: 0,
        source_byte_offset: 0,
        destination: LocalStorageSlotId::WideScalar {
            value: semantic_vocabulary::ValueId::new(1).expect("non-zero placeholder"),
        },
        resolved: ResolvedSourceSlot::Unseen,
    };
    let mut inline_entries = [empty_entry; INLINE_CAP];
    let mut inline_len = 0usize;
    let mut overflow_entries: Vec<PendingBindingSlot> = Vec::new();

    for (binding_index, binding) in bindings.iter().enumerate() {
        let Some((argument, source_byte_offset, destination, _, _)) =
            stored_transport(binding.transport)
        else {
            continue;
        };
        let resolved = match registers.get(argument.0 as usize)?.origin {
            selected_instructions::VirtualRegisterOrigin::StructuralParameter { .. } => {
                ResolvedSourceSlot::Parameter
            }
            selected_instructions::VirtualRegisterOrigin::InstructionResult {
                instruction, ..
            }
            | selected_instructions::VirtualRegisterOrigin::AbiTransport { instruction, .. } => {
                address_index.resolve(instruction)
            }
            selected_instructions::VirtualRegisterOrigin::ActivationOwner
            | selected_instructions::VirtualRegisterOrigin::InstructionScratch { .. }
            | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. }
            | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. }
            | selected_instructions::VirtualRegisterOrigin::EntryParameter { .. }
            | selected_instructions::VirtualRegisterOrigin::BlockParameter { .. } => return None,
        };
        if matches!(
            resolved,
            ResolvedSourceSlot::Unseen | ResolvedSourceSlot::Ambiguous
        ) {
            return None;
        }
        let entry = PendingBindingSlot {
            binding_index,
            source_byte_offset,
            destination,
            resolved,
        };
        if overflow_entries.is_empty() && inline_len < INLINE_CAP {
            inline_entries[inline_len] = entry;
            inline_len += 1;
        } else {
            if overflow_entries.is_empty() {
                overflow_entries.reserve(bindings.len());
                overflow_entries.extend_from_slice(&inline_entries[..inline_len]);
            }
            overflow_entries.push(entry);
        }
    }

    let entries: &mut [PendingBindingSlot] = if overflow_entries.is_empty() {
        if inline_len == 0 {
            return None;
        }
        &mut inline_entries[..inline_len]
    } else {
        &mut overflow_entries[..]
    };

    for index in 0..entries.len() {
        let destination = entries[index].destination;
        for (other, entry) in entries.iter().enumerate() {
            if other != index && entry.resolved == ResolvedSourceSlot::Unique(destination) {
                return None;
            }
        }
    }

    let mut plan = DirectDescriptorPlan {
        inline_self_noop_bits: 0,
        overflow_self_noop: Vec::new(),
    };
    for entry in entries.iter() {
        if entry.source_byte_offset == 0
            && entry.resolved == ResolvedSourceSlot::Unique(entry.destination)
        {
            plan.mark_self_noop(entry.binding_index);
        }
    }
    Some(plan)
}

#[cfg(test)]
pub(crate) fn plan_direct_stores(
    registers: &[selected_instructions::VirtualRegister],
    memory: &[SelectedMemoryAccess],
    bindings: &[SelectedStructuralBinding],
) -> Option<DirectDescriptorPlan> {
    let address_index = AddressLocalIndex::build(memory);
    plan_direct_stores_indexed(registers, &address_index, bindings)
}

#[cfg(test)]
pub(crate) fn sources_are_disjoint(
    registers: &[selected_instructions::VirtualRegister],
    memory: &[SelectedMemoryAccess],
    bindings: &[SelectedStructuralBinding],
) -> bool {
    plan_direct_stores(registers, memory, bindings).is_some()
}

pub(crate) fn store_direct_planned(
    emission: &mut Emission<'_>,
    bindings: &[SelectedStructuralBinding],
    plan: &DirectDescriptorPlan,
) -> Result<(), SelectedInstructionError> {
    for (binding_index, binding) in bindings.iter().enumerate() {
        let Some((argument, source_byte_offset, destination, byte_size, _)) =
            stored_transport(binding.transport)
        else {
            continue;
        };
        // A descriptor passed back to the parameter it was read from
        // (a loop passing its view on unchanged) already holds its bytes.
        if plan.is_self_noop(binding_index) {
            continue;
        }
        let pointer = frame_address(emission, destination, binding.semantic.parameter)?;
        let address_instruction = emission
            .instructions
            .last()
            .ok_or_else(|| invalid(emission.function))?
            .id;
        emission.memory.push(SelectedMemoryAccess {
            instruction: address_instruction,
            origin: SelectedMemoryAccessOrigin::Edge(emission.edge),
            place: binding.semantic.parameter,
            byte_offset: 0,
            byte_count: byte_size,
            role: SelectedMemoryAccessRole::AddressLocal { slot: destination },
        });
        copy(
            emission,
            CopyExtent {
                source: argument,
                source_offset: source_byte_offset,
                destination: pointer,
                byte_size,
                lineage_place: binding.semantic.argument.place,
                lineage_offset: source_byte_offset,
                read_binding: Some(binding),
                write_local: Some((binding.semantic.parameter, destination)),
            },
        )?;
    }
    Ok(())
}

pub(crate) fn store(
    emission: &mut Emission<'_>,
    bindings: &[SelectedStructuralBinding],
    snapshots: &[Snapshot],
) -> Result<(), SelectedInstructionError> {
    let function = emission.function;
    let bindings = bindings
        .iter()
        .filter(|binding| stored_transport(binding.transport).is_some());
    if bindings.clone().count() != snapshots.len() {
        return Err(invalid(function));
    }
    for (binding, snapshot) in bindings.zip(snapshots) {
        let Some((_, _, destination, byte_size, _)) = stored_transport(binding.transport) else {
            return Err(invalid(function));
        };
        if snapshot.byte_size != byte_size {
            return Err(invalid(function));
        }
        let pointer = frame_address(emission, destination, binding.semantic.parameter)?;
        let address_instruction = emission
            .instructions
            .last()
            .ok_or_else(|| invalid(function))?
            .id;
        emission.memory.push(SelectedMemoryAccess {
            instruction: address_instruction,
            origin: SelectedMemoryAccessOrigin::Edge(emission.edge),
            place: binding.semantic.parameter,
            byte_offset: 0,
            byte_count: byte_size,
            role: SelectedMemoryAccessRole::AddressLocal { slot: destination },
        });
        copy(
            emission,
            CopyExtent {
                source: snapshot.pointer,
                source_offset: 0,
                destination: pointer,
                byte_size,
                lineage_place: binding.semantic.argument.place,
                lineage_offset: snapshot.source_byte_offset,
                read_binding: None,
                write_local: Some((binding.semantic.parameter, destination)),
            },
        )?;
    }
    Ok(())
}

struct CopyExtent<'binding> {
    source: VirtualRegisterId,
    source_offset: u32,
    destination: VirtualRegisterId,
    byte_size: u32,
    lineage_place: PlaceId, // Semantic place recorded on emitted load/offset virtual registers.
    lineage_offset: u32, // Byte offset within `lineage_place` corresponding to byte 0 of this copy.
    read_binding: Option<&'binding SelectedStructuralBinding>, // Some when copying from the original source (not a snapshot).
    write_local: Option<(PlaceId, LocalStorageSlotId)>, // Destination local slot to record on `WriteLocal` accesses.
}

fn frame_address(
    emission: &mut Emission<'_>,
    slot: LocalStorageSlotId,
    place: PlaceId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let function = emission.function;
    let key = emission
        .constraints
        .frame_address
        .ok_or_else(|| invalid(function))?;
    emission.emit(
        SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot).into(),
            byte_offset: 0,
        },
        key,
        &[],
        place,
        0,
        None,
    )
}

fn memory_pointer(
    emission: &mut Emission<'_>,
    pointer: VirtualRegisterId,
    place: PlaceId,
    byte_offset: u32,
    byte_size: u32,
) -> Result<(VirtualRegisterId, u32), SelectedInstructionError> {
    let function = emission.function;
    let admits = if matches!(byte_size, 16 | 32 | 64) {
        emission
            .environment
            .admits_packed_vector_displacement(byte_offset, byte_size)
    } else {
        emission
            .environment
            .admits_pointer_displacement(byte_offset, byte_size)
    };
    if admits {
        return Ok((pointer, byte_offset));
    }
    let key = emission
        .constraints
        .address_offset
        .ok_or_else(|| invalid(function))?;
    let output = emission.emit(
        SelectedInstructionKind::AddressOffset { byte_offset },
        key,
        &[pointer],
        place,
        byte_offset,
        None,
    )?;
    Ok((output, 0))
}

fn copy(emission: &mut Emission<'_>, extent: CopyExtent) -> Result<(), SelectedInstructionError> {
    let function = emission.function;
    if extent.byte_size > extent_copy::INLINE_MAX_BYTES {
        return bulk_copy(emission, extent);
    }
    let architecture = emission.environment.target().architecture;
    // A transfer can run outside any feature-probed block in the function.
    let use_zmm = extent.byte_size == 64
        && emission.allow_vector512_copy
        && extent_copy::allows_x86_vector512_copy(architecture, emission.x86_deployment_features);
    let use_ymm = !use_zmm
        && extent_copy::allows_x86_vector256_copy(architecture, emission.x86_deployment_features);
    let vector_bytes = if use_zmm { 64 } else { 32 };
    let vector_keys = (emission.allow_vector128_copy
        && extent.byte_size >= extent_copy::VECTOR128_MIN_BYTES
        && (use_zmm || use_ymm))
        .then(|| {
            let keys = emission.constraints;
            if use_zmm {
                Some((keys.packed_load_512?, keys.packed_store_512?))
            } else {
                Some((keys.packed_load_256?, keys.packed_store_256?))
            }
        })
        .flatten();
    let vector128_keys = (emission.allow_vector128_copy
        && extent.byte_size >= extent_copy::VECTOR128_MIN_BYTES
        && matches!(
            architecture,
            target::Architecture::Aarch64 | target::Architecture::X86_64
        ))
    .then(|| {
        Some((
            emission.constraints.packed_load_128?,
            emission.constraints.packed_store_128?,
        ))
    })
    .flatten();
    let max_width = if vector_keys.is_some() {
        vector_bytes
    } else if vector128_keys.is_some() {
        16
    } else {
        8
    };
    for (cursor, width) in extent_copy::chunks_with_max(extent.byte_size, max_width) {
        let byte_offset = extent
            .source_offset
            .checked_add(cursor)
            .ok_or_else(|| invalid(function))?;
        let (source, displacement) = memory_pointer(
            emission,
            extent.source,
            extent.lineage_place,
            byte_offset,
            u32::from(width),
        )?;
        let lineage_offset = extent
            .lineage_offset
            .checked_add(cursor)
            .ok_or_else(|| invalid(function))?;
        let value = if u32::from(width) == vector_bytes
            && let Some((load_key, _)) = vector_keys
        {
            let scalar_type = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    u16::from(width) * 8,
                )
                .map_err(|_| invalid(function))?,
            );
            emission.emit_typed(
                if use_zmm {
                    SelectedInstructionKind::PackedLoad512 {
                        byte_offset: displacement,
                    }
                } else {
                    SelectedInstructionKind::PackedLoad256 {
                        byte_offset: displacement,
                    }
                },
                load_key,
                &[source],
                extent.lineage_place,
                lineage_offset,
                scalar_type,
                None,
            )?
        } else if width == 16
            && let Some((load128_key, _)) = vector128_keys
        {
            let scalar_type = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    128,
                )
                .map_err(|_| invalid(function))?,
            );
            emission.emit_typed(
                SelectedInstructionKind::PackedLoad128 {
                    byte_offset: displacement,
                },
                load128_key,
                &[source],
                extent.lineage_place,
                lineage_offset,
                scalar_type,
                None,
            )?
        } else {
            let (kind, key) = load_transfer(emission.constraints, u32::from(width), displacement)
                .ok_or_else(|| invalid(function))?;
            emission.emit(
                kind,
                key.ok_or_else(|| invalid(function))?,
                &[source],
                extent.lineage_place,
                lineage_offset,
                None,
            )?
        };
        if let Some(binding) = extent.read_binding {
            let load = emission
                .instructions
                .last()
                .ok_or_else(|| invalid(function))?
                .id;
            emission.memory.extend(
                binding
                    .source_read_roles()
                    .map(|role| SelectedMemoryAccess {
                        instruction: load,
                        origin: SelectedMemoryAccessOrigin::Edge(emission.edge),
                        place: binding.semantic.argument.place,
                        byte_offset,
                        byte_count: u32::from(width),
                        role,
                    }),
            );
        }
        let (destination, displacement) = memory_pointer(
            emission,
            extent.destination,
            extent.lineage_place,
            cursor,
            u32::from(width),
        )?;
        let store = emission.instruction_id()?;
        let (store_kind, store_key) = if u32::from(width) == vector_bytes
            && let Some((_, store_key)) = vector_keys
        {
            (
                if use_zmm {
                    SelectedInstructionKind::PackedStore512 {
                        byte_offset: displacement,
                    }
                } else {
                    SelectedInstructionKind::PackedStore256 {
                        byte_offset: displacement,
                    }
                },
                store_key,
            )
        } else if width == 16
            && let Some((_, store128_key)) = vector128_keys
        {
            (
                SelectedInstructionKind::PackedStore128 {
                    byte_offset: displacement,
                },
                store128_key,
            )
        } else {
            (
                SelectedInstructionKind::Store {
                    byte_offset: displacement,
                    byte_size: width,
                },
                emission
                    .constraints
                    .store
                    .ok_or_else(|| invalid(function))?,
            )
        };
        emission.instructions.push(
            crate::instruction_selection::selection::constraints::instruction(
                store,
                store_kind,
                store_key,
                &[destination, value],
                provenance(emission.edge),
                emission.catalog,
            )?,
        );
        if let Some((place, slot)) = extent.write_local {
            emission.memory.push(SelectedMemoryAccess {
                instruction: store,
                origin: SelectedMemoryAccessOrigin::Edge(emission.edge),
                place,
                byte_offset: cursor,
                byte_count: u32::from(width),
                role: SelectedMemoryAccessRole::WriteLocal { slot },
            });
        }
    }
    Ok(())
}

fn bulk_copy(
    emission: &mut Emission<'_>,
    extent: CopyExtent,
) -> Result<(), SelectedInstructionError> {
    let function = emission.function;
    let last_byte = extent
        .byte_size
        .checked_sub(1)
        .ok_or_else(|| invalid(function))?;
    extent
        .source_offset
        .checked_add(last_byte)
        .ok_or_else(|| invalid(function))?;
    extent
        .lineage_offset
        .checked_add(last_byte)
        .ok_or_else(|| invalid(function))?;
    let source = if extent.source_offset == 0 {
        extent.source
    } else {
        emission.emit(
            SelectedInstructionKind::AddressOffset {
                byte_offset: extent.source_offset,
            },
            emission
                .constraints
                .address_offset
                .ok_or_else(|| invalid(function))?,
            &[extent.source],
            extent.lineage_place,
            extent.lineage_offset,
            None,
        )?
    };
    let count = emission.emit(
        SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::unsigned(extent.byte_size.into()),
        },
        emission.constraints.materialize_i64,
        &[],
        extent.lineage_place,
        extent.lineage_offset,
        None,
    )?;
    let instruction = emission.instruction_id()?;
    let key = emission
        .constraints
        .copy_bytes
        .ok_or_else(|| invalid(function))?;
    let operands = extent_copy::bulk_operands(
        instruction,
        [source, extent.destination, count],
        key,
        emission.catalog,
        emission.registers,
    )?;
    emission.instructions.push(
        crate::instruction_selection::selection::constraints::instruction(
            instruction,
            SelectedInstructionKind::CopyBytes,
            key,
            &operands,
            provenance(emission.edge),
            emission.catalog,
        )?,
    );
    if let Some(binding) = extent.read_binding {
        emission.memory.extend(
            binding
                .source_read_roles()
                .map(|role| SelectedMemoryAccess {
                    instruction,
                    origin: SelectedMemoryAccessOrigin::Edge(emission.edge),
                    place: binding.semantic.argument.place,
                    byte_offset: extent.source_offset,
                    byte_count: extent.byte_size,
                    role,
                }),
        );
    }
    if let Some((place, slot)) = extent.write_local {
        emission.memory.push(SelectedMemoryAccess {
            instruction,
            origin: SelectedMemoryAccessOrigin::Edge(emission.edge),
            place,
            byte_offset: 0,
            byte_count: extent.byte_size,
            role: SelectedMemoryAccessRole::WriteLocal { slot },
        });
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests;
