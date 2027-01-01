// Pure callable contract, selection descriptor, and operational-envelope
// catalog types shared across the Chi handoff boundary.

use arena::IdTable;
use semantic_vocabulary::{CallableContractId, MachineDescriptorId, MachineId};

use crate::Signature;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallableLifetimeInput {
    pub lane: u32,      // Zero-based index into `header.structural_parameters`.
    pub referent: bool, // True when the parameter's top-level reference itself feeds the result lifetime.
    pub stored: bool, // True when borrowed leaves stored inside the parameter's structural value feed the result lifetime.
}

#[derive(Debug, Clone, Default)]
pub struct CallableNamespace {
    /// Owned structural arguments sharing the result's single named lifetime.
    pub stored_result_sources: Vec<(CallableContractId, Vec<CallableLifetimeInput>)>,
    pub contracts: IdTable<CallableContractId, CallableContract>,
    pub descriptors: IdTable<MachineDescriptorId, MachineSelection>,
    descriptor_slots: Vec<Option<MachineDescriptorId>>, // Empty while `descriptors.len() <= DESCRIPTOR_INLINE_THRESHOLD`; otherwise power-of-two open-addressed index kept under 75% load.
    descriptor_machines: arena::IdSet<MachineId>, // Machines referenced by at least one descriptor.
    pub envelopes: IdTable<MachineId, Option<crate::publication::reach::SourceEnvelope>>, // Indexed by `MachineId`; padded with `None` on demand in `bind_machine_envelope`.
}

#[derive(Debug, Clone)]
pub struct CallableContract {
    pub identity: std::sync::Arc<str>,
    pub requirement: Option<std::sync::Arc<str>>,
    pub signature: Signature,
    pub requires_origins: Vec<Option<usize>>,
    pub envelope: crate::publication::reach::SourceEnvelope,
}

#[derive(Debug, Clone)]
pub struct MachineSelection {
    pub contract: CallableContractId,
    pub machine: MachineId,
    pub application: std::sync::Arc<str>,
    pub conformance: Option<std::sync::Arc<str>>,
    pub requirement: Option<std::sync::Arc<str>>,
}

// Small modules rarely exceed a handful of callable selections, so linear scanning avoids
// allocating `descriptor_slots` until the 17th unique selection.
const DESCRIPTOR_INLINE_THRESHOLD: usize = 16;

fn selection_hash(selection: &MachineSelection) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one((
        selection.contract,
        selection.machine,
        selection.application.as_ref(),
        selection.conformance.as_deref(),
        selection.requirement.as_deref(),
    )) as usize
}

fn selection_matches(left: &MachineSelection, right: &MachineSelection) -> bool {
    left.contract == right.contract
        && left.machine == right.machine
        && left.application == right.application
        && left.conformance == right.conformance
        && left.requirement == right.requirement
}

impl CallableNamespace {
    fn place_descriptor_slot(
        slots: &mut [Option<MachineDescriptorId>],
        key_hash: usize,
        descriptor: MachineDescriptorId,
    ) {
        let mask = slots.len() - 1;
        let mut slot_position = key_hash & mask;
        loop {
            if slots[slot_position].is_none() {
                slots[slot_position] = Some(descriptor);
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_descriptor_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity];
        for (descriptor, row) in self.descriptors.iter() {
            Self::place_descriptor_slot(&mut slots, selection_hash(row), descriptor);
        }
        self.descriptor_slots = slots;
    }

    pub fn has_descriptor_for_machine(&self, machine: MachineId) -> bool {
        self.descriptor_machines.contains(machine)
    }

    pub fn record_selection(&mut self, selection: MachineSelection) -> MachineDescriptorId {
        if self.descriptor_slots.is_empty() {
            if let Some((descriptor, _)) = self
                .descriptors
                .iter()
                .find(|(_, row)| selection_matches(row, &selection))
            {
                return descriptor;
            }
        } else {
            let mask = self.descriptor_slots.len() - 1;
            let mut slot_position = selection_hash(&selection) & mask;
            while let Some(descriptor) = self.descriptor_slots[slot_position] {
                if let Some(row) = self.descriptors.get(descriptor)
                    && selection_matches(row, &selection)
                {
                    return descriptor;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        let target_machine = selection.machine;
        let target_hash = selection_hash(&selection);
        let descriptor = self.descriptors.push(selection);
        self.descriptor_machines.insert(target_machine);
        let descriptor_count = self.descriptors.len();
        if descriptor_count <= DESCRIPTOR_INLINE_THRESHOLD {
            return descriptor;
        }
        if self.descriptor_slots.is_empty() {
            let capacity = descriptor_count
                .saturating_mul(2)
                .max(DESCRIPTOR_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_descriptor_slots(capacity);
        // Integer 75% load-factor check (`count * 4 >= capacity * 3`) avoids division and floats.
        } else if descriptor_count.saturating_mul(4)
            >= self.descriptor_slots.len().saturating_mul(3)
        {
            let capacity = self.descriptor_slots.len().saturating_mul(2);
            self.rebuild_descriptor_slots(capacity);
        } else {
            Self::place_descriptor_slot(&mut self.descriptor_slots, target_hash, descriptor);
        }
        descriptor
    }

    pub fn bind_machine_envelope(
        &mut self,
        machine: MachineId,
        envelope: crate::publication::reach::SourceEnvelope,
    ) -> Result<(), &'static str> {
        while self.envelopes.len() < machine.get() as usize {
            self.envelopes.push(None);
        }
        let retained = self
            .envelopes
            .get_mut(machine)
            .ok_or("named callable envelope lost its machine coordinate")?;
        match retained {
            Some(previous) if previous != &envelope => {
                Err("named callable changes its retained operational contract")
            }
            _ => {
                *retained = Some(envelope);
                Ok(())
            }
        }
    }
}
