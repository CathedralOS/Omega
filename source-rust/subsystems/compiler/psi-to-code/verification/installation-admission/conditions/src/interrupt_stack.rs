// Support module for installation-conditions: defines measured per-handler
// physical stack requirements, arrival stack demands, and fault-premise records.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstalledInterruptStackRequirement {
    pub installation_machine: semantic_vocabulary::MachineId,
    pub arrival: Option<InstalledArrivalStackDemand>, // Conditional composition for this installation; runtime guards check dedicated backing.
    pub fault_exclusion: Option<InstalledBodyFaultPremises>, // Conditional body result re-derived at final composition from the private body.
    pub psi: psi_program_identity::TerminalPsiIdentity,
    pub target: target::NativeTarget,
    pub operation: semantic_vocabulary::OperationId,
    pub placement_index: usize,
    pub entry: semantic_vocabulary::MachineId,
    pub entry_plan: runtime_abi::static_interrupts::InstalledInterruptEntryPlan,
    pub body_bytes: u64, // Checked-summed with `bridge_bytes` and `call_stack_bias`; overflow fails `own_bytes()`.
    pub bridge_bytes: u32,
    pub call_stack_bias: u32,
    pub alignment: u32, // Required non-zero power of two; validated by installation admission.
}

impl InstalledInterruptStackRequirement {
    #[inline]
    pub const fn required_bytes(&self) -> Option<u64> {
        let Some(own) = self.own_bytes() else {
            return None;
        };
        let bytes = match &self.arrival {
            Some(arrival) if arrival.domain_bytes > own => arrival.domain_bytes,
            _ => own,
        };
        Some(bytes)
    }

    #[inline]
    pub const fn own_bytes(&self) -> Option<u64> {
        let Some(sum) = self.body_bytes.checked_add(self.bridge_bytes as u64) else {
            return None;
        };
        sum.checked_add(self.call_stack_bias as u64)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstalledBodyFaultPremises {
    pub physical_program_identity: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstalledArrivalStackDemand {
    pub physical_entry: InstalledPhysicalStackRoot,
    pub root_reserve_bytes: u64,
    pub domain_bytes: u64,
    pub simultaneous_placements: Vec<usize>, // Sorted, unique, reciprocal placement indices of simultaneously live dedicated entries.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InstalledPhysicalStackRoot {
    pub semantic_entry: semantic_vocabulary::MachineId,
    pub adapter: semantic_vocabulary::MachineId,
}
