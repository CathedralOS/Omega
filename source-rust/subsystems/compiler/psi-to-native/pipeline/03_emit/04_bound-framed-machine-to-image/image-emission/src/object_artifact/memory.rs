//! Read-only statistics for the root publication. Compiler-private bodies
//! have independent machine namespaces and are excluded.
use super::ObjectArtifact;
use selected_instructions::MachineEncodedMemoryEffect;
use semantic_vocabulary::MachineId;
use target_aarch64::memory_inspection::Transfers;

pub struct FunctionMemory {
    pub machine: MachineId,
    pub frame_bytes: u64,
    pub largest_slot_bytes: u32,
    /// Stack live at each internal call, excluding the callee's own demand.
    pub calls: Vec<(MachineId, u32)>,
    pub local_slots: usize,
    pub copies: usize,
    pub clears: usize,
    pub temporary_sites: usize,
    pub blocks: Vec<BlockMemory>,
}

pub struct BlockMemory {
    pub block: u32,
    pub function_offset: u64,
    pub operations: Vec<semantic_vocabulary::OperationId>,
    pub edges: Vec<semantic_vocabulary::EdgeId>,
    pub transfers: Transfers,
}

impl ObjectArtifact {
    /// Compose admitted frames using the same call graph as publication.
    pub fn entry_stack_demand(
        &self,
    ) -> Result<crate::StackDemand, super::stack_demand::ObjectStackError> {
        crate::derive_stack_demand(self, self.entry())
    }

    /// Count selected bulk operations separately from the instruction widths
    /// that implement them. None means no width decoder for this architecture.
    pub fn memory_statistics(&self) -> Option<Vec<FunctionMemory>> {
        let section = self.publication().text();
        if section.target.architecture != target::Architecture::Aarch64 {
            return None;
        }
        let body = self.publication().body().code();
        let mut sites: Vec<_> = self
            .semantic_code_attribution()
            .iter()
            .filter(|row| row.attribution.byte_count != 0)
            .collect();
        let key =
            |row: &&super::ObjectCodeAttribution| (row.machine, row.attribution.code_offset as u64);
        sites.sort_unstable_by_key(key);
        let mut rows = Vec::with_capacity(section.functions.len());
        for function in &section.functions {
            let mut blocks = Vec::new();
            for block in &function.blocks {
                let start = usize::try_from(block.section_offset).ok()?;
                let end = start.checked_add(usize::try_from(block.byte_count).ok()?)?;
                let transfers = Transfers::inspect(section.bytes.get(start..end)?)?;
                if transfers != Transfers::default() {
                    // Attribution offsets are local to the function even
                    // when private bodies change its final image offset.
                    let lo = (function.machine, block.function_offset);
                    let hi = (
                        function.machine,
                        block.function_offset.checked_add(block.byte_count)?,
                    );
                    let mut operations = Vec::new();
                    let mut edges = Vec::new();
                    for row in &sites[sites.partition_point(|r| key(r) < lo)
                        ..sites.partition_point(|r| key(r) < hi)]
                    {
                        match row.attribution.site {
                            machine_code::SemanticCodeSite::Operation(id) => operations.push(id),
                            machine_code::SemanticCodeSite::Edge(id) => edges.push(id),
                        }
                    }
                    blocks.push(BlockMemory {
                        operations,
                        edges,
                        block: block.block.0,
                        function_offset: block.function_offset,
                        transfers,
                    });
                }
            }
            rows.push(FunctionMemory {
                machine: function.machine,
                frame_bytes: 0,
                local_slots: 0,
                largest_slot_bytes: 0,
                calls: Vec::new(),
                copies: 0,
                clears: 0,
                temporary_sites: 0,
                blocks,
            });
        }
        rows.sort_unstable_by_key(|row| row.machine.get());
        let index = |rows: &[FunctionMemory], machine: MachineId| {
            rows.binary_search_by_key(&machine.get(), |row| row.machine.get())
                .ok()
        };
        for frame in &body.frame.functions {
            let i = index(&rows, frame.machine)?;
            rows[i].frame_bytes = frame.frame_size_bytes;
            rows[i].largest_slot_bytes = frame
                .local_storage_slots
                .iter()
                .map(|s| s.size_bytes)
                .max()
                .unwrap_or(0);
            rows[i].local_slots = frame.local_storage_slots.len();
        }
        for f in &self.physical_facts().stack.functions {
            let i = index(&rows, f.machine)?;
            rows[i]
                .calls
                .extend(f.calls.iter().map(|c| (c.target, c.caller_live_bytes)));
        }
        for effect in body.instruction_effects.iter() {
            let Some(encoded) = effect.effects() else {
                continue;
            };
            let i = index(&rows, effect.machine)?;
            match encoded.memory {
                MachineEncodedMemoryEffect::CopyBytesV1 { .. } => rows[i].copies += 1,
                MachineEncodedMemoryEffect::ZeroBytesV1 { .. } => rows[i].clears += 1,
                MachineEncodedMemoryEffect::TemporaryStackStorageV1 { .. } => {
                    rows[i].temporary_sites += 1
                }
                _ => {}
            }
        }
        Some(rows)
    }
}
