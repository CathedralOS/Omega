// Support module for `object_artifact`: exposes read-only AArch64 bulk-memory
// and frame-slot statistics over the root publication's placed functions.

//! Read-only statistics for the root publication. Compiler-private bodies
//! have independent machine namespaces and are excluded.
use super::ObjectArtifact;
use selected_instructions::MachineEncodedMemoryEffect;
use semantic_vocabulary::MachineId;
use target_aarch64::memory_inspection::Transfers;

pub struct FunctionMemory {
    pub machine: MachineId,
    pub frame_bytes: u64, // Total frame size planned by Stage 09 for this machine.
    pub largest_slot_bytes: u32, // Max single local storage slot size (0 when no local slots).
    /// Stack live at each internal call, excluding the callee's own demand.
    pub calls: Vec<(MachineId, u32)>,
    pub local_slots: usize,
    pub copies: usize,            // Selected `CopyBytesV1` bulk-copy operations.
    pub clears: usize,            // Selected `ZeroBytesV1` bulk-clear operations.
    pub temporary_sites: usize,   // Selected `TemporaryStackStorageV1` sites.
    pub blocks: Vec<BlockMemory>, // Only blocks with non-zero decoded AArch64 memory transfers.
}

pub struct BlockMemory {
    pub block: u32,
    pub function_offset: u64, // Byte offset of this block relative to its function's start.
    pub operations: Vec<semantic_vocabulary::OperationId>,
    pub edges: Vec<semantic_vocabulary::EdgeId>,
    pub transfers: Transfers, // Decoded AArch64 load/store transfer counts by width.
}

impl ObjectArtifact {
    /// Count selected bulk operations separately from the instruction widths
    /// that implement them. None means no width decoder for this architecture.
    pub fn memory_statistics(&self) -> Option<Vec<FunctionMemory>> {
        let section = self.publication().text();
        if section.target.architecture != target::Architecture::Aarch64 {
            return None;
        }
        let body = self.publication().body().code();
        let sites = AttributionSites::new(self.semantic_code_attribution());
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
                    let range_start = (function.machine, block.function_offset);
                    let range_end = (
                        function.machine,
                        block.function_offset.checked_add(block.byte_count)?,
                    );
                    let mut operations = Vec::new();
                    let mut edges = Vec::new();
                    sites.for_each_in_range(range_start, range_end, |row| {
                        match row.attribution.site {
                            machine_code::SemanticCodeSite::Operation(id) => operations.push(id),
                            machine_code::SemanticCodeSite::Edge(id) => edges.push(id),
                        }
                    });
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
        if !rows.is_sorted_by_key(|row| row.machine.get()) {
            rows.sort_unstable_by_key(|row| row.machine.get());
        }
        for frame in &body.frame.functions {
            let row_index = find_function_memory_index(&rows, frame.machine)?;
            rows[row_index].frame_bytes = frame.frame_size_bytes;
            rows[row_index].largest_slot_bytes = frame
                .local_storage_slots
                .iter()
                .map(|slot| slot.size_bytes)
                .max()
                .unwrap_or(0);
            rows[row_index].local_slots = frame.local_storage_slots.len();
        }
        for stack_function in &self.physical_facts().stack.functions {
            let row_index = find_function_memory_index(&rows, stack_function.machine)?;
            rows[row_index].calls.extend(
                stack_function
                    .calls
                    .iter()
                    .map(|call| (call.target, call.caller_live_bytes)),
            );
        }
        let mut cached_machine: Option<(MachineId, usize)> = None;
        for effect in body.instruction_effects.iter() {
            let Some(encoded) = effect.effects() else {
                continue;
            };
            let row_index = match cached_machine {
                Some((machine, index)) if machine == effect.machine => index,
                _ => {
                    let index = find_function_memory_index(&rows, effect.machine)?;
                    cached_machine = Some((effect.machine, index));
                    index
                }
            };
            match encoded.memory {
                MachineEncodedMemoryEffect::CopyBytesV1 { .. } => rows[row_index].copies += 1,
                MachineEncodedMemoryEffect::ZeroBytesV1 { .. } => rows[row_index].clears += 1,
                MachineEncodedMemoryEffect::TemporaryStackStorageV1 { .. } => {
                    rows[row_index].temporary_sites += 1
                }
                MachineEncodedMemoryEffect::NoneV1
                | MachineEncodedMemoryEffect::ReadActivationStackV1 { .. }
                | MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 { .. }
                | MachineEncodedMemoryEffect::ReadPointerV1 { .. }
                | MachineEncodedMemoryEffect::WriteFrameStorageV1 { .. }
                | MachineEncodedMemoryEffect::ReadIndexedPointerV1 { .. }
                | MachineEncodedMemoryEffect::HostedWriteByteV1 { .. }
                | MachineEncodedMemoryEffect::WritePointerV1 { .. }
                | MachineEncodedMemoryEffect::PackedBinary16BytesV1 { .. }
                | MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 { .. }
                | MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 { .. }
                | MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 { .. }
                | MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 { .. }
                | MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 { .. }
                | MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 { .. }
                | MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 { .. }
                | MachineEncodedMemoryEffect::PackedTernary16BytesV1 { .. }
                | MachineEncodedMemoryEffect::ReadFrameStorageV1 { .. }
                | MachineEncodedMemoryEffect::AtomicPointerV1 { .. }
                | MachineEncodedMemoryEffect::ScanByteSequenceV1 { .. }
                | MachineEncodedMemoryEffect::CompareByteSequencesV1 { .. }
                | MachineEncodedMemoryEffect::ReadEncodedScalarV1 { .. }
                | MachineEncodedMemoryEffect::WriteEncodedScalarV1 { .. }
                | MachineEncodedMemoryEffect::AtomicFenceV1
                | MachineEncodedMemoryEffect::ReadTableFieldV1 { .. }
                | MachineEncodedMemoryEffect::PrivateCallbackMaterializationV1
                | MachineEncodedMemoryEffect::WriteFixedPointerV1 { .. }
                | MachineEncodedMemoryEffect::TaskRegisterActivationV1 { .. }
                | MachineEncodedMemoryEffect::SegmentDescriptorReloadV1 { .. }
                | MachineEncodedMemoryEffect::WriteIndexedPointerV1 { .. }
                | MachineEncodedMemoryEffect::InstalledInterruptCpuCheckV1 { .. }
                | MachineEncodedMemoryEffect::InstalledInterruptTaskCommitV1 { .. }
                | MachineEncodedMemoryEffect::InstalledInterruptTablePublicationV1 { .. }
                | MachineEncodedMemoryEffect::CatalogFenceV1 => {}
            }
        }
        Some(rows)
    }
}

fn attribution_key(row: &super::ObjectCodeAttribution) -> (MachineId, u64) {
    (row.machine, row.attribution.code_offset as u64)
}

enum AttributionSites<'a> {
    Direct(&'a [super::ObjectCodeAttribution]),
    Sorted(Vec<&'a super::ObjectCodeAttribution>),
}

impl<'a> AttributionSites<'a> {
    fn new(rows: &'a [super::ObjectCodeAttribution]) -> Self {
        if rows.is_sorted_by_key(attribution_key) {
            return Self::Direct(rows);
        }
        let mut sorted: Vec<_> = rows
            .iter()
            .filter(|row| row.attribution.byte_count != 0)
            .collect();
        sorted.sort_unstable_by_key(|row| attribution_key(row));
        Self::Sorted(sorted)
    }

    fn for_each_in_range(
        &self,
        range_start: (MachineId, u64),
        range_end: (MachineId, u64),
        mut visit: impl FnMut(&super::ObjectCodeAttribution),
    ) {
        match self {
            Self::Direct(rows) => {
                let start = rows.partition_point(|row| attribution_key(row) < range_start);
                let end =
                    start + rows[start..].partition_point(|row| attribution_key(row) < range_end);
                for row in &rows[start..end] {
                    if row.attribution.byte_count != 0 {
                        visit(row);
                    }
                }
            }
            Self::Sorted(rows) => {
                let start = rows.partition_point(|row| attribution_key(row) < range_start);
                let end =
                    start + rows[start..].partition_point(|row| attribution_key(row) < range_end);
                for row in &rows[start..end] {
                    visit(row);
                }
            }
        }
    }
}

// Fast path: probe the 1-based dense slot `(machine - 1)` directly before
// falling back to binary search on sparse `MachineId` tables.
fn find_function_memory_index(rows: &[FunctionMemory], machine: MachineId) -> Option<usize> {
    if let Some(slot) = usize::try_from(machine.get().saturating_sub(1)).ok()
        && rows.get(slot).is_some_and(|row| row.machine == machine)
    {
        return Some(slot);
    }
    rows.binary_search_by_key(&machine.get(), |row| row.machine.get())
        .ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use machine_code::{SemanticCodeAttribution, SemanticCodeSite};
    use semantic_vocabulary::OperationId;

    fn make_attr(
        machine: u64,
        offset: usize,
        byte_count: usize,
        op: u64,
    ) -> crate::ObjectCodeAttribution {
        crate::ObjectCodeAttribution {
            machine: MachineId::new(machine).unwrap(),
            attribution: SemanticCodeAttribution {
                operation_ordinal: 0,
                code_offset: offset,
                byte_count,
                site: SemanticCodeSite::Operation(OperationId::new(op).unwrap()),
            },
            text_offset: offset,
        }
    }

    fn make_function_memory(machine: u64) -> FunctionMemory {
        FunctionMemory {
            machine: MachineId::new(machine).unwrap(),
            frame_bytes: 0,
            largest_slot_bytes: 0,
            calls: Vec::new(),
            local_slots: 0,
            copies: 0,
            clears: 0,
            temporary_sites: 0,
            blocks: Vec::new(),
        }
    }

    #[test]
    fn attribution_sites_supports_direct_sorted_and_unsorted_range_queries() {
        let machine_1 = MachineId::new(1).unwrap();
        let machine_2 = MachineId::new(2).unwrap();
        let sorted = [
            make_attr(1, 0, 4, 10),
            make_attr(1, 4, 0, 11),
            make_attr(1, 8, 4, 12),
            make_attr(2, 0, 8, 20),
        ];
        let direct = AttributionSites::new(&sorted);
        assert!(matches!(direct, AttributionSites::Direct(_)));
        let mut ops = Vec::new();
        direct.for_each_in_range((machine_1, 0), (machine_1, 12), |row| {
            if let SemanticCodeSite::Operation(id) = row.attribution.site {
                ops.push(id.get());
            }
        });
        assert_eq!(ops, vec![10, 12]);

        let unsorted = [
            sorted[3].clone(),
            sorted[2].clone(),
            sorted[1].clone(),
            sorted[0].clone(),
        ];
        let indexed = AttributionSites::new(&unsorted);
        assert!(matches!(indexed, AttributionSites::Sorted(_)));
        let mut ops_unsorted = Vec::new();
        indexed.for_each_in_range((machine_1, 0), (machine_1, 12), |row| {
            if let SemanticCodeSite::Operation(id) = row.attribution.site {
                ops_unsorted.push(id.get());
            }
        });
        assert_eq!(ops_unsorted, vec![10, 12]);

        let mut ops_m2 = Vec::new();
        indexed.for_each_in_range((machine_2, 0), (machine_2, 4), |row| {
            if let SemanticCodeSite::Operation(id) = row.attribution.site {
                ops_m2.push(id.get());
            }
        });
        assert_eq!(ops_m2, vec![20]);
    }

    #[test]
    fn find_function_memory_index_handles_dense_and_sparse_sorted_rows() {
        let dense = [
            make_function_memory(1),
            make_function_memory(2),
            make_function_memory(3),
        ];
        assert_eq!(
            find_function_memory_index(&dense, MachineId::new(2).unwrap()),
            Some(1)
        );
        assert_eq!(
            find_function_memory_index(&dense, MachineId::new(4).unwrap()),
            None
        );

        let sparse = [
            make_function_memory(2),
            make_function_memory(5),
            make_function_memory(9),
        ];
        assert_eq!(
            find_function_memory_index(&sparse, MachineId::new(5).unwrap()),
            Some(1)
        );
        assert_eq!(
            find_function_memory_index(&sparse, MachineId::new(9).unwrap()),
            Some(2)
        );
        assert_eq!(
            find_function_memory_index(&sparse, MachineId::new(7).unwrap()),
            None
        );
    }
}
