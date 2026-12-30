// Integer intervals and scoped order relations for selected virtual registers.

use std::sync::Arc;

pub use super::value_order::SelectedValueOrder;
pub use operation_evidence::value_ranges::{ValueOrder, ValueRange};

use crate::{SelectedBlockId, SelectedFunction, VirtualRegisterId};

/// Dense-ID interval and relational facts for one `SelectedFunction`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedValueRanges {
    /// Strictly sorted unique `(VirtualRegisterId, ValueRange)` pairs for
    /// single-definition virtual registers.
    pub register_ranges: Arc<[(VirtualRegisterId, ValueRange)]>,
    /// Shared block index. Construct with interval offsets starting at zero,
    /// then attach relations with `set_order`. Use `block_count` for its domain.
    pub block_offsets: Arc<[u32]>,
    /// Per-block guard refinements, sorted by unique virtual register ID.
    pub block_entries: Arc<[(VirtualRegisterId, ValueRange)]>,
}

// Only needed for out-of-order declarations. Partition by the highest
// differing bit of the u32 keys. Each entry is visited at most 32 times,
// independent of the register domain size, with no domain-sized allocation.
fn order_permuted_ranges(entries: &mut [(VirtualRegisterId, ValueRange)]) {
    let Some(&(first, _)) = entries.first() else {
        return;
    };
    let differences = entries
        .iter()
        .fold(0, |bits, (register, _)| bits | (register.0 ^ first.0));
    if differences == 0 {
        return;
    }
    let mask = 1u32 << (31 - differences.leading_zeros());
    let mut split = 0;
    for index in 0..entries.len() {
        let (register, _) = entries[index];
        if register.0 & mask == 0 {
            entries.swap(split, index);
            split += 1;
        }
    }
    let (low, high) = entries.split_at_mut(split);
    order_permuted_ranges(low);
    order_permuted_ranges(high);
}

impl SelectedValueRanges {
    /// Apply an injective compaction map to both global and block-local facts.
    /// Removed registers and definitions whose meaning changed map to None.
    pub fn remap_registers(
        &mut self,
        map: impl Fn(VirtualRegisterId) -> Option<VirtualRegisterId>,
    ) {
        let remap = |entries: &[(VirtualRegisterId, ValueRange)],
                     output: &mut Vec<(VirtualRegisterId, ValueRange)>| {
            let start = output.len();
            output.extend(
                entries
                    .iter()
                    .filter_map(|&(register, range)| Some((map(register)?, range))),
            );
            // Dense compaction preserves order. An unsorted declaration table
            // can permute IDs, in which case restore order within this row.
            let row = &mut output[start..];
            if !row.is_sorted_by_key(|entry| entry.0) {
                order_permuted_ranges(row);
            }
            debug_assert!(row.windows(2).all(|pair| pair[0].0 < pair[1].0));
        };
        let changed =
            |&(register, _): &(VirtualRegisterId, ValueRange)| map(register) != Some(register);
        if self.register_ranges.iter().any(changed) {
            let all_survive = self
                .register_ranges
                .iter()
                .all(|&(register, _)| map(register).is_some());
            if all_survive && let Some(slice) = Arc::get_mut(&mut self.register_ranges) {
                for (register, _) in slice.iter_mut() {
                    *register = map(*register).expect("checked all register ranges survive");
                }
                if !slice.is_sorted_by_key(|entry| entry.0) {
                    order_permuted_ranges(slice);
                }
                debug_assert!(slice.windows(2).all(|pair| pair[0].0 < pair[1].0));
            } else {
                let mut registers = Vec::with_capacity(self.register_ranges.len());
                remap(&self.register_ranges, &mut registers);
                self.register_ranges = registers.into();
            }
        }
        let remap_intervals = self.block_entries.iter().any(changed);
        let has_orders = self.orders().next().is_some();
        let remap_orders = has_orders
            && self
                .orders()
                .any(|(_, left, right, _)| map(left) != Some(left) || map(right) != Some(right));
        if !remap_intervals && !remap_orders {
            return;
        }
        if remap_intervals
            && !has_orders
            && self
                .block_entries
                .iter()
                .all(|&(register, _)| map(register).is_some())
            && Arc::strong_count(&self.block_entries) == 1
            && Arc::weak_count(&self.block_entries) == 0
        {
            let offsets = self.block_offsets.clone();
            let interval_count = offsets
                .iter()
                .position(|&value| value == u32::MAX)
                .unwrap_or(offsets.len());
            if let Some(entries) = Arc::get_mut(&mut self.block_entries) {
                for window in offsets[..interval_count].windows(2) {
                    let row = &mut entries[window[0] as usize..window[1] as usize];
                    for (register, _) in row.iter_mut() {
                        *register = map(*register).expect("checked all block ranges survive");
                    }
                    if !row.is_sorted_by_key(|entry| entry.0) {
                        order_permuted_ranges(row);
                    }
                    debug_assert!(row.windows(2).all(|pair| pair[0].0 < pair[1].0));
                }
                return;
            }
        }
        let order = SelectedValueOrder::from_entries(self.orders().filter_map(
            |(block, left, right, relation)| Some((block, map(left)?, map(right)?, relation)),
        ));
        if remap_intervals {
            let mut entries = Vec::with_capacity(self.block_entries.len());
            let mut offsets = Vec::with_capacity(self.interval_offsets().len());
            offsets.push(0);
            for window in self.interval_offsets().windows(2) {
                remap(
                    &self.block_entries[window[0] as usize..window[1] as usize],
                    &mut entries,
                );
                offsets.push(entries.len() as u32);
            }
            self.block_entries = entries.into();
            self.block_offsets = order.index(&offsets);
        } else {
            self.set_order(order);
        }
    }

    /// Rebuild CSR rows in destination order. Both callbacks take pre-rewrite
    /// IDs. A new block has no incoming proof, even if its number was reused.
    pub fn remap_blocks(
        &mut self,
        new_block_count: usize,
        map: impl Fn(SelectedBlockId) -> Option<SelectedBlockId>,
        widened: impl Fn(SelectedBlockId) -> bool,
    ) {
        let Some(old_count) = self.block_count() else {
            return;
        };
        // The common append-only case can share the entire entry table.
        if new_block_count >= old_count
            && (0..old_count).all(|index| {
                let old = SelectedBlockId(index as u32);
                map(old) == Some(old) && !widened(old)
            })
        {
            if new_block_count != old_count {
                let mut offsets = self.interval_offsets().to_vec();
                offsets.resize(new_block_count + 1, self.block_entries.len() as u32);
                self.block_offsets =
                    SelectedValueOrder::from_entries(self.orders()).index(&offsets);
            }
            return;
        }
        let mut rows = vec![&[][..]; new_block_count];
        for (index, offsets) in self.interval_offsets().windows(2).enumerate() {
            if offsets[0] == offsets[1] {
                continue;
            }
            let old = SelectedBlockId(index as u32);
            if let Some(new) = map(old)
                && !widened(old)
            {
                rows[new.0 as usize] = self.block_refinements(old);
            }
        }
        let mut offsets = Vec::with_capacity(new_block_count + 1);
        let mut entries = Vec::with_capacity(self.block_entries.len());
        offsets.push(0);
        for row in rows {
            entries.extend_from_slice(row);
            offsets.push(entries.len() as u32);
        }
        let order = SelectedValueOrder::from_entries(self.orders().filter_map(
            |(block, left, right, relation)| {
                let destination = map(block)?;
                (!widened(block)).then_some((destination, left, right, relation))
            },
        ));
        self.block_offsets = order.index(&offsets);
        self.block_entries = entries.into();
    }

    pub fn is_empty(&self) -> bool {
        self.register_ranges.is_empty() && self.block_entries.is_empty() && !self.has_orders()
    }

    pub fn register_range(&self, register: VirtualRegisterId) -> Option<ValueRange> {
        let index = register.0 as usize;
        if let Some(&(candidate, range)) = self.register_ranges.get(index)
            && candidate == register
        {
            return Some(range);
        }
        self.register_ranges
            .binary_search_by_key(&register, |(candidate, _)| *candidate)
            .ok()
            .map(|position| self.register_ranges[position].1)
    }

    pub fn block_refinements(&self, block: SelectedBlockId) -> &[(VirtualRegisterId, ValueRange)] {
        let block_index = block.0 as usize;
        let offsets = self.interval_offsets();
        let Some(&start) = offsets.get(block_index) else {
            return &[];
        };
        let Some(&end) = offsets.get(block_index + 1) else {
            return &[];
        };
        let start_index = start as usize;
        let end_index = end as usize;
        if start_index <= end_index && end_index <= self.block_entries.len() {
            &self.block_entries[start_index..end_index]
        } else {
            &[]
        }
    }

    pub fn range_at_block(
        &self,
        register: VirtualRegisterId,
        block: SelectedBlockId,
    ) -> Option<ValueRange> {
        let base_range = self.register_range(register);
        let block_slice = self.block_refinements(block);
        let refinement = block_slice
            .binary_search_by_key(&register, |(candidate, _)| *candidate)
            .ok()
            .map(|position| block_slice[position].1);
        // If a branch refinement is disjoint from the base range (dead branch),
        // fall back to `base` rather than returning an empty/inverted interval.
        match (base_range, refinement) {
            (Some(base), Some(refined)) => base.intersect(refined).or(Some(base)),
            (Some(base), None) => Some(base),
            (None, Some(refined)) => Some(refined),
            (None, None) => None,
        }
    }

    /// Verifies internal ordering, uniqueness, closed-interval validity, and
    /// CSR offset integrity independent of later control-flow mutations.
    pub fn verify_invariants(&self) -> Result<(), &'static str> {
        verify_sorted_register_ranges(&self.register_ranges)?;
        if self.block_offsets.is_empty() {
            if !self.block_entries.is_empty() {
                return Err("selected value range block entries present without CSR offsets");
            }
            return Ok(());
        }
        self.verify_orders()?;
        let offsets = self.interval_offsets();
        if offsets.first() != Some(&0) {
            return Err("selected value range CSR offsets must start at zero");
        }
        let expected_end = u32::try_from(self.block_entries.len())
            .map_err(|_| "selected value range block entry count exceeds u32")?;
        if *offsets.last().unwrap_or(&0) != expected_end {
            return Err("selected value range CSR terminal offset disagrees with entry length");
        }
        for window in offsets.windows(2) {
            let start = window[0] as usize;
            let end = window[1] as usize;
            if start > end || end > self.block_entries.len() {
                return Err("selected value range CSR offsets are non-monotonic or out of bounds");
            }
            verify_sorted_register_ranges(&self.block_entries[start..end])?;
        }
        Ok(())
    }

    /// Verifies structural invariants plus exact register and block bounds
    /// against `function` at Stage-05 selection exit.
    pub fn verify_for_function(&self, function: &SelectedFunction) -> Result<(), &'static str> {
        self.verify_invariants()?;
        let declared = DeclaredRegisterLookup::new(
            function,
            self.register_ranges.len() + self.block_entries.len() + self.order_operand_count(),
        );
        for &(register, _) in self.register_ranges.iter() {
            if !declared.contains(register) {
                return Err("selected value range references undeclared virtual register");
            }
        }
        if !self.block_offsets.is_empty() {
            if !function
                .blocks
                .iter()
                .enumerate()
                .all(|(position, block)| block.id.0 as usize == position)
            {
                return Err("selected value range CSR block offsets require dense block IDs");
            }
            if self.block_count() != Some(function.blocks.len()) {
                return Err(
                    "selected value range CSR offset length differs from function block count",
                );
            }
        }
        for (_, left, right, _) in self.orders() {
            if !declared.contains(left) || !declared.contains(right) {
                return Err("selected order references undeclared virtual register");
            }
        }
        for &(register, _) in self.block_entries.iter() {
            if !declared.contains(register) {
                return Err(
                    "selected value range block entry references undeclared virtual register",
                );
            }
        }
        Ok(())
    }
}

impl SelectedValueRanges {
    /// The loop vectorizer appends guards, vector bodies and scalar tails.
    /// Existing blocks keep their IDs. Writebacks into scalar induction and
    /// reduction registers create extra definitions, while the original scalar
    /// test (including any bound materialization) merely moves to the tail.
    pub fn after_loop_vectorization(
        &mut self,
        function: &SelectedFunction,
        original_blocks: usize,
    ) {
        if function.blocks.len() == original_blocks {
            return;
        }
        let mut redefined = vec![false; function.virtual_registers.len()];
        let mut widened = vec![false; original_blocks];
        for block in function.blocks.iter().skip(original_blocks) {
            let terminator = crate::terminator_instruction(&block.terminator);
            for instruction in block.instructions.iter().chain(std::iter::once(terminator)) {
                for register in instruction.vreg_defs() {
                    if !matches!(
                        function.virtual_register(register).map(|row| row.origin),
                        Some(crate::VirtualRegisterOrigin::InstructionResult {
                            instruction: original, ..
                        }) if original == instruction.id
                    ) {
                        redefined[register.0 as usize] = true;
                    }
                }
            }
            if !self.block_entries.is_empty() || self.has_orders() {
                for edge in crate::terminator_successors(&block.terminator) {
                    if let Some(target) = widened.get_mut(edge.block.0 as usize) {
                        *target = true;
                    }
                }
            }
        }
        self.remap_registers(|register| (!redefined[register.0 as usize]).then_some(register));
        self.remap_blocks(function.blocks.len(), Some, |block| {
            widened[block.0 as usize]
        });
    }
}

impl crate::SelectedProgramContracts {
    pub fn shared_selected_value_ranges(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<Arc<SelectedValueRanges>> {
        let entries = self.all_selected_value_ranges();
        let index = entries
            .binary_search_by_key(&machine, |entry| entry.0)
            .ok()?;
        Some(Arc::clone(&entries[index].1))
    }
}

enum DeclaredRegisterLookup<'a> {
    Dense(usize),
    SortedRegisters(&'a [crate::VirtualRegister]),
    SortedIds(Vec<VirtualRegisterId>),
    Linear(&'a [crate::VirtualRegister]),
}

impl<'a> DeclaredRegisterLookup<'a> {
    // Pick the cheapest membership strategy for the function's register table:
    // O(1) bounds check when dense, zero-alloc binary search when already sorted,
    // a sorted ID scratch buffer only when both table and query count are large,
    // and linear scan otherwise.
    fn new(function: &'a SelectedFunction, query_count: usize) -> Self {
        let registers = function.virtual_registers.as_slice();
        if function.ids_are_positions() {
            return Self::Dense(registers.len());
        }
        if registers.windows(2).all(|pair| pair[0].id < pair[1].id) {
            return Self::SortedRegisters(registers);
        }
        if registers.len() > 16 && query_count > 8 {
            let mut ids: Vec<VirtualRegisterId> = registers.iter().map(|reg| reg.id).collect();
            ids.sort_unstable();
            return Self::SortedIds(ids);
        }
        Self::Linear(registers)
    }

    #[inline]
    fn contains(&self, register: VirtualRegisterId) -> bool {
        match self {
            Self::Dense(count) => (register.0 as usize) < *count,
            Self::SortedRegisters(registers) => registers
                .binary_search_by_key(&register, |declared| declared.id)
                .is_ok(),
            Self::SortedIds(ids) => ids.binary_search(&register).is_ok(),
            Self::Linear(registers) => registers.iter().any(|declared| declared.id == register),
        }
    }
}

fn verify_sorted_register_ranges(
    entries: &[(VirtualRegisterId, ValueRange)],
) -> Result<(), &'static str> {
    let mut previous: Option<VirtualRegisterId> = None;
    let mut not_strictly_sorted = false;
    for &(register, range) in entries {
        if range.min > range.max {
            return Err("selected value range has inverted interval bounds");
        }
        if previous.is_some_and(|prior| prior >= register) {
            not_strictly_sorted = true;
        }
        previous = Some(register);
    }
    if not_strictly_sorted {
        return Err("selected value ranges are not strictly sorted by virtual register ID");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionPlan, SelectedInstructionProvenance, SelectedProgramContracts,
        SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
        verify_selected_function_value_ranges, verify_selected_plan_invariants,
        verify_selected_plan_invariants_delta,
    };
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
        WorkScheduleIdentity,
    };
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    fn sample_function_with_two_registers() -> SelectedFunction {
        let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let terminator = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: RegisterConstraintKey::instruction(1),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: terminator,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_type,
                        class: RegisterClassId(0),
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_type,
                        class: RegisterClassId(0),
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(2).unwrap(),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![block]),
        }
    }

    #[test]
    fn selected_value_ranges_lookup_and_invariants_accept_valid_and_reject_corrupt_tables() {
        let function = sample_function_with_two_registers();
        let valid = SelectedValueRanges {
            register_ranges: Arc::from([
                (VirtualRegisterId(0), ValueRange::new(0, 100).unwrap()),
                (VirtualRegisterId(1), ValueRange::new(10, 50).unwrap()),
            ]),
            block_offsets: Arc::from([0u32, 1u32]),
            block_entries: Arc::from([(VirtualRegisterId(0), ValueRange::new(0, 15).unwrap())]),
        };
        assert_eq!(
            valid.register_range(VirtualRegisterId(0)),
            Some(ValueRange::new(0, 100).unwrap())
        );
        assert_eq!(
            valid.range_at_block(VirtualRegisterId(0), SelectedBlockId(0)),
            Some(ValueRange::new(0, 15).unwrap())
        );
        assert_eq!(
            verify_selected_function_value_ranges(&function, &valid),
            Ok(())
        );

        let plan = SelectedInstructionPlan {
            contracts: Arc::new(
                SelectedProgramContracts::default()
                    .with_selected_value_ranges(vec![(function.machine, Arc::new(valid.clone()))]),
            ),
            psi: terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
            },
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            target: NativeTarget::linux_x64(),
            entry: function.machine,
            functions: vec![function.clone()].into(),
        };
        assert_eq!(verify_selected_plan_invariants(&plan), Ok(()));

        // Negative: unsorted register keys.
        let unsorted = SelectedValueRanges {
            register_ranges: Arc::from([
                (VirtualRegisterId(1), ValueRange::new(0, 10).unwrap()),
                (VirtualRegisterId(0), ValueRange::new(0, 10).unwrap()),
            ]),
            block_offsets: Arc::from([]),
            block_entries: Arc::from([]),
        };
        assert!(unsorted.verify_invariants().is_err());

        // Negative: inverted interval.
        let inverted = SelectedValueRanges {
            register_ranges: Arc::from([(VirtualRegisterId(0), ValueRange { min: 20, max: 10 })]),
            block_offsets: Arc::from([]),
            block_entries: Arc::from([]),
        };
        assert!(inverted.verify_invariants().is_err());

        // Negative: undeclared virtual register.
        let undeclared = SelectedValueRanges {
            register_ranges: Arc::from([(VirtualRegisterId(99), ValueRange::new(0, 10).unwrap())]),
            block_offsets: Arc::from([]),
            block_entries: Arc::from([]),
        };
        assert!(verify_selected_function_value_ranges(&function, &undeclared).is_err());

        // Negative: CSR offset length mismatches block count.
        let bad_block_count = SelectedValueRanges {
            register_ranges: Arc::from([]),
            block_offsets: Arc::from([0u32, 0u32, 1u32]),
            block_entries: Arc::from([(VirtualRegisterId(0), ValueRange::new(0, 5).unwrap())]),
        };
        assert!(verify_selected_function_value_ranges(&function, &bad_block_count).is_err());

        // Negative: non-dense block IDs rejected whenever CSR block_offsets are present.
        let mut non_dense_function = function.clone();
        non_dense_function.entry_block = SelectedBlockId(3);
        non_dense_function.blocks[0].id = SelectedBlockId(3);
        assert!(verify_selected_function_value_ranges(&non_dense_function, &valid).is_err());

        // Negative: plan and delta verifiers reject corrupted SelectedValueRanges.
        let corrupt_plan = SelectedInstructionPlan {
            contracts: Arc::new(
                SelectedProgramContracts::default()
                    .with_selected_value_ranges(vec![(function.machine, Arc::new(inverted))]),
            ),
            ..plan.clone()
        };
        assert!(verify_selected_plan_invariants(&corrupt_plan).is_err());
        assert!(verify_selected_plan_invariants_delta(&corrupt_plan, &plan).is_err());
    }

    #[test]
    fn verifies_and_queries_large_dense_sorted_sparse_and_unsorted_register_tables() {
        let base = sample_function_with_two_registers();
        let template_vreg = base.contracts.virtual_registers[0].clone();
        let template_block = base.blocks[0].clone();

        // Build an 80-register, 40-block dense function (> 64 registers, > 32 blocks).
        let mut dense = base.clone();
        let mut virtual_registers = Vec::with_capacity(80);
        for index in 0..80u32 {
            let mut reg = template_vreg.clone();
            reg.id = VirtualRegisterId(index);
            virtual_registers.push(reg);
        }
        let mut blocks = Vec::with_capacity(40);
        for index in 0..40u32 {
            let mut blk = template_block.clone();
            blk.id = SelectedBlockId(index);
            blocks.push(blk);
        }
        Arc::make_mut(&mut dense.contracts).virtual_registers = virtual_registers;
        dense.blocks = SelectedBlocks::from(blocks);

        let register_ranges: Vec<_> = (0..80u32)
            .map(|r| {
                (
                    VirtualRegisterId(r),
                    ValueRange::new(0, (r as i128 + 1) * 10).unwrap(),
                )
            })
            .collect();
        let mut block_offsets = Vec::with_capacity(41);
        let mut block_entries = Vec::with_capacity(80);
        for blk in 0..40u32 {
            block_offsets.push(block_entries.len() as u32);
            let r_lo = blk * 2;
            let r_hi = blk * 2 + 1;
            block_entries.push((VirtualRegisterId(r_lo), ValueRange::new(0, 5).unwrap()));
            block_entries.push((
                VirtualRegisterId(r_hi),
                ValueRange::new(1000, 2000).unwrap(),
            ));
        }
        block_offsets.push(block_entries.len() as u32);
        let dense_ranges = SelectedValueRanges {
            register_ranges: Arc::from(register_ranges),
            block_offsets: Arc::from(block_offsets),
            block_entries: Arc::from(block_entries),
        };
        assert_eq!(dense_ranges.verify_for_function(&dense), Ok(()));
        assert_eq!(
            dense_ranges.register_range(VirtualRegisterId(79)),
            Some(ValueRange::new(0, 800).unwrap())
        );
        assert_eq!(
            dense_ranges.range_at_block(VirtualRegisterId(78), SelectedBlockId(39)),
            Some(ValueRange::new(0, 5).unwrap())
        );
        // Disjoint refinement falls back to base range.
        assert_eq!(
            dense_ranges.range_at_block(VirtualRegisterId(79), SelectedBlockId(39)),
            Some(ValueRange::new(0, 800).unwrap())
        );

        // Sorted sparse non-dense virtual register IDs (2*i + 1) exercise SortedRegisters path.
        let mut sorted_sparse = dense.clone();
        for (i, reg) in Arc::make_mut(&mut sorted_sparse.contracts)
            .virtual_registers
            .iter_mut()
            .enumerate()
        {
            reg.id = VirtualRegisterId((i as u32) * 2 + 1);
        }
        let sparse_ranges = SelectedValueRanges {
            register_ranges: Arc::from(
                (0..80u32)
                    .map(|i| {
                        (
                            VirtualRegisterId(i * 2 + 1),
                            ValueRange::new(0, 100).unwrap(),
                        )
                    })
                    .collect::<Vec<_>>(),
            ),
            block_offsets: Arc::from([]),
            block_entries: Arc::from([]),
        };
        assert_eq!(sparse_ranges.verify_for_function(&sorted_sparse), Ok(()));
        assert_eq!(
            sparse_ranges.register_range(VirtualRegisterId(159)),
            Some(ValueRange::new(0, 100).unwrap())
        );
        assert_eq!(sparse_ranges.register_range(VirtualRegisterId(158)), None);

        // Unsorted sparse IDs (> 16 regs, > 8 queries) exercise SortedIds path.
        let mut unsorted_sparse = sorted_sparse.clone();
        Arc::make_mut(&mut unsorted_sparse.contracts)
            .virtual_registers
            .reverse();
        assert_eq!(sparse_ranges.verify_for_function(&unsorted_sparse), Ok(()));

        // Undeclared ID rejected on unsorted sparse table too.
        let bad_sparse = SelectedValueRanges {
            register_ranges: Arc::from([
                (VirtualRegisterId(1), ValueRange::new(0, 10).unwrap()),
                (VirtualRegisterId(2), ValueRange::new(0, 10).unwrap()),
            ]),
            block_offsets: Arc::from([]),
            block_entries: Arc::from([]),
        };
        assert!(bad_sparse.verify_for_function(&unsorted_sparse).is_err());

        // Single-pass error precedence: inverted bounds beat unsorted keys.
        let inverted_and_unsorted = SelectedValueRanges {
            register_ranges: Arc::from([
                (VirtualRegisterId(5), ValueRange::new(0, 10).unwrap()),
                (VirtualRegisterId(1), ValueRange { min: 9, max: 2 }),
            ]),
            block_offsets: Arc::from([]),
            block_entries: Arc::from([]),
        };
        assert_eq!(
            inverted_and_unsorted.verify_invariants(),
            Err("selected value range has inverted interval bounds")
        );
    }

    #[test]
    fn orders_share_interval_scopes_across_permutations_and_widening() {
        let first = VirtualRegisterId(0);
        let second = VirtualRegisterId(1);
        let entry = SelectedBlockId(0);
        let next = SelectedBlockId(1);
        let narrow = ValueRange::new(5, 9).unwrap();
        let mut ranges = SelectedValueRanges {
            register_ranges: [].into(),
            block_offsets: [0, 1, 1].into(),
            block_entries: [(first, narrow)].into(),
        };
        ranges.set_order(SelectedValueOrder::from_entries([
            (entry, first, second, ValueOrder::LESS_OR_EQUAL),
            (entry, second, first, ValueOrder::EQUAL.negated()),
            (next, second, first, ValueOrder::EQUAL.negated()),
        ]));
        ranges.verify_invariants().unwrap();
        assert_eq!(
            ranges.order_at_block(first, second, entry),
            Some(ValueOrder::LESS)
        );
        assert_eq!(
            ranges.order_at_block(first, second, next),
            Some(ValueOrder::EQUAL.negated())
        );
        ranges.remap_registers(|register| Some(VirtualRegisterId(1 - register.0)));
        ranges.remap_blocks(3, Some, |_| false);
        ranges.verify_invariants().unwrap();
        assert_eq!(
            ranges.order_at_block(second, first, entry),
            Some(ValueOrder::LESS)
        );
        assert_eq!(ranges.range_at_block(second, entry), Some(narrow));
        assert_eq!(
            ranges.order_at_block(first, second, SelectedBlockId(2)),
            None
        );
        ranges.remap_blocks(2, Some, |block| block == entry);
        assert_eq!(ranges.order_at_block(second, first, entry), None);
        assert_eq!(ranges.range_at_block(second, entry), None);
        assert_eq!(
            ranges.order_at_block(first, second, next),
            Some(ValueOrder::EQUAL.negated())
        );
        ranges.remap_blocks(2, Some, |block| block == next);
        assert!(ranges.is_empty());
    }

    #[test]
    fn malformed_unknown_and_contradictory_orders_cannot_license_folds() {
        let function = sample_function_with_two_registers();
        let first = VirtualRegisterId(0);
        let second = VirtualRegisterId(1);
        let block = SelectedBlockId(0);
        let mut ranges = SelectedValueRanges {
            register_ranges: [].into(),
            block_offsets: [0, 0].into(),
            block_entries: [].into(),
        };
        ranges.set_order(SelectedValueOrder::from_entries([
            (block, first, second, ValueOrder::LESS),
            (block, second, first, ValueOrder::LESS),
        ]));
        assert!(ranges.is_empty());
        ranges.set_order(SelectedValueOrder::from_entries([(
            block,
            first,
            VirtualRegisterId(2),
            ValueOrder::LESS,
        )]));
        assert!(ranges.verify_for_function(&function).is_err());
        ranges.set_order(SelectedValueOrder::from_entries([(
            block,
            first,
            second,
            ValueOrder::LESS,
        )]));
        ranges.verify_for_function(&function).unwrap();
        *Arc::make_mut(&mut ranges.block_offsets).last_mut().unwrap() = 7;
        assert!(ranges.verify_invariants().is_err());
        assert_eq!(ranges.order_at_block(first, second, block), None);
        ranges.block_offsets = [4, 9, 0, 0].into();
        assert!(ranges.verify_invariants().is_err());
        assert_eq!(ranges.order_at_block(first, second, block), None);
    }

    #[test]
    fn remapping_preserves_row_boundaries_and_permuted_register_order() {
        let first = VirtualRegisterId(0);
        let second = VirtualRegisterId(1);
        let base = ValueRange::new(0, 100).unwrap();
        let low = ValueRange::new(0, 10).unwrap();
        let high = ValueRange::new(90, 100).unwrap();
        let mut ranges = SelectedValueRanges {
            register_ranges: [(first, base), (second, high)].into(),
            block_offsets: [0, 1, 2, 4].into(),
            block_entries: [(first, low), (first, high), (first, low), (second, high)].into(),
        };
        ranges.remap_registers(|old| Some(VirtualRegisterId(1 - old.0)));
        ranges.remap_blocks(
            3,
            |old| match old.0 {
                2 => Some(SelectedBlockId(0)),
                1 => Some(SelectedBlockId(2)),
                _ => None,
            },
            |old| old.0 == 1,
        );
        ranges.verify_invariants().unwrap();
        assert_eq!(&*ranges.register_ranges, &[(first, high), (second, base)]);
        assert_eq!(&*ranges.block_entries, &[(first, high), (second, low)]);
        assert_eq!(&*ranges.block_offsets, &[0, 2, 2, 2]);
        ranges.remap_blocks(5, Some, |_| false);
        assert_eq!(&*ranges.block_offsets, &[0, 2, 2, 2, 2, 2]);
        assert_eq!(
            ranges.range_at_block(second, SelectedBlockId(4)),
            Some(base)
        );
    }

    #[test]
    fn vector_tail_retains_moved_definitions_and_forgets_writebacks_and_widened_edges() {
        use crate::{SelectedOperand, SelectedSuccessor, SelectedSuccessorRole};
        use register_model::RegisterOperandAccess;

        let mut function = sample_function_with_two_registers();
        let counter = VirtualRegisterId(0);
        let bound = VirtualRegisterId(1);
        let materialization = SelectedInstructionId(1);
        Arc::make_mut(&mut function.contracts).virtual_registers[1].origin =
            VirtualRegisterOrigin::InstructionResult {
                source_value: ValueId::new(2).unwrap(),
                instruction: materialization,
            };
        let mut exit = function.blocks[0].clone();
        exit.id = SelectedBlockId(1);
        let make_definition = |instruction, register| SelectedInstruction {
            id: instruction,
            kind: SelectedInstructionKind::MaterializeI64 {
                value: crate::SelectedInt64Immediate::unsigned(32),
            },
            operands: [SelectedOperand {
                operand: 0,
                virtual_register: register,
                access: RegisterOperandAccess::Def,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }]
            .into(),
            ..crate::terminator_instruction(&exit.terminator).clone()
        };
        let tail = SelectedBlock {
            id: SelectedBlockId(2),
            origin: exit.origin,
            instructions: vec![
                make_definition(SelectedInstructionId(2), counter),
                make_definition(materialization, bound),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Jump,
                    ..crate::terminator_instruction(&exit.terminator).clone()
                },
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    block: exit.id,
                    source_target: BlockId::new(1).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        function.blocks.push(exit);
        function.blocks.push(tail);
        let base = ValueRange::new(0, 63).unwrap();
        let narrow = ValueRange::new(16, 32).unwrap();
        let mut ranges = SelectedValueRanges {
            register_ranges: Arc::from([(counter, base), (bound, base)]),
            block_offsets: Arc::from([0, 2, 3]),
            block_entries: Arc::from([(counter, narrow), (bound, narrow), (bound, narrow)]),
        };

        ranges.after_loop_vectorization(&function, 2);
        assert_eq!(
            verify_selected_function_value_ranges(&function, &ranges),
            Ok(())
        );
        assert_eq!(&*ranges.block_offsets, &[0, 1, 1, 1]);
        assert_eq!(ranges.range_at_block(counter, SelectedBlockId(0)), None);
        assert_eq!(
            ranges.range_at_block(bound, SelectedBlockId(0)),
            Some(narrow)
        );
        assert_eq!(ranges.range_at_block(bound, SelectedBlockId(1)), Some(base));
        assert_eq!(ranges.range_at_block(bound, SelectedBlockId(2)), Some(base));
    }
}
