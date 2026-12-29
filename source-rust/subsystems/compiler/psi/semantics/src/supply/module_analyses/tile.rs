//! Local facts over a single immutable version of each machine. The slab is
//! worker-local and is dropped before publishing the summary. Masks use
//! physical block offsets, never block IDs.
use super::{
    ModuleAnalyses, ReusableModuleAnalyses, StructuralTypeIndex, TerminalMachine, TerminalModule,
};
use terminal_psi::machines::body_slab::{OpRow, OpTag, ResultFields, TermTag};

#[repr(align(64))]
pub struct MachineTileScratch {
    pub place_live_in: [u64; 64],
    pub place_live_out: [u64; 64],
    pub place_written: u64,
    pub place_borrowed: u64,
    pub place_consumed: u64,
    pub block_worklist: u64,
    pub has_dynamic_call: bool,
    pub has_sum_or_disp: bool,
    pub has_claims_walk: bool,
    pub place_count: u8,
    pub block_count: u8,
}

impl Default for MachineTileScratch {
    fn default() -> Self {
        Self {
            place_live_in: [0; 64],
            place_live_out: [0; 64],
            place_written: 0,
            place_borrowed: 0,
            place_consumed: 0,
            block_worklist: 0,
            has_dynamic_call: false,
            has_sum_or_disp: false,
            has_claims_walk: false,
            place_count: 0,
            block_count: 0,
        }
    }
}

#[derive(Clone, Copy, Default, Debug)]
pub struct MachineSummary {
    pub scalar_blocks: u64,
    pub invocation_blocks: u64,
    pub store_blocks: u64,
    pub has_boundary: bool,
    pub has_native_address: bool,
    pub has_borrowed_storage: bool,
    pub has_end_work: bool,
    pub has_terminal_call: bool,
    pub(crate) initial_live_valid: bool,
    initial_live_words: [u64; 3],
}

#[derive(Default)]
pub struct ModuleSummaryTable {
    rows: Box<[Option<MachineSummary>]>,
}

const _: () = {
    assert!(size_of::<MachineTileScratch>() == 1088);
    assert!(size_of::<Option<MachineSummary>>() * 9466 < 600_000);
};

impl MachineSummary {
    // Never split a block across two words. A larger matrix is solved
    // in worker scratch at the point of use.
    pub(crate) fn initial_live(&self, slot: usize, places: usize) -> u64 {
        let stride = 64 / places;
        (self.initial_live_words[slot / stride] >> ((slot % stride) * places))
            & (u64::MAX >> (64 - places))
    }
}

impl ModuleSummaryTable {
    pub fn get(&self, slot: usize) -> Option<&MachineSummary> {
        self.rows.get(slot)?.as_ref()
    }

    pub(super) fn invalidate(&mut self, slot: usize) {
        if let Some(row) = self.rows.get_mut(slot) {
            *row = None;
        }
    }

    fn build(module: &TerminalModule, types: &StructuralTypeIndex<'_>, parallel: bool) -> Self {
        let mut recursive = vec![false; module.machines.len()];
        let waves = Self::dependency_waves(module, &mut recursive);
        let mut rows = vec![None; module.machines.len()].into_boxed_slice();
        for wave in waves {
            let scan = |scratch: &mut MachineTileScratch, slot: usize| {
                let summary = if recursive[slot] {
                    None
                } else {
                    scratch.scan(&module.machines[slot], types)
                };
                (slot, summary)
            };
            if parallel {
                for (slot, summary) in
                    crate::ordered_work::map_in_order(wave, MachineTileScratch::default, scan)
                {
                    rows[slot] = summary;
                }
            } else {
                let mut scratch = MachineTileScratch::default();
                for slot in wave {
                    rows[slot] = scan(&mut scratch, slot).1;
                }
            }
        }
        Self { rows }
    }
}

impl ModuleAnalyses<'_> {
    pub fn prepare_tiles(&mut self, parallel: bool) {
        self.tiles = ModuleSummaryTable::build(self.module(), self.types(), parallel);
    }

    pub(crate) fn tile_summary(&self, slot: usize) -> Option<&MachineSummary> {
        self.tiles.get(slot)
    }
}

impl ReusableModuleAnalyses {
    pub fn invalidate_tiles(&mut self, slots: &[usize]) {
        for &slot in slots {
            self.tiles.invalidate(slot);
        }
    }

    pub fn tiles(&self) -> &ModuleSummaryTable {
        &self.tiles
    }
}

impl MachineTileScratch {
    fn scan(
        &mut self,
        machine: &TerminalMachine,
        types: &StructuralTypeIndex<'_>,
    ) -> Option<MachineSummary> {
        let places = machine.structural_places.len();
        let blocks = machine.blocks.len();
        if places > 64 || blocks > 64 {
            return None;
        }
        self.place_count = places as u8;
        self.block_count = blocks as u8;
        self.has_dynamic_call = false;
        let mut summary = MachineSummary::default();
        for parameter in machine
            .structural_parameters
            .iter()
            .chain(machine.block_structural_parameters())
        {
            if types.has_borrowed_storage(parameter.structural_type) {
                summary.has_borrowed_storage = true;
                summary.has_end_work |= parameter.access == terminal_psi::StructuralAccess::Owned;
            }
        }
        let slab = machine.build_body_slab();
        // When borrowed headers are present, captured roots require the
        // predecessor analysis. Leave those transfers to the affine walk.
        let inline = places != 0
            && blocks <= summary.initial_live_words.len() * (64 / places)
            && machine
                .block_structural_parameters()
                .all(|parameter| parameter.access == terminal_psi::StructuralAccess::Owned);
        let bit = |place: semantic_vocabulary::PlaceId| {
            let slot = usize::try_from(place.get() - 1).ok()?;
            (slot < places).then(|| 1u64 << slot)
        };
        for (slot, block) in slab.blocks().iter().enumerate() {
            let mask = 1u64 << slot;
            summary.has_terminal_call |= block.term.tag == TermTag::InvokeNoNormal as u8;
            let mut scalar = true;
            let source = &machine.blocks[slot];
            self.place_written = 0;
            self.place_borrowed = 0;
            self.place_consumed = 0;
            if inline {
                if source.id.get() != slot as u64 + 1 {
                    return None;
                }
                for parameter in &source.structural_parameters {
                    self.place_written |= bit(parameter.place)?;
                }
            }
            for (position, row) in slab.block_ops(slot).iter().enumerate() {
                if scalar_step(row) {
                    continue;
                }
                scalar = false;
                if row.tag == OpTag::CallMachine as u8 {
                    self.has_dynamic_call = true;
                    return None;
                }
                if row.tag == OpTag::BoundaryCall as u8 {
                    summary.has_boundary = true;
                }
                if [
                    OpTag::Call,
                    OpTag::CallUnit,
                    OpTag::CallStructuralScalar,
                    OpTag::CallStructural,
                    OpTag::CallStructuralWithScalarArguments,
                    OpTag::BoundaryCall,
                ]
                .iter()
                .any(|tag| row.tag == *tag as u8)
                {
                    summary.invocation_blocks |= mask;
                    summary.has_end_work = true;
                }
                if row.tag == OpTag::StoreStructuralField as u8 {
                    summary.store_blocks |= mask;
                }
                summary.has_native_address |= row.tag == OpTag::BorrowAt as u8;
                if inline {
                    // Slab payload columns are private. Borrow the original
                    // payload only for structural operands, never decode it.
                    let mut valid = true;
                    source.operations[position]
                        .kind
                        .visit_storage_uses_with_arguments(
                            |_| true,
                            |usage, access| {
                                if let Some(root) = crate::storage::storage_use_root(usage) {
                                    if let Some(mask) = bit(root) {
                                        let observed = mask & !self.place_written;
                                        if matches!(
                                            access,
                                            Some(access_vocabulary::AccessOperation::Take)
                                        ) {
                                            self.place_consumed |= observed;
                                        } else {
                                            self.place_borrowed |= observed;
                                        }
                                    } else {
                                        valid = false;
                                    }
                                }
                            },
                        );
                    if !valid {
                        return None;
                    }
                }
                if row.result_kind == 2 {
                    let ResultFields::Structural(result) = row.header(&slab).result else {
                        return None;
                    };
                    if inline {
                        self.place_written |= bit(result.place)?;
                    }
                    if types.has_borrowed_storage(result.structural_type) {
                        summary.has_end_work = true;
                        summary.has_borrowed_storage = true;
                    }
                }
            }
            if inline {
                for projection in source.terminator.execution_storage_uses() {
                    self.place_borrowed |= bit(projection.root)? & !self.place_written;
                }
                self.place_live_in[slot] = self.place_borrowed | self.place_consumed;
                self.place_live_out[slot] = 0;
                // Reuse the packed output as the kill matrix until convergence.
                let stride = 64 / places;
                summary.initial_live_words[slot / stride] |=
                    self.place_written << ((slot % stride) * places);
            }
            if scalar {
                summary.scalar_blocks |= mask;
            }
        }
        if inline {
            self.finish_initial_live(machine, &mut summary)?;
        }
        Some(summary)
    }

    fn finish_initial_live(
        &mut self,
        machine: &TerminalMachine,
        summary: &mut MachineSummary,
    ) -> Option<()> {
        let places = usize::from(self.place_count);
        let blocks = usize::from(self.block_count);
        // Reverse sweeps converge monotonically. Each new bit can cross a
        // back edge only once per block and definitions stop propagation.
        loop {
            let mut changed = false;
            for (slot, block) in machine.blocks.iter().enumerate().rev() {
                for target in block.terminator.successor_target_iter() {
                    let target = usize::try_from(target.get() - 1).ok()?;
                    if target >= blocks {
                        return None;
                    }
                    self.place_live_out[slot] |= self.place_live_in[target];
                }
                let added = self.place_live_out[slot]
                    & !summary.initial_live(slot, places)
                    & !self.place_live_in[slot];
                self.place_live_in[slot] |= added;
                changed |= added != 0;
            }
            if !changed {
                break;
            }
        }
        let stride = 64 / places;
        summary.initial_live_words.fill(0);
        for slot in 0..blocks {
            summary.initial_live_words[slot / stride] |=
                self.place_live_in[slot] << ((slot % stride) * places);
        }
        summary.initial_live_valid = true;
        Some(())
    }
}

// Only operations whose descriptor step is a scalar fallthrough and which
// have no structural storage operands may bypass the payload visitor.
fn scalar_step(row: &OpRow) -> bool {
    row.result_kind < 2
        && [
            OpTag::IntegerConstant,
            OpTag::BooleanConstant,
            OpTag::IeeeFloatConstant,
            OpTag::BooleanNot,
            OpTag::BooleanEqual,
            OpTag::IntegerEqual,
            OpTag::IntegerLessThan,
            OpTag::IntegerLessOrEqual,
            OpTag::IntegerBitwiseNot,
            OpTag::IntegerWiden,
            OpTag::IntegerExactCast,
            OpTag::IntegerBitwiseAnd,
            OpTag::IntegerBitwiseOr,
            OpTag::IntegerBitwiseXor,
            OpTag::WrappingIntegerShiftLeft,
            OpTag::WrappingIntegerShiftRight,
            OpTag::ExactIntegerShiftLeft,
            OpTag::ExactIntegerShiftRight,
            OpTag::ExactIntegerAdd,
            OpTag::ExactIntegerSubtract,
            OpTag::ExactIntegerMultiply,
            OpTag::ExactIntegerDivide,
            OpTag::ExactIntegerRemainder,
            OpTag::WrappingIntegerDivide,
            OpTag::WrappingIntegerRemainder,
            OpTag::SaturatingIntegerDivide,
            OpTag::SaturatingIntegerRemainder,
            OpTag::WrappingIntegerAdd,
            OpTag::SaturatingIntegerAdd,
            OpTag::WrappingIntegerSubtract,
            OpTag::SaturatingIntegerSubtract,
            OpTag::WrappingIntegerMultiply,
            OpTag::SaturatingIntegerMultiply,
            OpTag::AtomicFence,
        ]
        .iter()
        .any(|tag| row.tag == *tag as u8)
}
