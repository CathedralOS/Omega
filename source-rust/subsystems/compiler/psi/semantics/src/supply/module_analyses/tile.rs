//! Local facts over a single immutable version of each machine. Only compact
//! facts and call edges survive. Masks use physical block offsets, never block
//! IDs.
use super::{
    ModuleAnalyses, ReusableModuleAnalyses, StructuralTypeIndex, TerminalMachine, TerminalModule,
};
use semantic_vocabulary::{BlockId, ScalarType};
use terminal_psi::machines::body_slab::{
    BlockRow, CompactScalarType, MachineBodySpan, OpRow, OpTag, ResultFields, TermRow, TermTag,
    WaveBodySlab,
};
use terminal_psi::{
    OperationKind, OperationResult, StructuralAccess, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralStorageUse, Terminator,
    ValueDeclaration,
};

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

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct MachineSummary {
    pub scalar_blocks: u64,
    pub invocation_blocks: u64,
    pub store_blocks: u64,
    flags: u16,
    pub has_reference_parameters: bool,
    pub unresolved_call: bool,
    pub retains_result: bool,
    recursive: bool,
    local_masks: u8,
    pure_scalar_tile: bool,
    initial_live_words: [u64; 3],
}

#[derive(Default)]
pub struct ModuleSummaryTable {
    rows: Box<[Option<MachineSummary>]>,
    callee_offsets: Box<[u32]>,
    callee_slots: Box<[u32]>,
    borrowed_arguments: Box<[bool]>,
    claim_types: Option<Box<[bool]>>,
    type_reaches_defaults_through_refs: std::sync::OnceLock<Box<[bool]>>,
}

const _: () = {
    assert!(size_of::<MachineTileScratch>() == 1088);
    assert!(size_of::<Option<MachineSummary>>() * 9466 < 600_000);
};

impl MachineSummary {
    const DEFAULT_WORK: u16 = 1 << 15;
    pub fn default_work(&self) -> bool {
        self.flags & Self::DEFAULT_WORK != 0
            || self.has_representation_view()
            || self.has_establish_zeroed()
    }

    const BOUNDARY: u16 = 1 << 0;
    pub fn has_boundary(&self) -> bool {
        self.flags & Self::BOUNDARY != 0
    }
    const NATIVE_ADDRESS: u16 = 1 << 1;
    pub fn has_native_address(&self) -> bool {
        self.flags & Self::NATIVE_ADDRESS != 0
    }
    const BORROWED_STORAGE: u16 = 1 << 2;
    pub fn has_borrowed_storage(&self) -> bool {
        self.flags & Self::BORROWED_STORAGE != 0
    }
    const END_WORK: u16 = 1 << 3;
    pub fn has_end_work(&self) -> bool {
        self.flags & Self::END_WORK != 0
    }
    const TERMINAL_CALL: u16 = 1 << 4;
    pub fn has_terminal_call(&self) -> bool {
        self.flags & Self::TERMINAL_CALL != 0
    }
    const DYNAMIC_CALL: u16 = 1 << 5;
    pub fn has_dynamic_call(&self) -> bool {
        self.flags & Self::DYNAMIC_CALL != 0
    }
    const ESTABLISH_ZEROED: u16 = 1 << 6;
    pub fn has_establish_zeroed(&self) -> bool {
        self.flags & Self::ESTABLISH_ZEROED != 0
    }
    const REPRESENTATION_VIEW: u16 = 1 << 7;
    pub fn has_representation_view(&self) -> bool {
        self.flags & Self::REPRESENTATION_VIEW != 0
    }
    const STATIC_REACH_BINDING: u16 = 1 << 8;
    pub fn has_static_reach_binding(&self) -> bool {
        self.flags & Self::STATIC_REACH_BINDING != 0
    }
    const CLAIMS_WORK: u16 = 1 << 9;
    pub fn claims_work(&self) -> bool {
        self.flags & Self::CLAIMS_WORK != 0
    }
    const SUM_OR_DISPLACED: u16 = 1 << 10;
    pub fn sum_or_displaced(&self) -> bool {
        self.flags & Self::SUM_OR_DISPLACED != 0
    }
    const RESULT_REF_WORK: u16 = 1 << 11;
    pub fn result_ref_work(&self) -> bool {
        self.flags & Self::RESULT_REF_WORK != 0
    }
    const SCALAR_PREMISES_NEEDED: u16 = 1 << 12;
    pub fn scalar_premises_needed(&self) -> bool {
        self.flags & Self::SCALAR_PREMISES_NEEDED != 0
    }
    const INITIAL_LIVE_VALID: u16 = 1 << 13;
    pub fn initial_live_valid(&self) -> bool {
        self.flags & Self::INITIAL_LIVE_VALID != 0
    }
    const BLOCK_MASKS_VALID: u16 = 1 << 14;
    pub fn block_masks_valid(&self) -> bool {
        self.flags & Self::BLOCK_MASKS_VALID != 0
    }

    /// True only when this body is a closed 1..=64-block pure scalar CFG with
    /// zero structural parameters/places/results, zero calls or boundary ops,
    /// zero claims/erased/assembly metadata, valid dense block IDs reachable
    /// from entry, empty block parameters, strictly ascending non-callable
    /// scalar leaf results, and no Stage 05b descriptor work.
    pub fn is_pure_scalar_tile(&self) -> bool {
        self.pure_scalar_tile
    }

    fn mark_recursive(&mut self, recursive: bool) {
        debug_assert!(!(self.pure_scalar_tile && recursive));
        self.recursive = recursive;
        self.flags &= !(Self::INITIAL_LIVE_VALID | Self::BLOCK_MASKS_VALID);
        if !recursive {
            self.flags |= u16::from(self.local_masks) << 13;
        }
    }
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

    pub fn callees(&self, slot: usize) -> &[u32] {
        &self.callee_slots
            [self.callee_offsets[slot] as usize..self.callee_offsets[slot + 1] as usize]
    }
    pub fn borrowing_callees(&self, slot: usize) -> impl Iterator<Item = u32> + '_ {
        let start = self.callee_offsets[slot] as usize;
        self.callees(slot)
            .iter()
            .enumerate()
            .filter_map(move |(position, &callee)| {
                self.borrowed_arguments[start + position].then_some(callee)
            })
    }
    fn needs_claims(&self, ty: semantic_vocabulary::StructuralTypeId) -> bool {
        self.claim_types
            .as_deref()
            .and_then(|flags| flags.get((ty.get() - 1) as usize))
            .copied()
            != Some(false)
    }
    fn build(module: &TerminalModule, types: &StructuralTypeIndex<'_>, parallel: bool) -> Self {
        let mut table = Self {
            rows: vec![None; module.machines.len()].into_boxed_slice(),
            claim_types: type_needs_claims(&module.types.structural_types)
                .map(Vec::into_boxed_slice),
            ..Self::default()
        };
        let slots: Vec<_> = (0..module.machines.len()).collect();
        table.refresh_slots(module, types, &slots, parallel);
        table
    }

    fn collect_stable_boundaries(
        module: &TerminalModule,
    ) -> Vec<semantic_vocabulary::BoundaryMachineId> {
        let mut stable: Vec<_> = module
            .access
            .access_view_plans
            .iter()
            .flat_map(|plan| {
                plan.fields
                    .iter()
                    .flat_map(|field| field.operations.iter().map(|operation| operation.boundary))
            })
            .collect();
        stable.sort_unstable();
        stable
    }

    fn finalize_scanned_summary(
        mut summary: MachineSummary,
        callee_claims: bool,
        unresolved: bool,
        mut callees: Vec<(u32, bool)>,
    ) -> (MachineSummary, Vec<(u32, bool)>) {
        summary.local_masks = ((summary.flags
            & (MachineSummary::INITIAL_LIVE_VALID | MachineSummary::BLOCK_MASKS_VALID))
            >> 13) as u8;
        summary.unresolved_call = unresolved;
        if callee_claims || unresolved {
            summary.flags |= MachineSummary::CLAIMS_WORK;
            summary.pure_scalar_tile = false;
        }
        callees.sort_unstable();
        callees.dedup_by(|next, previous| {
            if next.0 != previous.0 {
                return false;
            }
            previous.1 |= next.1;
            true
        });
        (summary, callees)
    }

    /// Scans one machine whose blocks live in a `WaveBodySlab`, returning the
    /// exact same `MachineSummary` and sorted deduplicated callee edges as the
    /// `&TerminalMachine` block scanner.
    pub fn scan_machine_in_slab(
        &self,
        scratch: &mut MachineTileScratch,
        module: &TerminalModule,
        types: &StructuralTypeIndex<'_>,
        machine: &TerminalMachine,
        slab: &WaveBodySlab,
        span: MachineBodySpan,
    ) -> (MachineSummary, Vec<(u32, bool)>) {
        let stable = Self::collect_stable_boundaries(module);
        let defaults = self
            .type_reaches_defaults_through_refs
            .get_or_init(|| types.defaults_through_references());
        let mut callees = Vec::new();
        let mut callee_claims = false;
        let mut unresolved = false;
        let mut record = |id, borrowed| {
            if let Some(target) = module.machine_position(id) {
                let contract = &module.machines[target].contract;
                callee_claims |= !contract.entry_claims.is_empty()
                    || contract
                        .structural_parameters
                        .iter()
                        .any(|parameter| self.needs_claims(parameter.structural_type))
                    || contract
                        .result
                        .structural()
                        .is_some_and(|result| self.needs_claims(result.structural_type));
                callees.push((u32::try_from(target).expect("machine slot"), borrowed));
            } else {
                unresolved = true;
            }
        };
        let summary = scratch.scan_slab_with_inputs(
            machine,
            slab,
            span,
            ScanTypes {
                types,
                table: self,
                defaults,
                stable: &stable,
            },
            &mut record,
        );
        Self::finalize_scanned_summary(summary, callee_claims, unresolved, callees)
    }

    pub fn refresh_slots(
        &mut self,
        module: &TerminalModule,
        types: &StructuralTypeIndex<'_>,
        slots: &[usize],
        parallel: bool,
    ) {
        if slots.is_empty() || self.rows.is_empty() {
            return;
        }
        let mut slots = slots.to_vec();
        slots.sort_unstable();
        slots.dedup();
        let stable = Self::collect_stable_boundaries(module);
        let defaults = self
            .type_reaches_defaults_through_refs
            .get_or_init(|| types.defaults_through_references());
        let scan = |scratch: &mut MachineTileScratch, slot: usize| {
            let machine = &module.machines[slot];
            let mut callees = Vec::new();
            let mut callee_claims = false;
            let mut unresolved = false;
            let mut record = |id, borrowed| {
                if let Some(target) = module.machine_position(id) {
                    let contract = &module.machines[target].contract;
                    callee_claims |= !contract.entry_claims.is_empty()
                        || contract
                            .structural_parameters
                            .iter()
                            .any(|parameter| self.needs_claims(parameter.structural_type))
                        || contract
                            .result
                            .structural()
                            .is_some_and(|result| self.needs_claims(result.structural_type));
                    callees.push((u32::try_from(target).expect("machine slot"), borrowed))
                } else {
                    unresolved = true;
                }
            };
            let scan_types = ScanTypes {
                types,
                table: self,
                defaults,
                stable: &stable,
            };
            let summary = if let Some((slab, span)) = module.machine_body(slot) {
                scratch.scan_slab_with_inputs(machine, slab, span, scan_types, &mut record)
            } else {
                scratch.scan(machine, scan_types, &mut record)
            };
            let (summary, callees) =
                Self::finalize_scanned_summary(summary, callee_claims, unresolved, callees);
            (slot, summary, callees)
        };
        let updates = if parallel {
            crate::ordered_work::map_in_order(slots, MachineTileScratch::default, scan)
        } else {
            let mut worker = MachineTileScratch::default();
            slots
                .into_iter()
                .map(|slot| scan(&mut worker, slot))
                .collect()
        };
        // Most edits only install receipts, reference ends or local cleanups.
        // Reuse the complete adjacency when those edits preserve direct calls.
        if !self.callee_offsets.is_empty()
            && updates.iter().all(|(slot, _, edges)| {
                self.callees(*slot)
                    .iter()
                    .copied()
                    .eq(edges.iter().map(|edge| edge.0))
            })
        {
            for (slot, mut summary, edges) in updates {
                summary.mark_recursive(self.rows[slot].expect("previous tile").recursive);
                self.rows[slot] = Some(summary);
                let start = self.callee_offsets[slot] as usize;
                for (position, (_, borrowed)) in edges.into_iter().enumerate() {
                    self.borrowed_arguments[start + position] = borrowed;
                }
            }
            return;
        }
        let mut offsets = Vec::with_capacity(self.rows.len() + 1);
        let mut edges = Vec::with_capacity(self.callee_slots.len());
        let mut borrowed = Vec::with_capacity(self.borrowed_arguments.len());
        offsets.push(0);
        let mut updates = updates.into_iter().peekable();
        for slot in 0..self.rows.len() {
            if updates.peek().is_some_and(|update| update.0 == slot) {
                let (_, summary, callees) = updates.next().expect("dirty row");
                self.rows[slot] = Some(summary);
                for (target, borrows) in callees {
                    edges.push(target);
                    borrowed.push(borrows);
                }
            } else {
                edges.extend_from_slice(self.callees(slot));
                borrowed.extend_from_slice(
                    &self.borrowed_arguments[self.callee_offsets[slot] as usize
                        ..self.callee_offsets[slot + 1] as usize],
                );
            }
            offsets.push(u32::try_from(edges.len()).expect("module call edge count"));
        }
        self.borrowed_arguments = borrowed.into_boxed_slice();
        self.callee_offsets = offsets.into_boxed_slice();
        self.callee_slots = edges.into_boxed_slice();
        let recursive = Self::recursive_slots(&self.callee_offsets, &self.callee_slots);
        for (slot, cycle) in recursive.into_iter().enumerate() {
            let recursive = cycle || self.callees(slot).contains(&(slot as u32));
            self.rows[slot]
                .as_mut()
                .expect("scanned machine")
                .mark_recursive(recursive);
        }
    }
}

impl ModuleAnalyses<'_> {
    pub fn tiles(&self) -> &ModuleSummaryTable {
        &self.tiles
    }

    pub fn prepare_tiles(&mut self, parallel: bool) {
        self.tiles = ModuleSummaryTable::build(self.module(), self.types(), parallel);
    }

    pub(crate) fn tile_summary(&self, slot: usize) -> Option<&MachineSummary> {
        self.tiles.get(slot)
    }
}

impl ReusableModuleAnalyses {
    pub fn tiles(&self) -> &ModuleSummaryTable {
        &self.tiles
    }
}

#[derive(Clone, Copy)]
struct ScanTypes<'scan> {
    types: &'scan StructuralTypeIndex<'scan>,
    table: &'scan ModuleSummaryTable,
    defaults: &'scan [bool],
    stable: &'scan [semantic_vocabulary::BoundaryMachineId],
}

impl ScanTypes<'_> {
    fn reaches(self, id: semantic_vocabulary::StructuralTypeId) -> bool {
        self.types
            .unique_position(id)
            .and_then(|slot| self.defaults.get(slot))
            .copied()
            != Some(false)
    }

    fn claims(self, id: semantic_vocabulary::StructuralTypeId) -> bool {
        self.table.needs_claims(id)
    }
}

struct HeaderScanState {
    summary: MachineSummary,
    default_work: bool,
    declared: usize,
    bool_result: bool,
    premises: bool,
    inline: bool,
    pure_scalar: bool,
    places: usize,
    blocks: usize,
    small: bool,
}

trait BlockSuccessors {
    fn visit_successors(&self, slot: usize, visit: impl FnMut(BlockId));
}

impl BlockSuccessors for &[terminal_psi::Block] {
    fn visit_successors(&self, slot: usize, mut visit: impl FnMut(BlockId)) {
        for target in self[slot].terminator.successor_target_iter() {
            visit(target);
        }
    }
}

impl BlockSuccessors for (&WaveBodySlab, &[BlockRow]) {
    fn visit_successors(&self, slot: usize, visit: impl FnMut(BlockId)) {
        self.1[slot].term.visit_successor_targets(self.0, visit);
    }
}

fn scalar_value_decls_valid(decls: &[ValueDeclaration]) -> bool {
    decls.iter().all(|param| match param.scalar_type {
        ScalarType::Integer(_)
        | ScalarType::UnsizedBoolean
        | ScalarType::BooleanBits(_)
        | ScalarType::IeeeFloat(_) => true,
        ScalarType::Callable(_) => false,
    }) && decls.windows(2).all(|pair| pair[0].id < pair[1].id)
}

fn header_is_pure_scalar(machine: &TerminalMachine, blocks: usize) -> bool {
    blocks > 0
        && blocks <= 64
        && !machine.assembly_verbatim
        && machine.structural_parameters.is_empty()
        && machine.structural_places.is_empty()
        && machine.result.structural().is_none()
        && machine.contract.structural_parameters.is_empty()
        && machine.contract.result.structural().is_none()
        && machine.contract.entry_claims.is_empty()
        && machine.block_entry_claims.is_empty()
        && machine.content_entry_claims.is_empty()
        && machine.loan_completions.is_empty()
        && machine.erased_scalar_formals.is_empty()
        && machine.contract.erased_scalar_formals.is_empty()
        && machine.contract.erased_proof_formals.is_empty()
        && scalar_value_decls_valid(&machine.parameters)
        && !matches!(
            machine.result.scalar(),
            Some(value) if matches!(value.scalar_type, ScalarType::Callable(_))
        )
}

fn place_bit(place: semantic_vocabulary::PlaceId, places: usize) -> Option<u64> {
    let index = place.get() - 1;
    (index < places as u64).then(|| 1u64 << index)
}

fn terminator_is_pure_scalar(terminator: &Terminator, blocks: usize) -> bool {
    match terminator {
        Terminator::Return {
            cleanup_actions, ..
        }
        | Terminator::ReturnUnit {
            cleanup_actions, ..
        } => cleanup_actions.is_empty(),
        Terminator::Jump {
            target,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } => {
            let target_slot = target.get().wrapping_sub(1) as usize;
            target_slot < blocks
                && arguments.is_empty()
                && erased_arguments.is_empty()
                && erased_proof_arguments.is_empty()
                && structural_arguments.is_empty()
                && cleanup_actions.is_empty()
        }
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => [when_true, when_false].iter().all(|edge| {
            let target_slot = edge.target.get().wrapping_sub(1) as usize;
            target_slot < blocks
                && edge.arguments.is_empty()
                && edge.erased_arguments.is_empty()
                && edge.erased_proof_arguments.is_empty()
                && edge.structural_arguments.is_empty()
                && edge.cleanup_actions.is_empty()
        }),
        Terminator::Crash {
            frontier_lower_bound,
            ..
        } => frontier_lower_bound.is_empty(),
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::PrivilegeExit { .. } => false,
    }
}

impl MachineTileScratch {
    fn begin_scan(
        &mut self,
        machine: &TerminalMachine,
        blocks: usize,
        inputs: ScanTypes<'_>,
    ) -> HeaderScanState {
        let places = machine.structural_places.len();
        let small = places <= 64 && blocks <= 64;
        *self = Self::default();
        self.place_count = places.min(64) as u8;
        self.block_count = blocks.min(64) as u8;
        let mut summary = MachineSummary::default();
        let mut default_work = false;
        self.has_claims_walk = !machine.contract.entry_claims.is_empty()
            || !machine.block_entry_claims.is_empty()
            || !machine.content_entry_claims.is_empty()
            || !machine.loan_completions.is_empty();
        let mut declared = 0usize;
        if let Some(result) = machine.result.structural() {
            default_work |= inputs.reaches(result.structural_type)
                || !result.qualifications.is_empty()
                || !result.projected_qualifications.is_empty();
            self.has_claims_walk |= inputs.claims(result.structural_type);
            if inputs.types.contains_reference(result.structural_type) {
                summary.flags |= MachineSummary::RESULT_REF_WORK;
            }
        }
        for parameter in &machine.structural_parameters {
            self.record_structural_parameter(
                parameter,
                &mut summary,
                &mut default_work,
                &mut declared,
                inputs,
            );
        }
        let bool_result = machine.result.structural().is_some()
            && machine
                .parameters
                .iter()
                .any(|parameter| parameter.scalar_type.is_boolean());
        let premises = machine
            .parameters
            .iter()
            .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)));
        if small {
            summary.flags |= MachineSummary::BLOCK_MASKS_VALID;
        }
        let pure_scalar = header_is_pure_scalar(machine, blocks);
        HeaderScanState {
            summary,
            default_work,
            declared,
            bool_result,
            premises,
            inline: false,
            pure_scalar,
            places,
            blocks,
            small,
        }
    }

    fn record_structural_parameter(
        &mut self,
        parameter: &StructuralParameterDeclaration,
        summary: &mut MachineSummary,
        default_work: &mut bool,
        declared: &mut usize,
        inputs: ScanTypes<'_>,
    ) {
        *declared += 1;
        self.has_sum_or_disp |= inputs.types.contains_sum_case(parameter.structural_type);
        *default_work |= inputs.reaches(parameter.structural_type)
            || !parameter.qualifications.is_empty()
            || !parameter.projected_qualifications.is_empty();
        self.has_claims_walk |= inputs.claims(parameter.structural_type);
        if inputs.types.has_borrowed_storage(parameter.structural_type) {
            summary.flags |= MachineSummary::BORROWED_STORAGE;
            if parameter.access == StructuralAccess::Owned {
                summary.flags |= MachineSummary::END_WORK;
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn record_structural_result(
        &mut self,
        result: &StructuralOperationResult,
        is_call: bool,
        is_leaf_copy: bool,
        inline: &mut bool,
        places: usize,
        summary: &mut MachineSummary,
        default_work: &mut bool,
        declared: &mut usize,
        inputs: ScanTypes<'_>,
    ) {
        *declared += 1;
        self.has_sum_or_disp |= inputs.types.contains_sum_case(result.structural_type);
        *default_work |= inputs.reaches(result.structural_type)
            || !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || ((is_call || is_leaf_copy)
                && inputs.types.has_borrowed_storage(result.structural_type));
        self.has_claims_walk |= !result.claims.is_empty() || inputs.claims(result.structural_type);
        if *inline {
            if let Some(mask) = place_bit(result.place, places) {
                self.place_written |= mask;
            } else {
                *inline = false;
            }
        }
        if inputs.types.has_borrowed_storage(result.structural_type) {
            summary.flags |= MachineSummary::BORROWED_STORAGE | MachineSummary::END_WORK;
        }
    }

    fn compute_inline_eligible(state: &HeaderScanState) -> bool {
        state.small
            && state.places != 0
            && state.blocks <= state.summary.initial_live_words.len() * (64 / state.places)
            && !state.summary.has_reference_parameters
    }

    fn finish_scan<S: BlockSuccessors + Copy>(
        &mut self,
        mut state: HeaderScanState,
        successors: S,
    ) -> MachineSummary {
        if state.declared != state.places {
            state.default_work = true;
            self.has_claims_walk = true;
            self.has_sum_or_disp = true;
        }
        if state.default_work {
            state.summary.flags |= MachineSummary::DEFAULT_WORK;
        }
        if self.has_dynamic_call {
            state.summary.flags |= MachineSummary::DYNAMIC_CALL;
            state.inline = false;
            state.summary.flags &= !MachineSummary::BLOCK_MASKS_VALID;
        }
        if self.has_claims_walk {
            state.summary.flags |= MachineSummary::CLAIMS_WORK;
        }
        if self.has_sum_or_disp {
            state.summary.flags |= MachineSummary::SUM_OR_DISPLACED;
        }
        if state.premises {
            state.summary.flags |= MachineSummary::SCALAR_PREMISES_NEEDED;
        }
        if state.inline
            && self
                .finish_initial_live(successors, &mut state.summary)
                .is_some()
        {
            state.summary.flags |= MachineSummary::INITIAL_LIVE_VALID;
        }
        if state.pure_scalar && state.blocks > 1 {
            let mut reached = 1u64;
            let mut frontier = 1u64;
            while frontier != 0 {
                let slot = frontier.trailing_zeros() as usize;
                frontier &= frontier - 1;
                successors.visit_successors(slot, |target| {
                    let target_slot = target.get().wrapping_sub(1) as usize;
                    if target_slot < state.blocks {
                        let bit = 1u64 << target_slot;
                        if reached & bit == 0 {
                            reached |= bit;
                            frontier |= bit;
                        }
                    }
                });
            }
            let all_blocks = if state.blocks == 64 {
                u64::MAX
            } else {
                (1u64 << state.blocks) - 1
            };
            state.pure_scalar &= reached == all_blocks;
        }
        state.summary.pure_scalar_tile = state.pure_scalar
            && !state.summary.has_borrowed_storage()
            && !state.summary.has_end_work()
            && !state.summary.default_work()
            && !state.summary.claims_work()
            && !state.summary.sum_or_displaced()
            && !state.summary.result_ref_work()
            && !state.summary.has_boundary()
            && !state.summary.has_dynamic_call()
            && !state.summary.has_native_address()
            && !state.summary.has_terminal_call()
            && !state.summary.has_static_reach_binding()
            && !state.summary.scalar_premises_needed();
        state.summary
    }

    fn scan(
        &mut self,
        machine: &TerminalMachine,
        inputs: ScanTypes<'_>,
        record: &mut impl FnMut(semantic_vocabulary::MachineId, bool),
    ) -> MachineSummary {
        let mut state = self.begin_scan(machine, machine.blocks.len(), inputs);
        for block in &machine.blocks {
            for declaration in &block.structural_parameters {
                state.summary.has_reference_parameters |=
                    declaration.access != StructuralAccess::Owned;
                self.record_structural_parameter(
                    declaration,
                    &mut state.summary,
                    &mut state.default_work,
                    &mut state.declared,
                    inputs,
                );
            }
        }
        state.inline = Self::compute_inline_eligible(&state);
        let mut last_scalar_result = 0u64;
        for (slot, block) in machine.blocks.iter().enumerate() {
            let mask = if state.small { 1u64 << slot } else { u64::MAX };
            state.premises |= (state.bool_result
                && matches!(block.terminator, Terminator::Conditional { .. }))
                || block
                    .parameters
                    .iter()
                    .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)));
            if state.pure_scalar {
                state.pure_scalar &= block.id.get() == slot as u64 + 1
                    && (slot != 0 || block.id == machine.entry)
                    && block.parameters.is_empty()
                    && block.structural_parameters.is_empty()
                    && block.erased_scalar_formals.is_empty()
                    && block.erased_proof_formals.is_empty()
                    && block.assembly_exit.is_none()
                    && u32::try_from(block.operations.len()).is_ok()
                    && terminator_is_pure_scalar(&block.terminator, state.blocks);
            }
            if let Terminator::InvokeNoNormal {
                callee,
                static_reach_binding,
                ..
            } = &block.terminator
            {
                record(*callee, false);
                state.summary.flags |= MachineSummary::TERMINAL_CALL;
                if static_reach_binding.is_some() {
                    state.summary.flags |= MachineSummary::STATIC_REACH_BINDING;
                }
            }
            self.has_claims_walk |=
                visit_terminator_cleanup_callees(&block.terminator, |callee| record(callee, false));
            self.place_written = 0;
            self.place_borrowed = 0;
            state.inline &= block.id.get() == slot as u64 + 1;
            if state.inline {
                for declaration in &block.structural_parameters {
                    if let Some(mask) = place_bit(declaration.place, state.places) {
                        self.place_written |= mask;
                    } else {
                        state.inline = false;
                    }
                }
            }
            let mut scalar = true;
            for operation in &block.operations {
                if operation.static_reach_binding.is_some() {
                    state.summary.flags |= MachineSummary::STATIC_REACH_BINDING;
                }
                if operation
                    .result
                    .scalar_ref()
                    .is_some_and(|value| matches!(value.scalar_type, ScalarType::Callable(_)))
                {
                    state.premises = true;
                }
                if state.pure_scalar {
                    let result_ok = match &operation.result {
                        OperationResult::Scalar(value) => {
                            let ascending = value.id.get() > last_scalar_result;
                            last_scalar_result = value.id.get();
                            ascending && !matches!(value.scalar_type, ScalarType::Callable(_))
                        }
                        OperationResult::Unit | OperationResult::Structural(_) => false,
                    };
                    state.pure_scalar &= operation.static_reach_binding.is_none()
                        && operation.required_contract.is_none()
                        && operation.suspension_crossing.is_none()
                        && result_ok
                        && is_pure_scalar_tile_operation(&operation.kind);
                }
                if is_scalar_step(operation) {
                    continue;
                }
                scalar = false;
                let mut has_repr_view = false;
                operation.kind.visit_storage_uses_with_arguments(
                    |_| true,
                    |storage, _| {
                        let (root, first_path, second_path): (
                            Option<semantic_vocabulary::PlaceId>,
                            &[StructuralPathSegment],
                            &[StructuralPathSegment],
                        ) = match storage {
                            StructuralStorageUse::Place(root)
                            | StructuralStorageUse::Canonical { root, .. }
                            | StructuralStorageUse::ObservedField { root, .. } => {
                                (Some(root), &[], &[])
                            }
                            StructuralStorageUse::Projection(projection) => {
                                (Some(projection.root), projection.path, &[])
                            }
                            StructuralStorageUse::Element { descriptor, path } => {
                                (Some(descriptor.root), descriptor.path, path)
                            }
                            StructuralStorageUse::Type(_) => (None, &[], &[]),
                        };
                        if !has_repr_view
                            && first_path.iter().chain(second_path.iter()).any(|segment| {
                                matches!(segment, StructuralPathSegment::RepresentationView { .. })
                            })
                        {
                            has_repr_view = true;
                        }
                        if state.inline
                            && let Some(root) = root
                        {
                            if let Some(mask) = place_bit(root, state.places) {
                                self.place_borrowed |= mask & !self.place_written;
                            } else {
                                state.inline = false;
                            }
                        }
                    },
                );
                if has_repr_view {
                    state.summary.flags |= MachineSummary::REPRESENTATION_VIEW;
                }
                if matches!(operation.kind, OperationKind::EstablishZeroedStructural {}) {
                    state.summary.flags |= MachineSummary::ESTABLISH_ZEROED;
                }
                if matches!(
                    operation.kind,
                    OperationKind::EstablishActivationClaim { .. }
                        | OperationKind::EstablishElementView { .. }
                        | OperationKind::EstablishMutableElementView { .. }
                ) {
                    state.default_work = true;
                }
                if matches!(operation.kind, OperationKind::BorrowAt { .. }) {
                    state.summary.flags |= MachineSummary::NATIVE_ADDRESS;
                }
                if matches!(operation.kind, OperationKind::StoreStructuralField { .. }) {
                    state.summary.store_blocks |= mask;
                    self.has_sum_or_disp = true;
                }
                let is_dynamic = matches!(operation.kind, OperationKind::CallMachine { .. });
                self.has_dynamic_call |= is_dynamic;
                let direct = operation.kind.direct_callee();
                let is_boundary = matches!(operation.kind, OperationKind::BoundaryCall { .. });
                let is_call = direct.is_some() || is_boundary || is_dynamic;
                let borrows = is_call
                    && operation
                        .kind
                        .structural_arguments()
                        .iter()
                        .any(|argument| argument.access != StructuralAccess::Owned);
                if let Some(callee) = direct {
                    record(callee, borrows);
                }
                if borrows
                    && operation.result.as_structural().is_some_and(|result| {
                        inputs.types.has_borrowed_storage(result.structural_type)
                    })
                {
                    state.summary.retains_result = true;
                }
                if let OperationKind::BoundaryCall { boundary, .. } = &operation.kind {
                    self.has_claims_walk |= inputs.stable.binary_search(boundary).is_ok();
                    state.summary.flags |= MachineSummary::BOUNDARY;
                }
                if is_call {
                    state.summary.invocation_blocks |= mask;
                    state.summary.flags |= MachineSummary::END_WORK;
                    self.has_claims_walk |=
                        operation_has_call_claims(&operation.kind) || is_dynamic;
                }
                self.has_claims_walk |= matches!(
                    operation.kind,
                    OperationKind::ReleaseActivationClaim { .. }
                        | OperationKind::EstablishActivationClaim { .. }
                        | OperationKind::SplitActivationClaim { .. }
                        | OperationKind::MergeActivationClaim { .. }
                        | OperationKind::DecomposeStructuralValue { .. }
                        | OperationKind::TransformContent { .. }
                );
                if let Some(result) = operation.result.as_structural() {
                    self.record_structural_result(
                        result,
                        is_call,
                        matches!(operation.kind, OperationKind::StructuralLeafCopy { .. }),
                        &mut state.inline,
                        state.places,
                        &mut state.summary,
                        &mut state.default_work,
                        &mut state.declared,
                        inputs,
                    );
                }
            }
            if state.inline {
                visit_terminator_storage_roots(&block.terminator, |root| {
                    if let Some(mask) = place_bit(root, state.places) {
                        self.place_borrowed |= mask & !self.place_written;
                    } else {
                        state.inline = false;
                    }
                });
                self.place_live_in[slot] = self.place_borrowed;
                let stride = 64 / state.places;
                state.summary.initial_live_words[slot / stride] |=
                    self.place_written << ((slot % stride) * state.places);
            }
            if scalar && state.small {
                state.summary.scalar_blocks |= mask;
            }
        }
        self.finish_scan(state, machine.blocks.as_slice())
    }

    /// Scans one machine directly from flat `WaveBodySlab` `BlockRow`/`OpRow`/
    /// `TermRow` columns without materializing `Block` or `Operation` trees.
    #[allow(clippy::too_many_arguments)]
    pub fn scan_slab(
        &mut self,
        machine: &TerminalMachine,
        slab: &WaveBodySlab,
        span: MachineBodySpan,
        types: &StructuralTypeIndex<'_>,
        table: &ModuleSummaryTable,
        defaults: &[bool],
        stable_boundaries: &[semantic_vocabulary::BoundaryMachineId],
        record: &mut impl FnMut(semantic_vocabulary::MachineId, bool),
    ) -> MachineSummary {
        self.scan_slab_with_inputs(
            machine,
            slab,
            span,
            ScanTypes {
                types,
                table,
                defaults,
                stable: stable_boundaries,
            },
            record,
        )
    }

    fn scan_slab_with_inputs(
        &mut self,
        machine: &TerminalMachine,
        slab: &WaveBodySlab,
        span: MachineBodySpan,
        inputs: ScanTypes<'_>,
        record: &mut impl FnMut(semantic_vocabulary::MachineId, bool),
    ) -> MachineSummary {
        let block_rows = slab.blocks(span);
        let mut state = self.begin_scan(machine, block_rows.len(), inputs);
        for slot in 0..block_rows.len() {
            let fields = slab.block_fields(span, slot);
            for declaration in fields.structural_parameters {
                state.summary.has_reference_parameters |=
                    declaration.access != StructuralAccess::Owned;
                self.record_structural_parameter(
                    declaration,
                    &mut state.summary,
                    &mut state.default_work,
                    &mut state.declared,
                    inputs,
                );
            }
        }
        state.inline = Self::compute_inline_eligible(&state);
        let mut last_scalar_result = 0u64;
        for (slot, block_row) in block_rows.iter().enumerate() {
            let fields = slab.block_fields(span, slot);
            let op_rows = slab.block_ops(block_row);
            let term_row = slab.terminator(block_row);
            let term_tag = term_row.term_tag().expect("invalid terminator tag");
            let mask = if state.small { 1u64 << slot } else { u64::MAX };
            state.premises |= (state.bool_result && term_tag == TermTag::Conditional)
                || fields
                    .parameters
                    .iter()
                    .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)));
            if state.pure_scalar {
                state.pure_scalar &= fields.id.get() == slot as u64 + 1
                    && (slot != 0 || fields.id == machine.entry)
                    && fields.parameters.is_empty()
                    && fields.structural_parameters.is_empty()
                    && fields.erased_scalar_formals.is_empty()
                    && fields.erased_proof_formals.is_empty()
                    && fields.assembly_exit.is_none()
                    && u32::try_from(op_rows.len()).is_ok()
                    && term_row_is_pure_scalar(term_row, term_tag, slab, state.blocks);
            }
            if term_tag == TermTag::InvokeNoNormal {
                if let Some(callee) = term_row.direct_callee(slab) {
                    record(callee, false);
                }
                state.summary.flags |= MachineSummary::TERMINAL_CALL;
                if term_row.has_static_reach_binding(slab) {
                    state.summary.flags |= MachineSummary::STATIC_REACH_BINDING;
                }
            }
            self.has_claims_walk |=
                term_row.visit_cleanup_callees(slab, |callee| record(callee, false));
            self.place_written = 0;
            self.place_borrowed = 0;
            state.inline &= fields.id.get() == slot as u64 + 1;
            if state.inline {
                for declaration in fields.structural_parameters {
                    if let Some(mask) = place_bit(declaration.place, state.places) {
                        self.place_written |= mask;
                    } else {
                        state.inline = false;
                    }
                }
            }
            let mut scalar = true;
            for op_row in op_rows {
                let op_tag = op_row.op_tag().expect("invalid operation tag");
                if op_row.has_static_reach_binding(slab) {
                    state.summary.flags |= MachineSummary::STATIC_REACH_BINDING;
                }
                if op_row.result_kind == 1
                    && matches!(
                        CompactScalarType(op_row.result_meta).decode(slab),
                        ScalarType::Callable(_)
                    )
                {
                    state.premises = true;
                }
                if state.pure_scalar {
                    let header = op_row.header(slab);
                    let result_ok = match header.result {
                        ResultFields::Scalar(value) => {
                            let ascending = value.id.get() > last_scalar_result;
                            last_scalar_result = value.id.get();
                            ascending && !matches!(value.scalar_type, ScalarType::Callable(_))
                        }
                        ResultFields::Unit | ResultFields::Structural(_) => false,
                    };
                    state.pure_scalar &= header.static_reach_binding.is_none()
                        && header.required_contract.is_none()
                        && header.suspension_crossing.is_none()
                        && result_ok
                        && is_pure_scalar_tile_op_tag(op_tag);
                }
                if is_scalar_step_row(op_row, op_tag) {
                    continue;
                }
                scalar = false;
                if op_row.has_representation_view(slab) {
                    state.summary.flags |= MachineSummary::REPRESENTATION_VIEW;
                }
                if state.inline {
                    op_row.visit_storage_root_uses(slab, |root| {
                        if let Some(mask) = place_bit(root, state.places) {
                            self.place_borrowed |= mask & !self.place_written;
                        } else {
                            state.inline = false;
                        }
                    });
                }
                if op_tag == OpTag::EstablishZeroedStructural {
                    state.summary.flags |= MachineSummary::ESTABLISH_ZEROED;
                }
                if matches!(
                    op_tag,
                    OpTag::EstablishActivationClaim
                        | OpTag::EstablishElementView
                        | OpTag::EstablishMutableElementView
                ) {
                    state.default_work = true;
                }
                if op_tag == OpTag::BorrowAt {
                    state.summary.flags |= MachineSummary::NATIVE_ADDRESS;
                }
                if op_tag == OpTag::StoreStructuralField {
                    state.summary.store_blocks |= mask;
                    self.has_sum_or_disp = true;
                }
                let is_dynamic = op_tag == OpTag::CallMachine;
                self.has_dynamic_call |= is_dynamic;
                let direct = op_row.direct_callee(slab);
                let boundary = op_row.boundary_callee(slab);
                let is_boundary = boundary.is_some();
                let is_call = direct.is_some() || is_boundary || is_dynamic;
                let borrows = is_call
                    && op_row
                        .call_arguments(slab)
                        .iter()
                        .any(|argument| argument.access != StructuralAccess::Owned);
                if let Some(callee) = direct {
                    record(callee, borrows);
                }
                if borrows
                    && op_row.structural_result(slab).is_some_and(|result| {
                        inputs.types.has_borrowed_storage(result.structural_type)
                    })
                {
                    state.summary.retains_result = true;
                }
                if let Some(boundary_id) = boundary {
                    self.has_claims_walk |= inputs.stable.binary_search(&boundary_id).is_ok();
                    state.summary.flags |= MachineSummary::BOUNDARY;
                }
                if is_call {
                    state.summary.invocation_blocks |= mask;
                    state.summary.flags |= MachineSummary::END_WORK;
                    self.has_claims_walk |= op_row.has_call_claims(slab) || is_dynamic;
                }
                self.has_claims_walk |= matches!(
                    op_tag,
                    OpTag::ReleaseActivationClaim
                        | OpTag::EstablishActivationClaim
                        | OpTag::SplitActivationClaim
                        | OpTag::MergeActivationClaim
                        | OpTag::DecomposeStructuralValue
                        | OpTag::TransformContent
                );
                if let Some(result) = op_row.structural_result(slab) {
                    self.record_structural_result(
                        result,
                        is_call,
                        op_tag == OpTag::StructuralLeafCopy,
                        &mut state.inline,
                        state.places,
                        &mut state.summary,
                        &mut state.default_work,
                        &mut state.declared,
                        inputs,
                    );
                }
            }
            if state.inline {
                term_row.visit_execution_storage_roots(slab, |root| {
                    if let Some(mask) = place_bit(root, state.places) {
                        self.place_borrowed |= mask & !self.place_written;
                    } else {
                        state.inline = false;
                    }
                });
                self.place_live_in[slot] = self.place_borrowed;
                let stride = 64 / state.places;
                state.summary.initial_live_words[slot / stride] |=
                    self.place_written << ((slot % stride) * state.places);
            }
            if scalar && state.small {
                state.summary.scalar_blocks |= mask;
            }
        }
        self.finish_scan(state, (slab, block_rows))
    }

    fn finish_initial_live<S: BlockSuccessors>(
        &mut self,
        successors: S,
        summary: &mut MachineSummary,
    ) -> Option<()> {
        let places = usize::from(self.place_count);
        let blocks = usize::from(self.block_count);
        // Reverse sweeps converge monotonically. Each new bit can cross a
        // back edge only once per block and definitions stop propagation.
        loop {
            let mut changed = false;
            for slot in (0..blocks).rev() {
                let mut valid = true;
                successors.visit_successors(slot, |target| {
                    let index = target.get() - 1;
                    if index < blocks as u64 {
                        self.place_live_out[slot] |= self.place_live_in[index as usize];
                    } else {
                        valid = false;
                    }
                });
                if !valid {
                    return None;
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

        Some(())
    }
}

fn term_row_is_pure_scalar(
    term_row: &TermRow,
    term_tag: TermTag,
    slab: &WaveBodySlab,
    blocks: usize,
) -> bool {
    match term_tag {
        TermTag::Return | TermTag::ReturnUnit => term_row.aux_b == 0,
        TermTag::Jump | TermTag::Conditional | TermTag::Crash => {
            let decoded = term_row.decode_terminator(slab);
            terminator_is_pure_scalar(&decoded, blocks)
        }
        TermTag::EliminateEmpty
        | TermTag::InvokeNoNormal
        | TermTag::ExternalCompletion
        | TermTag::StructuralCase
        | TermTag::ReturnStructural
        | TermTag::PrivilegeExit => false,
    }
}

fn visit_terminator_cleanup_callees(
    terminator: &Terminator,
    mut visit: impl FnMut(semantic_vocabulary::MachineId),
) -> bool {
    let mut found = match terminator {
        Terminator::ReturnStructural {
            returned_claims, ..
        } => !returned_claims.is_empty(),
        Terminator::InvokeNoNormal {
            claim_transfers, ..
        } => !claim_transfers.is_empty(),
        Terminator::Jump { .. }
        | Terminator::Conditional { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::Crash { .. }
        | Terminator::EliminateEmpty { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::PrivilegeExit { .. } => false,
    };
    for (_, actions) in terminator.cleanup_rosters() {
        for action in actions {
            if let Some(callee) = action.invoked_machine() {
                visit(callee);
                found = true;
            }
        }
    }
    found
}

fn visit_terminator_storage_roots(
    terminator: &Terminator,
    mut visit: impl FnMut(semantic_vocabulary::PlaceId),
) {
    match terminator {
        Terminator::InvokeNoNormal {
            structural_arguments,
            ..
        }
        | Terminator::ExternalCompletion {
            structural_arguments,
            ..
        } => {
            for argument in structural_arguments {
                visit(argument.place);
            }
        }
        Terminator::EliminateEmpty { source, .. }
        | Terminator::ReturnStructural { source, .. }
        | Terminator::StructuralCase { source, .. } => visit(*source),
        Terminator::PrivilegeExit {
            restored_registers: Some(argument),
            ..
        } => visit(argument.place),
        Terminator::Jump { .. }
        | Terminator::Conditional { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit {
            restored_registers: None,
            ..
        } => {}
    }
    match terminator {
        Terminator::Jump {
            structural_arguments,
            ..
        } => {
            for argument in structural_arguments {
                visit(argument.place);
            }
        }
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            for edge in [when_true, when_false] {
                for argument in &edge.structural_arguments {
                    visit(argument.place);
                }
            }
        }
        Terminator::StructuralCase { cases, .. } => {
            for edge in cases {
                for argument in &edge.structural_arguments {
                    visit(argument.place);
                }
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => {}
    }
}

fn operation_has_call_claims(kind: &OperationKind) -> bool {
    match kind {
        OperationKind::BoundaryCall {
            completion_receipts,
            ..
        } => !completion_receipts.is_empty(),
        OperationKind::CallMachine {
            claim_transfers, ..
        }
        | OperationKind::CallStructural {
            claim_transfers, ..
        }
        | OperationKind::CallUnit {
            claim_transfers, ..
        }
        | OperationKind::CallStructuralScalar {
            claim_transfers, ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            claim_transfers, ..
        } => !claim_transfers.is_empty(),
        _ => false,
    }
}

// Only operations whose descriptor step is a scalar fallthrough and which
// have no structural storage operands may bypass the payload visitor.
fn is_scalar_step(operation: &terminal_psi::Operation) -> bool {
    operation.result.structural().is_none()
        && matches!(
            operation.kind,
            OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::AtomicFence { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
        )
}

fn is_scalar_step_row(op_row: &OpRow, tag: OpTag) -> bool {
    op_row.result_kind != 2
        && matches!(
            tag,
            OpTag::IntegerConstant
                | OpTag::BooleanConstant
                | OpTag::IeeeFloatConstant
                | OpTag::BooleanNot
                | OpTag::BooleanEqual
                | OpTag::IntegerEqual
                | OpTag::IntegerLessThan
                | OpTag::IntegerLessOrEqual
                | OpTag::IntegerBitwiseNot
                | OpTag::IntegerWiden
                | OpTag::IntegerExactCast
                | OpTag::IntegerBitwiseAnd
                | OpTag::IntegerBitwiseOr
                | OpTag::IntegerBitwiseXor
                | OpTag::WrappingIntegerShiftLeft
                | OpTag::WrappingIntegerShiftRight
                | OpTag::ExactIntegerShiftLeft
                | OpTag::ExactIntegerShiftRight
                | OpTag::ExactIntegerAdd
                | OpTag::ExactIntegerSubtract
                | OpTag::ExactIntegerMultiply
                | OpTag::ExactIntegerDivide
                | OpTag::ExactIntegerRemainder
                | OpTag::WrappingIntegerDivide
                | OpTag::WrappingIntegerRemainder
                | OpTag::SaturatingIntegerDivide
                | OpTag::SaturatingIntegerRemainder
                | OpTag::WrappingIntegerAdd
                | OpTag::SaturatingIntegerAdd
                | OpTag::WrappingIntegerSubtract
                | OpTag::SaturatingIntegerSubtract
                | OpTag::WrappingIntegerMultiply
                | OpTag::SaturatingIntegerMultiply
                | OpTag::AtomicFence
                | OpTag::ScalarSelect
                | OpTag::ScalarClassify
                | OpTag::ScalarDeclassify
                | OpTag::ReclassifyStorage
        )
}

fn is_pure_scalar_tile_operation(kind: &OperationKind) -> bool {
    match kind {
        OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. }
        | OperationKind::ExactIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. } => true,
        OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. }
        | OperationKind::CpuSupports { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::UpgradeMutability { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::EstablishAccessReference { .. }
        | OperationKind::EstablishReference { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequenceRead { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequenceSubslice { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishRecord { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::AtomicFence { .. }
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. } => false,
    }
}

fn is_pure_scalar_tile_op_tag(tag: OpTag) -> bool {
    match tag {
        OpTag::IntegerConstant
        | OpTag::BooleanConstant
        | OpTag::IeeeFloatConstant
        | OpTag::BooleanNot
        | OpTag::BooleanEqual
        | OpTag::IntegerEqual
        | OpTag::IntegerLessThan
        | OpTag::IntegerLessOrEqual
        | OpTag::IntegerBitwiseNot
        | OpTag::IntegerWiden
        | OpTag::IntegerExactCast
        | OpTag::IntegerBitwiseAnd
        | OpTag::IntegerBitwiseOr
        | OpTag::IntegerBitwiseXor
        | OpTag::WrappingIntegerShiftLeft
        | OpTag::WrappingIntegerShiftRight
        | OpTag::ExactIntegerShiftLeft
        | OpTag::ExactIntegerShiftRight
        | OpTag::ExactIntegerAdd
        | OpTag::ExactIntegerSubtract
        | OpTag::ExactIntegerMultiply
        | OpTag::ExactIntegerDivide
        | OpTag::ExactIntegerRemainder
        | OpTag::WrappingIntegerDivide
        | OpTag::WrappingIntegerRemainder
        | OpTag::SaturatingIntegerDivide
        | OpTag::SaturatingIntegerRemainder
        | OpTag::WrappingIntegerAdd
        | OpTag::SaturatingIntegerAdd
        | OpTag::WrappingIntegerSubtract
        | OpTag::SaturatingIntegerSubtract
        | OpTag::WrappingIntegerMultiply
        | OpTag::SaturatingIntegerMultiply => true,
        OpTag::FloatResultPolicy
        | OpTag::IeeeFloatCompare
        | OpTag::NearestIeeeFloatFusedMultiplyAdd
        | OpTag::IntegerBitOp
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
        | OpTag::CpuSupports
        | OpTag::ActivateTaskRegister
        | OpTag::ReadTaskRegister
        | OpTag::ReloadSegmentDescriptors
        | OpTag::ReadSegmentSelector
        | OpTag::ReadScalarApplication
        | OpTag::EstablishNativeCodeLayout
        | OpTag::MachineAddress
        | OpTag::BorrowAt
        | OpTag::UpgradeMutability
        | OpTag::StorageAddress
        | OpTag::StorageAlignment
        | OpTag::FixedArrayLength
        | OpTag::GlobalDescriptorTable
        | OpTag::FxState
        | OpTag::EstablishAccessReference
        | OpTag::EstablishReference
        | OpTag::ReleaseReference
        | OpTag::EstablishScalarArray
        | OpTag::EstablishActivationClaim
        | OpTag::ReleaseActivationClaim
        | OpTag::SplitActivationClaim
        | OpTag::MergeActivationClaim
        | OpTag::EstablishStructuralArray
        | OpTag::EstablishZeroedStructural
        | OpTag::EstablishStructuralLocal
        | OpTag::EstablishPrimitiveLocal
        | OpTag::PrimitiveScalarRead
        | OpTag::StructuralByteSequenceFieldLength
        | OpTag::StructuralByteSequenceFieldByteStore
        | OpTag::WriteOnlyPrimitiveStore
        | OpTag::ByteSequenceStore
        | OpTag::StructuralByteSequenceFieldStore
        | OpTag::StructuralByteViewFieldStore
        | OpTag::StructuralByteSequenceFieldRead
        | OpTag::StructuralScalarFieldStore
        | OpTag::MoveStructuralField
        | OpTag::StoreStructuralField
        | OpTag::EstablishScalarCase
        | OpTag::EstablishStructuralCase
        | OpTag::StructuralCaseMembership
        | OpTag::MoveStructuralValue
        | OpTag::DecomposeStructuralValue
        | OpTag::TransformContent
        | OpTag::StructuralLeafCopy
        | OpTag::StructuralCaseLeafCopy
        | OpTag::EstablishByteSequenceConcatenation
        | OpTag::EstablishByteSequenceLiteral
        | OpTag::ByteSequenceLength
        | OpTag::ByteSequenceRead
        | OpTag::ByteSequenceWrite
        | OpTag::ByteSequenceSubslice
        | OpTag::ByteSequencePredicate
        | OpTag::ByteSequenceEqual
        | OpTag::EstablishElementView
        | OpTag::EstablishMutableElementView
        | OpTag::ElementViewLength
        | OpTag::ElementViewRead
        | OpTag::ElementViewSubslice
        | OpTag::ElementViewFixedArray
        | OpTag::ElementViewWrite
        | OpTag::EstablishTrivialAffineLocal
        | OpTag::EstablishRecord
        | OpTag::SelectMachine
        | OpTag::CallMachine
        | OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments
        | OpTag::BoundaryCall
        | OpTag::PortWrite
        | OpTag::RegisterAccess
        | OpTag::ScalarRepresentationView
        | OpTag::ScalarStructuralField
        | OpTag::TrappingInteger
        | OpTag::AtomicAccess
        | OpTag::AtomicFence
        | OpTag::ScalarSelect
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify
        | OpTag::ReclassifyStorage => false,
    }
}

use terminal_psi::{StructuralFieldType, StructuralTypeShape};
/// Compute, for each densely-indexed structural type, whether it or any
/// reachable child/referent/element type can carry a linear claim or is an
/// unmonomorphized type parameter. Returns `None` when structural types are
/// not densely indexed so callers default conservatively.
fn type_needs_claims(types: &[terminal_psi::StructuralTypeDeclaration]) -> Option<Vec<bool>> {
    if types
        .iter()
        .enumerate()
        .any(|(slot, decl)| decl.id.get() as usize != slot + 1)
    {
        return None;
    }
    let mut needs: Vec<bool> = types
        .iter()
        .map(|decl| {
            decl.owns_linear_claim || matches!(decl.shape, StructuralTypeShape::TypeParameter)
        })
        .collect();
    if !needs.iter().any(|&flag| flag) {
        return Some(needs);
    }
    let type_count = types.len();
    let mut reverse_edges: Vec<(u32, u32)> = Vec::new();
    for (parent_slot, decl) in types.iter().enumerate() {
        if needs[parent_slot] {
            continue;
        }
        let mut hit_missing_child = false;
        let edge_start = reverse_edges.len();
        for (_, field) in decl.shape.fields_with_case() {
            if !field.relevance.is_erased()
                && let StructuralFieldType::Structural(child) = field.field_type
            {
                let child_slot = (child.get() as usize).wrapping_sub(1);
                if child_slot < type_count {
                    reverse_edges.push((child_slot as u32, parent_slot as u32));
                } else {
                    hit_missing_child = true;
                    break;
                }
            }
        }
        if !hit_missing_child {
            let direct_child = match decl.shape {
                StructuralTypeShape::FixedArray { element, .. }
                | StructuralTypeShape::ElementView { element, .. } => Some(element),
                StructuralTypeShape::Reference { referent, .. } => Some(referent),
                _ => None,
            };
            if let Some(child) = direct_child {
                let child_slot = (child.get() as usize).wrapping_sub(1);
                if child_slot < type_count {
                    reverse_edges.push((child_slot as u32, parent_slot as u32));
                } else {
                    hit_missing_child = true;
                }
            }
        }
        if hit_missing_child {
            reverse_edges.truncate(edge_start);
            needs[parent_slot] = true;
        }
    }
    crate::dependents::mark_dependents(&reverse_edges, &mut needs).ok()?;
    Some(needs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        BlockId, CallableContractId, ContractId, CrashCause, EdgeId, IntegerSign, IntegerType,
        IntegerValue, MachineId, OperationId, PlaceId, ScalarQualificationSetId, StructuralFieldId,
        StructuralPlaceKind, StructuralTypeId, ValueId,
    };
    use terminal_psi::machines::body_slab::WaveBodyBuilder;
    use terminal_psi::{
        BindingRelevance, Block, BoundaryParameterKind, MachineContract, Operation,
        RegisterTargetApplicability, StructuralFieldDeclaration, StructuralMultiplicity,
        StructuralPlaceDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
        SuccessorEdge, TerminalAffineCleanupAction, TerminalIdentityIndex, TerminalMachineResult,
    };

    fn scalar_u64() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"))
    }

    fn scalar_bool() -> ScalarType {
        ScalarType::boolean_storage_type(1).expect("bool")
    }

    fn scalar_param(id: u64, scalar_type: ScalarType) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).expect("value id"),
            qualifications: ScalarQualificationSetId::ZERO,
            scalar_type,
            secrecy: Default::default(),
        }
    }

    fn pure_scalar_machine(id: u64, blocks: Vec<Block>) -> TerminalMachine {
        TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(id).expect("machine id"),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).expect("entry"),
            blocks: blocks.into(),
            contract: MachineContract {
                parameters: vec![scalar_param(1, scalar_u64())],
                parameter_order: vec![BoundaryParameterKind::Scalar],
                result: TerminalMachineResult::Scalar(scalar_param(10, scalar_u64())),
                ..MachineContract::empty(ContractId::new(id).expect("contract id"))
            },
        }
    }

    fn const_u64_op(op_id: u64, value_id: u64, literal: u64) -> Operation {
        Operation::unsuspended(
            OperationId::new(op_id).expect("op id"),
            OperationResult::Scalar(scalar_param(value_id, scalar_u64())),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(literal.into()),
            },
        )
    }

    fn return_block(block_id: u64, edge_id: u64, ops: Vec<Operation>, value_id: u64) -> Block {
        let mut block = Block::plain(
            BlockId::new(block_id).expect("block id"),
            Vec::new(),
            Terminator::Return {
                edge: EdgeId::new(edge_id).expect("edge id"),
                value: ValueId::new(value_id).expect("value id"),
                cleanup_actions: Default::default(),
            },
        );
        block.operations = ops.into();
        block
    }

    fn module_with_machines(machines: Vec<TerminalMachine>) -> TerminalModule {
        let mut module = TerminalModule::for_entry(MachineId::new(1).expect("entry"));
        module.machines = machines;
        module
    }

    #[test]
    fn scan_slab_matches_block_scan_bit_for_bit() {
        let pure_single =
            pure_scalar_machine(1, vec![return_block(1, 1, vec![const_u64_op(1, 2, 42)], 2)]);
        let mut branch_entry = Block::plain(
            BlockId::new(1).expect("b1"),
            Vec::new(),
            Terminator::Conditional {
                condition: ValueId::new(3).expect("cond"),
                when_true: SuccessorEdge {
                    edge: EdgeId::new(1).expect("e1"),
                    target: BlockId::new(2).expect("b2"),
                    arguments: Default::default(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    cleanup_actions: Default::default(),
                }
                .into(),
                when_false: SuccessorEdge {
                    edge: EdgeId::new(2).expect("e2"),
                    target: BlockId::new(3).expect("b3"),
                    arguments: Default::default(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    cleanup_actions: Default::default(),
                }
                .into(),
            },
        );
        branch_entry.operations = vec![
            const_u64_op(1, 2, 10),
            Operation::unsuspended(
                OperationId::new(2).expect("op2"),
                OperationResult::Scalar(scalar_param(3, scalar_bool())),
                OperationKind::IntegerLessThan {
                    left: ValueId::new(1).expect("v1"),
                    right: ValueId::new(2).expect("v2"),
                },
            ),
        ]
        .into();
        let branch_true = return_block(2, 3, Vec::new(), 1);
        let branch_false = return_block(3, 4, Vec::new(), 2);
        let pure_branch = pure_scalar_machine(2, vec![branch_entry, branch_true, branch_false]);

        let record_type = StructuralTypeId::new(1).expect("record type");
        let place_one = PlaceId::new(1).expect("p1");
        let place_two = PlaceId::new(2).expect("p2");
        let field_one = StructuralFieldId::new(1).expect("f1");
        let mut structural_block = Block::plain(
            BlockId::new(1).expect("b1"),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).expect("e1"),
                cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(place_two)].into(),
            },
        );
        structural_block.operations = vec![
            Operation::unsuspended(
                OperationId::new(1).expect("op1"),
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    StructuralOperationResult {
                        place: place_two,
                        structural_type: record_type,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: Default::default(),
                        projected_qualifications: Default::default(),
                        claims: Default::default(),
                        additional_input_qualifications: Default::default(),
                        qualification_establishments: Default::default(),
                    },
                )),
                OperationKind::EstablishZeroedStructural {},
            ),
            Operation::unsuspended(
                OperationId::new(2).expect("op2"),
                OperationResult::Scalar(scalar_param(1, scalar_u64())),
                OperationKind::Call {
                    callee: MachineId::new(1).expect("m1"),
                    arguments: vec![ValueId::new(1).expect("v1")].into(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    requirement_obligations: Default::default(),
                    crash_continuations: Default::default(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).expect("op3"),
                OperationResult::Unit,
                OperationKind::StructuralScalarFieldStore {
                    destination: place_one,
                    path: vec![StructuralPathSegment::RepresentationView {
                        structural_type: record_type,
                        stored_scalar: None,
                    }],
                    field: field_one,
                    value: ValueId::new(1).expect("v1"),
                    range_obligation: None,
                },
            ),
        ]
        .into();
        let structural_caller = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(3).expect("m3"),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![
                StructuralPlaceDeclaration {
                    id: place_one,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: place_two,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(1).expect("op1"),
                        structural_type: record_type,
                    },
                },
            ]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).expect("b1"),
            blocks: vec![structural_block].into(),
            contract: MachineContract {
                structural_parameters: vec![StructuralParameterDeclaration {
                    place: place_one,
                    position: 0,
                    structural_type: record_type,
                    multiplicity: StructuralMultiplicity::Affine,
                    access: StructuralAccess::MutableBorrow,
                    qualifications: Default::default(),
                    projected_qualifications: Default::default(),
                    additional_input_qualifications: Default::default(),
                }],
                parameter_order: vec![BoundaryParameterKind::Structural],
                result: TerminalMachineResult::Unit,
                ..MachineContract::empty(ContractId::new(3).expect("c3"))
            },
        };

        let mut module = module_with_machines(vec![pure_single, pure_branch, structural_caller]);
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: record_type,
                identity: TerminalIdentityIndex(1),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                quotient_carrier: None,
                scalar_restriction: None,
                requires: Vec::new(),
                shape: StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: field_one,
                        identity: TerminalIdentityIndex(1),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(scalar_u64()),
                        storage: None,
                        inline_carrier: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
            });

        let analyses = ModuleAnalyses::new_for_storage(&module, false).expect("analyses");
        let mut builder = WaveBodyBuilder::new(0);
        let spans: Vec<MachineBodySpan> = module
            .machines
            .iter()
            .map(|machine| builder.push_blocks(&machine.blocks))
            .collect();
        let slab = builder.finish();
        let mut scratch = MachineTileScratch::default();
        for (slot, machine) in module.machines.iter().enumerate() {
            let expected = *analyses.tiles().get(slot).expect("expected tile");
            let expected_callees: Vec<u32> = analyses.tiles().callees(slot).to_vec();
            let (mut actual, actual_edges) = analyses.tiles().scan_machine_in_slab(
                &mut scratch,
                &module,
                analyses.types(),
                machine,
                &slab,
                spans[slot],
            );
            actual.mark_recursive(expected.recursive);
            let actual_callees: Vec<u32> = actual_edges.iter().map(|(callee, _)| *callee).collect();
            assert_eq!(actual, expected, "MachineSummary mismatch for slot {slot}");
            assert_eq!(
                actual_callees, expected_callees,
                "callees mismatch for slot {slot}"
            );
        }
        assert!(
            analyses
                .tiles()
                .get(0)
                .expect("slot 0")
                .is_pure_scalar_tile()
        );
        assert!(
            analyses
                .tiles()
                .get(1)
                .expect("slot 1")
                .is_pure_scalar_tile()
        );
        assert!(
            !analyses
                .tiles()
                .get(2)
                .expect("slot 2")
                .is_pure_scalar_tile()
        );
    }

    #[test]
    fn pure_scalar_tile_accepts_pure_cfgs_and_rejects_non_pure_constructs() {
        let scan_one = |machine: TerminalMachine| -> bool {
            let module = module_with_machines(vec![machine]);
            let analyses = ModuleAnalyses::new_for_storage(&module, false).expect("analyses");
            let block_flag = analyses.tiles().get(0).expect("tile").is_pure_scalar_tile();
            let mut builder = WaveBodyBuilder::new(0);
            let span = builder.push_blocks(&module.machines[0].blocks);
            let slab = builder.finish();
            let mut scratch = MachineTileScratch::default();
            let (slab_summary, _) = analyses.tiles().scan_machine_in_slab(
                &mut scratch,
                &module,
                analyses.types(),
                &module.machines[0],
                &slab,
                span,
            );
            assert_eq!(
                slab_summary.is_pure_scalar_tile(),
                block_flag,
                "slab scan disagreed on pure_scalar_tile"
            );
            block_flag
        };

        // Positive: single-block pure scalar return.
        assert!(scan_one(pure_scalar_machine(
            1,
            vec![return_block(1, 1, vec![const_u64_op(1, 2, 7)], 2)],
        )));

        // Positive: pure scalar crash with empty frontier.
        assert!(scan_one(pure_scalar_machine(
            1,
            vec![Block::plain(
                BlockId::new(1).expect("b1"),
                Vec::new(),
                Terminator::Crash {
                    edge: EdgeId::new(1).expect("e1"),
                    cause: CrashCause::Trap,
                    site_guard: Default::default(),
                    frontier_lower_bound: Default::default(),
                },
            )],
        )));

        // Negative: Jump scalar arity mismatch must fail closed.
        assert!(!scan_one(pure_scalar_machine(
            1,
            vec![
                Block::plain(
                    BlockId::new(1).expect("b1"),
                    Vec::new(),
                    Terminator::Jump {
                        edge: EdgeId::new(1).expect("e1"),
                        target: BlockId::new(2).expect("b2"),
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        cleanup_actions: Default::default(),
                    },
                ),
                Block::plain(
                    BlockId::new(2).expect("b2"),
                    vec![scalar_param(2, scalar_u64())],
                    Terminator::Return {
                        edge: EdgeId::new(2).expect("e2"),
                        value: ValueId::new(2).expect("v2"),
                        cleanup_actions: Default::default(),
                    },
                ),
            ],
        )));

        // Negative: > 64 blocks must fail closed.
        let mut many_blocks = Vec::new();
        for index in 1..=65u64 {
            many_blocks.push(return_block(index, index, Vec::new(), 1));
        }
        assert!(!scan_one(pure_scalar_machine(1, many_blocks)));

        // Negative: AtomicFence must fail closed.
        assert!(!scan_one(pure_scalar_machine(
            1,
            vec![return_block(
                1,
                1,
                vec![Operation::unsuspended(
                    OperationId::new(1).expect("op1"),
                    OperationResult::Unit,
                    OperationKind::AtomicFence {
                        ordering: language_core::atomic::FenceOrdering::ReceivePublish,
                    },
                )],
                1,
            )],
        )));

        // Negative: Callable parameter must fail closed.
        let mut callable_param_machine =
            pure_scalar_machine(1, vec![return_block(1, 1, Vec::new(), 1)]);
        callable_param_machine.contract.parameters = vec![scalar_param(
            1,
            ScalarType::Callable(CallableContractId::new(1).expect("c1")),
        )];
        assert!(!scan_one(callable_param_machine));

        // Negative: Duplicate / non-ascending parameter ValueId must fail closed.
        let mut dup_param_machine = pure_scalar_machine(1, vec![return_block(1, 1, Vec::new(), 1)]);
        dup_param_machine.contract.parameters =
            vec![scalar_param(2, scalar_u64()), scalar_param(1, scalar_u64())];
        assert!(!scan_one(dup_param_machine));

        // Negative: assembly_verbatim must fail closed.
        let mut asm_machine = pure_scalar_machine(1, vec![return_block(1, 1, Vec::new(), 1)]);
        asm_machine.assembly_verbatim = true;
        assert!(!scan_one(asm_machine));

        // Negative: IntegerBitOp is outside goal-free/proof-bearing scalar leaf
        // rows (`record_payload_invalidations` records an opaque invalidation),
        // so it must fail closed to preserve exact Stage 06 write-frame parity.
        assert!(!scan_one(pure_scalar_machine(
            1,
            vec![return_block(
                1,
                1,
                vec![Operation::unsuspended(
                    OperationId::new(1).expect("op1"),
                    OperationResult::Scalar(scalar_param(2, scalar_u64())),
                    OperationKind::IntegerBitOp {
                        operation: semantic_vocabulary::ScalarBitOperation::TrailingZeros,
                        operand: ValueId::new(1).expect("v1"),
                    },
                )],
                2,
            )],
        )));

        // Negative: unreachable block in a multi-block pure-scalar CFG must fail
        // closed so `validate_graph` reachability parity holds.
        assert!(!scan_one(pure_scalar_machine(
            1,
            vec![
                return_block(1, 1, Vec::new(), 1),
                return_block(2, 2, Vec::new(), 1),
            ],
        )));

        // Negative: duplicate / non-ascending scalar operation result ValueId
        // must fail closed (`finish_index_literals` rejects duplicate IDs).
        assert!(!scan_one(pure_scalar_machine(
            1,
            vec![return_block(
                1,
                1,
                vec![
                    Operation::unsuspended(
                        OperationId::new(1).expect("op1"),
                        OperationResult::Scalar(scalar_param(2, scalar_u64())),
                        OperationKind::IntegerConstant {
                            value: semantic_vocabulary::IntegerValue::Unsigned(1),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(2).expect("op2"),
                        OperationResult::Scalar(scalar_param(2, scalar_u64())),
                        OperationKind::IntegerConstant {
                            value: semantic_vocabulary::IntegerValue::Unsigned(2),
                        },
                    ),
                ],
                2,
            )],
        )));

        // Negative: CallMachine (dynamic call) must fail closed.
        assert!(!scan_one(pure_scalar_machine(
            1,
            vec![return_block(
                1,
                1,
                vec![Operation::unsuspended(
                    OperationId::new(1).expect("op1"),
                    OperationResult::Unit,
                    OperationKind::CallMachine {
                        callee: ValueId::new(1).expect("v1"),
                        contract: CallableContractId::new(1).expect("c1"),
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        claim_transfers: Default::default(),
                        requirement_obligations: Default::default(),
                        crash_continuations: Default::default(),
                    },
                )],
                1,
            )],
        )));
    }
}
