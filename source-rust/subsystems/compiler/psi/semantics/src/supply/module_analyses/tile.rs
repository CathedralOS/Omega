//! Local facts over a single immutable version of each machine. Only compact
//! facts and call edges survive. Masks use physical block offsets, never block
//! IDs.
use super::{
    ModuleAnalyses, ReusableModuleAnalyses, StructuralTypeIndex, TerminalMachine, TerminalModule,
};
use terminal_psi::{OperationKind, StructuralArgument, StructuralPathSegment, Terminator};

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
    flags: u16,
    pub has_reference_parameters: bool,
    pub unresolved_call: bool,
    pub retains_result: bool,
    recursive: bool,
    local_masks: u8,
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

    fn mark_recursive(&mut self, recursive: bool) {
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
            let mut summary = scratch.scan(
                machine,
                ScanTypes {
                    types,
                    table: self,
                    defaults,
                    stable: &stable,
                },
                &mut record,
            );
            summary.local_masks = ((summary.flags
                & (MachineSummary::INITIAL_LIVE_VALID | MachineSummary::BLOCK_MASKS_VALID))
                >> 13) as u8;
            summary.unresolved_call = unresolved;
            if callee_claims || unresolved {
                summary.flags |= MachineSummary::CLAIMS_WORK;
            }
            callees.sort_unstable();
            callees.dedup_by(|next, previous| {
                if next.0 != previous.0 {
                    return false;
                }
                previous.1 |= next.1;
                true
            });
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

struct ScanTypes<'scan> {
    types: &'scan StructuralTypeIndex<'scan>,
    table: &'scan ModuleSummaryTable,
    defaults: &'scan [bool],
    stable: &'scan [semantic_vocabulary::BoundaryMachineId],
}
impl MachineTileScratch {
    fn scan(
        &mut self,
        machine: &TerminalMachine,
        inputs: ScanTypes<'_>,
        record: &mut impl FnMut(semantic_vocabulary::MachineId, bool),
    ) -> MachineSummary {
        let ScanTypes {
            types,
            table,
            defaults,
            stable,
        } = inputs;
        use semantic_vocabulary::ScalarType;
        use terminal_psi::StructuralAccess;
        let places = machine.structural_places.len();
        let blocks = machine.blocks.len();
        let small = places <= 64 && blocks <= 64;
        *self = Self::default();
        self.place_count = places.min(64) as u8;
        self.block_count = blocks.min(64) as u8;
        let mut summary = MachineSummary::default();
        let reaches = |id| {
            types
                .unique_position(id)
                .and_then(|slot| defaults.get(slot))
                .copied()
                != Some(false)
        };
        let mut default_work = false;
        let claims = |id| table.needs_claims(id);
        self.has_claims_walk = !machine.contract.entry_claims.is_empty()
            || !machine.block_entry_claims.is_empty()
            || !machine.content_entry_claims.is_empty()
            || !machine.loan_completions.is_empty();
        let mut declared = 0usize;
        if let Some(result) = machine.result.structural() {
            default_work |= reaches(result.structural_type)
                || !result.qualifications.is_empty()
                || !result.projected_qualifications.is_empty();
            self.has_claims_walk |= claims(result.structural_type);
            if types.contains_reference(result.structural_type) {
                summary.flags |= MachineSummary::RESULT_REF_WORK;
            }
        }
        let mut parameter = |parameter: &terminal_psi::StructuralParameterDeclaration| {
            declared += 1;
            self.has_sum_or_disp |= types.contains_sum_case(parameter.structural_type);
            default_work |= reaches(parameter.structural_type)
                || !parameter.qualifications.is_empty()
                || !parameter.projected_qualifications.is_empty();
            self.has_claims_walk |= claims(parameter.structural_type);
            if types.has_borrowed_storage(parameter.structural_type) {
                summary.flags |= MachineSummary::BORROWED_STORAGE;
                if parameter.access == StructuralAccess::Owned {
                    summary.flags |= MachineSummary::END_WORK;
                }
            }
        };
        machine
            .structural_parameters
            .iter()
            .for_each(&mut parameter);
        for block in &machine.blocks {
            for declaration in &block.structural_parameters {
                summary.has_reference_parameters |= declaration.access != StructuralAccess::Owned;
                parameter(declaration);
            }
        }
        let bool_result = machine.result.structural().is_some()
            && machine
                .parameters
                .iter()
                .any(|param| param.scalar_type == ScalarType::Boolean);
        let mut premises = machine
            .parameters
            .iter()
            .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)));
        let mut inline = small
            && places != 0
            && blocks <= summary.initial_live_words.len() * (64 / places)
            && !summary.has_reference_parameters;
        let bit = |place: semantic_vocabulary::PlaceId| {
            let index = place.get() - 1;
            (index < places as u64).then(|| 1u64 << index)
        };
        if small {
            summary.flags |= MachineSummary::BLOCK_MASKS_VALID;
        }
        for (slot, block) in machine.blocks.iter().enumerate() {
            let mask = if small { 1u64 << slot } else { u64::MAX };
            premises |= (bool_result && matches!(block.terminator, Terminator::Conditional { .. }))
                || block
                    .parameters
                    .iter()
                    .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)));
            if let Terminator::InvokeNoNormal {
                callee,
                static_reach_binding,
                ..
            } = &block.terminator
            {
                record(*callee, false);
                summary.flags |= MachineSummary::TERMINAL_CALL;
                if static_reach_binding.is_some() {
                    summary.flags |= MachineSummary::STATIC_REACH_BINDING;
                }
            }
            self.has_claims_walk |=
                visit_terminator_cleanup_callees(&block.terminator, |callee| record(callee, false));
            self.place_written = 0;
            self.place_borrowed = 0;
            inline &= block.id.get() == slot as u64 + 1;
            if inline {
                for declaration in &block.structural_parameters {
                    if let Some(mask) = bit(declaration.place) {
                        self.place_written |= mask;
                    } else {
                        inline = false;
                    }
                }
            }
            let mut scalar = true;
            for operation in &block.operations {
                if operation.static_reach_binding.is_some() {
                    summary.flags |= MachineSummary::STATIC_REACH_BINDING;
                }
                if operation
                    .result
                    .scalar_ref()
                    .is_some_and(|value| matches!(value.scalar_type, ScalarType::Callable(_)))
                {
                    premises = true;
                }
                if is_scalar_step(operation) {
                    continue;
                }
                scalar = false;
                let mut has_repr_view = false;
                visit_operation_inputs(&operation.kind, |root, path| {
                    if !has_repr_view
                        && path.iter().any(|segment| {
                            matches!(segment, StructuralPathSegment::RepresentationView { .. })
                        })
                    {
                        has_repr_view = true;
                    }
                    if inline {
                        if let Some(mask) = bit(root) {
                            self.place_borrowed |= mask & !self.place_written;
                        } else {
                            inline = false;
                        }
                    }
                });
                if has_repr_view {
                    summary.flags |= MachineSummary::REPRESENTATION_VIEW;
                }
                if matches!(operation.kind, OperationKind::EstablishZeroedStructural {}) {
                    summary.flags |= MachineSummary::ESTABLISH_ZEROED;
                }
                if matches!(
                    operation.kind,
                    OperationKind::EstablishActivationClaim { .. }
                        | OperationKind::EstablishElementView { .. }
                        | OperationKind::EstablishMutableElementView { .. }
                ) {
                    default_work = true;
                }
                if matches!(operation.kind, OperationKind::BorrowAt { .. }) {
                    summary.flags |= MachineSummary::NATIVE_ADDRESS;
                }
                if matches!(operation.kind, OperationKind::StoreStructuralField { .. }) {
                    summary.store_blocks |= mask;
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
                    && operation
                        .result
                        .as_structural()
                        .is_some_and(|result| types.has_borrowed_storage(result.structural_type))
                {
                    summary.retains_result = true;
                }
                if let OperationKind::BoundaryCall { boundary, .. } = &operation.kind {
                    self.has_claims_walk |= stable.binary_search(boundary).is_ok();
                    summary.flags |= MachineSummary::BOUNDARY;
                }
                if is_call {
                    summary.invocation_blocks |= mask;
                    summary.flags |= MachineSummary::END_WORK;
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
                    declared += 1;
                    self.has_sum_or_disp |= types.contains_sum_case(result.structural_type);
                    default_work |= reaches(result.structural_type)
                        || !result.qualifications.is_empty()
                        || !result.projected_qualifications.is_empty()
                        || ((is_call
                            || matches!(operation.kind, OperationKind::StructuralLeafCopy { .. }))
                            && types.has_borrowed_storage(result.structural_type));
                    self.has_claims_walk |=
                        !result.claims.is_empty() || claims(result.structural_type);
                    if inline {
                        if let Some(mask) = bit(result.place) {
                            self.place_written |= mask;
                        } else {
                            inline = false;
                        }
                    }
                    if types.has_borrowed_storage(result.structural_type) {
                        summary.flags |=
                            MachineSummary::BORROWED_STORAGE | MachineSummary::END_WORK;
                    }
                }
            }
            if inline {
                visit_terminator_storage_roots(&block.terminator, |root| {
                    if let Some(mask) = bit(root) {
                        self.place_borrowed |= mask & !self.place_written;
                    } else {
                        inline = false;
                    }
                });
                self.place_live_in[slot] = self.place_borrowed;
                let stride = 64 / places;
                summary.initial_live_words[slot / stride] |=
                    self.place_written << ((slot % stride) * places);
            }
            if scalar && small {
                summary.scalar_blocks |= mask;
            }
        }
        if declared != places {
            default_work = true;
            self.has_claims_walk = true;
            self.has_sum_or_disp = true;
        }
        if default_work {
            summary.flags |= MachineSummary::DEFAULT_WORK;
        }
        if self.has_dynamic_call {
            summary.flags |= MachineSummary::DYNAMIC_CALL;
            inline = false;
            summary.flags &= !MachineSummary::BLOCK_MASKS_VALID;
        }
        if self.has_claims_walk {
            summary.flags |= MachineSummary::CLAIMS_WORK;
        }
        if self.has_sum_or_disp {
            summary.flags |= MachineSummary::SUM_OR_DISPLACED;
        }
        if premises {
            summary.flags |= MachineSummary::SCALAR_PREMISES_NEEDED;
        }
        if inline && self.finish_initial_live(machine, &mut summary).is_some() {
            summary.flags |= MachineSummary::INITIAL_LIVE_VALID;
        }
        summary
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
                let mut valid = true;
                for target in block.terminator.successor_target_iter() {
                    let index = target.get() - 1;
                    if index < blocks as u64 {
                        self.place_live_out[slot] |= self.place_live_in[index as usize];
                    } else {
                        valid = false;
                    }
                }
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

fn visit_operation_inputs(
    kind: &OperationKind,
    mut visit: impl FnMut(semantic_vocabulary::PlaceId, &[StructuralPathSegment]),
) {
    let mut argument = |value: &StructuralArgument| visit(value.place, &value.path);
    match kind {
        OperationKind::CallUnit {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralScalar {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructural {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            structural_arguments,
            ..
        }
        | OperationKind::CallMachine {
            structural_arguments,
            ..
        }
        | OperationKind::BoundaryCall {
            structural_arguments,
            ..
        } => structural_arguments.iter().for_each(argument),
        OperationKind::PrimitiveScalarRead { source, path }
        | OperationKind::ReleaseReference { source, path }
        | OperationKind::StructuralLeafCopy { source, path } => visit(*source, path),
        OperationKind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => [gdt, task_state, scratch].into_iter().for_each(argument),
        OperationKind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            [gdt, scratch].into_iter().for_each(argument)
        }
        OperationKind::PackedIntegerBinary { left, right, .. }
        | OperationKind::PackedFloatBinary { left, right, .. }
        | OperationKind::MergeActivationClaim {
            lower: left,
            upper: right,
            ..
        } => [left, right].into_iter().for_each(argument),
        OperationKind::PackedIntegerTernary {
            a: first,
            b: second,
            c: third,
            ..
        }
        | OperationKind::PackedFloatTernary {
            a: first,
            b: second,
            c: third,
            ..
        } => [first, second, third].into_iter().for_each(argument),
        OperationKind::PackedIntegerUnary { source, .. }
        | OperationKind::PackedFloatUnary { source, .. }
        | OperationKind::UpgradeMutability { source }
        | OperationKind::StorageAddress { source }
        | OperationKind::StorageAlignment { source }
        | OperationKind::FixedArrayLength { source }
        | OperationKind::GlobalDescriptorTable { source, .. }
        | OperationKind::FxState { source, .. }
        | OperationKind::EstablishAccessReference { source, .. }
        | OperationKind::EstablishReference { source, .. }
        | OperationKind::ReleaseActivationClaim { source, .. }
        | OperationKind::SplitActivationClaim { source, .. }
        | OperationKind::MoveStructuralValue { source }
        | OperationKind::DecomposeStructuralValue { subject: source }
        | OperationKind::ByteSequenceLength { source }
        | OperationKind::ByteSequenceRead { source, .. }
        | OperationKind::ByteSequenceWrite {
            destination: source,
            ..
        }
        | OperationKind::ByteSequenceSubslice { source, .. }
        | OperationKind::EstablishElementView { source, .. }
        | OperationKind::EstablishMutableElementView { source, .. }
        | OperationKind::ElementViewLength { source }
        | OperationKind::ElementViewSubslice { source, .. }
        | OperationKind::ElementViewFixedArray { source, .. } => argument(source),
        OperationKind::ElementViewRead { source, path, .. }
        | OperationKind::ElementViewWrite {
            destination: source,
            path,
            ..
        } => {
            let selected_path = if path
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::RepresentationView { .. }))
            {
                path.as_slice()
            } else {
                source.path.as_slice()
            };
            visit(source.place, selected_path);
        }
        OperationKind::EstablishStructuralArray { elements } => elements.iter().for_each(argument),
        OperationKind::TransformContent {
            source, parents, ..
        } => {
            argument(source);
            parents.iter().for_each(argument);
        }
        OperationKind::EstablishRecord { fields }
        | OperationKind::EstablishStructuralCase { fields, .. } => {
            for field in fields {
                if let terminal_psi::RecordFieldValue::Structural(value) = &field.value {
                    argument(value);
                }
            }
        }
        OperationKind::StructuralByteSequenceFieldLength { source, path, .. }
        | OperationKind::StructuralByteSequenceFieldRead { source, path, .. }
        | OperationKind::MoveStructuralField { source, path, .. }
        | OperationKind::StructuralCaseMembership { source, path, .. }
        | OperationKind::AtomicAccess {
            place: source,
            path,
            ..
        }
        | OperationKind::StructuralByteSequenceFieldByteStore {
            destination: source,
            path,
            ..
        }
        | OperationKind::StructuralScalarFieldStore {
            destination: source,
            path,
            ..
        }
        | OperationKind::WriteOnlyPrimitiveStore {
            destination: source,
            path,
            ..
        } => visit(*source, path),
        OperationKind::StoreStructuralField {
            destination,
            path,
            value,
            ..
        } => {
            visit(*destination, path);
            visit(value.place, &value.path);
        }
        OperationKind::StructuralByteSequenceFieldStore {
            destination,
            path,
            source,
            ..
        }
        | OperationKind::StructuralByteViewFieldStore {
            destination,
            path,
            source,
            ..
        } => {
            visit(*destination, path);
            visit(*source, &[]);
        }
        OperationKind::ByteSequenceStore {
            destination,
            source,
            ..
        } => {
            visit(*destination, &[]);
            visit(*source, &[]);
        }
        OperationKind::StructuralCaseLeafCopy { source, .. }
        | OperationKind::BooleanStructuralField { source, .. }
        | OperationKind::ScalarStructuralField { source, .. } => visit(*source, &[]),
        OperationKind::EstablishByteSequenceConcatenation { left, right, .. }
        | OperationKind::ByteSequenceEqual { left, right } => {
            for operand in [left, right] {
                let projection = operand.storage_projection();
                visit(projection.root, projection.path);
            }
        }
        OperationKind::ByteSequencePredicate { operand, .. } => {
            let projection = operand.storage_projection();
            visit(projection.root, projection.path);
        }
        OperationKind::RegisterAccess { event, .. } => {
            if let terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. } = event {
                visit(*source, &[]);
            }
        }
        OperationKind::Call { .. }
        | OperationKind::CpuSupports { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::EstablishZeroedStructural {}
        | OperationKind::EstablishStructuralLocal {}
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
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
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicFence { .. } => {}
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
        )
}

use terminal_psi::{StructuralFieldType, StructuralTypeShape};
/// Compute, for each densely-indexed structural type, whether it or any
/// reachable child/referent/element type can carry a linear claim or is an
/// unmonomorphized type parameter. Returns `None` when structural types are
/// not densely indexed so callers fall back conservatively.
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
