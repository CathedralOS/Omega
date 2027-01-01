// Compilation from admitted Terminal Psi machines into dense fast-VM bytecode.

use super::*;

// Fast calls and edges copy plain record/sum descriptors and immutable
// shared byte-sequence or element-view descriptors (both borrowed and
// claim-free owned). Primitive borrows, scalar arrays, linear values,
// and mutable byte/view loans keep the full loan-binding path.
pub(super) fn classify_fast_parameter(
    compiled_program: &CompiledProgram,
    parameter: &terminal_psi::StructuralParameterDeclaration,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    program: &AdmittedTerminalProgram<'_>,
) -> Option<BorrowedParamKind> {
    if !parameter.projected_qualifications.is_empty() {
        return None;
    }
    let declaration = types.get(&parameter.structural_type)?;
    if parameter.access == StructuralAccess::Owned {
        if parameter.multiplicity == StructuralMultiplicity::Linear
            || types
                .scalar_array_leaf_shape(parameter.structural_type)
                .is_some()
        {
            return None;
        }
        let is_affine = parameter.multiplicity == StructuralMultiplicity::Affine;
        if !program_structural_type_is_claim_free(
            compiled_program,
            program,
            types,
            parameter.structural_type,
        ) {
            return None;
        }
        return match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => None,
            StructuralTypeShape::ByteSequence(_) => declaration
                .shape
                .is_borrowed_byte_carrier()
                .then_some(BorrowedParamKind::OwnedByteSequence { is_affine }),
            StructuralTypeShape::ElementView { .. } => {
                Some(BorrowedParamKind::OwnedElementView { is_affine })
            }
            StructuralTypeShape::Opaque | StructuralTypeShape::BorrowingOpaque { .. } => {
                Some(BorrowedParamKind::OwnedPlain { is_affine })
            }
            // Owned unrestricted composites are passed by value and must mint a
            // detached `opaque_identity` via `stage_owned_value_arguments` so
            // callee mutations, `ReleaseReference`, or return cleanup cannot
            // alias or prune the caller's live storage.
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                is_affine.then_some(BorrowedParamKind::OwnedPlain { is_affine: true })
            }
        };
    }
    if parameter.multiplicity != StructuralMultiplicity::Unrestricted {
        return None;
    }
    match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(_) => {
            if declaration.scalar_restriction.is_none()
                && parameter.qualifications.is_empty()
                && matches!(
                    parameter.access,
                    StructuralAccess::SharedBorrow
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                )
            {
                Some(BorrowedParamKind::PrimitiveLoan {
                    access: parameter.access,
                })
            } else {
                None
            }
        }
        StructuralTypeShape::ByteSequence(_) => {
            if parameter.access == StructuralAccess::SharedBorrow
                && declaration.shape.is_borrowed_byte_carrier()
            {
                Some(BorrowedParamKind::SharedByteSequence)
            } else {
                None
            }
        }
        StructuralTypeShape::ElementView { .. } => {
            if parameter.access == StructuralAccess::SharedBorrow {
                Some(BorrowedParamKind::SharedElementView)
            } else {
                None
            }
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => match parameter.access {
            StructuralAccess::SharedBorrow => Some(BorrowedParamKind::Plain),
            StructuralAccess::MutableBorrow if parameter.qualifications.is_empty() => {
                Some(BorrowedParamKind::MutablePlain)
            }
            StructuralAccess::MutableBorrow
            | StructuralAccess::Owned
            | StructuralAccess::WriteOnlyBorrow => None,
        },
    }
}

pub(super) fn program_structural_type_is_claim_free(
    compiled_program: &CompiledProgram,
    program: &AdmittedTerminalProgram<'_>,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    structural_type: StructuralTypeId,
) -> bool {
    let cache_slot = usize::try_from(structural_type.get().saturating_sub(1))
        .ok()
        .and_then(|pos| compiled_program.claim_free_type_states.get(pos));
    if let Some(slot) = cache_slot {
        match slot.load(std::sync::atomic::Ordering::Relaxed) {
            1 => return false,
            2 => return true,
            _ => {}
        }
    }
    let Ok(claim_roster) = program.claim_roster() else {
        return false;
    };
    let claim_lookup = |identity| types.get(&identity);
    let prepared = terminal_semantics::owned_structure::ClaimTypes::prepared(
        &claim_lookup,
        claim_roster.as_ref(),
    );
    let claim_free = structural_type_is_claim_free(Some(&prepared), structural_type);
    if let Some(slot) = cache_slot {
        slot.store(
            if claim_free { 2 } else { 1 },
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    claim_free
}

#[inline]
fn machine_or_block_structural_parameter<'a>(
    machine: &'a terminal_psi::TerminalMachine,
    body: crate::embedding::program::body_view::MachineBodyView<'a>,
    has_block_structural_params: bool,
    place: PlaceId,
) -> Option<&'a terminal_psi::StructuralParameterDeclaration> {
    if !has_block_structural_params {
        return machine
            .structural_parameters
            .iter()
            .find(|parameter| parameter.place == place);
    }
    body.structural_parameter(machine, place)
}

pub(super) fn can_fast_borrow_descriptor(
    machine: &terminal_psi::TerminalMachine,
    body: crate::embedding::program::body_view::MachineBodyView<'_>,
    has_block_structural_params: bool,
    place: PlaceId,
    expected_type: StructuralTypeId,
    requested: StructuralAccess,
) -> bool {
    if let Some(parameter) =
        machine_or_block_structural_parameter(machine, body, has_block_structural_params, place)
    {
        if parameter.structural_type != expected_type {
            return false;
        }
        if parameter.access != StructuralAccess::Owned {
            return parameter.multiplicity != StructuralMultiplicity::Linear
                && crate::storage::reference::access_covers(parameter.access, requested);
        }
        return parameter.multiplicity == StructuralMultiplicity::Unrestricted
            && requested == StructuralAccess::SharedBorrow;
    }
    if requested != StructuralAccess::SharedBorrow {
        return false;
    }
    machine
        .structural_place(place)
        .is_some_and(|declared| match declared.kind {
            semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { .. } => true,
            semantic_vocabulary::StructuralPlaceKind::OperationResult { producer, .. } => body
                .operation_by_id(producer)
                .and_then(|operation| {
                    operation
                        .result
                        .structural()
                        .map(|result| result.multiplicity)
                })
                .is_some_and(|multiplicity| multiplicity == StructuralMultiplicity::Unrestricted),
            semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
            | semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
            | semantic_vocabulary::StructuralPlaceKind::Result
            | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. }
            | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. } => false,
        })
}

impl AdmittedTerminalProgram<'_> {
    pub(crate) fn compiled_machine(
        &self,
        idx: usize,
    ) -> Result<&CompiledMachine, TerminalInterpretError> {
        self.compiled().ok_or_else(malformed)?.machine(self, idx)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct VmPoolEntryId(u32);

impl arena::NumericId for VmPoolEntryId {
    fn new(raw: u64) -> Option<Self> {
        u32::try_from(raw).ok().filter(|&value| value > 0).map(Self)
    }

    fn get(self) -> u64 {
        u64::from(self.0)
    }
}

pub(super) struct CompiledMachinePoolsBuilder {
    ops: arena::IdTable<VmPoolEntryId, CompiledOp>,
    op_charge_sites: arena::IdTable<VmPoolEntryId, (semantic_vocabulary::OperationId, u64)>,
    slot_indices: arena::IdTable<VmPoolEntryId, usize>,
    param_slots: arena::IdTable<VmPoolEntryId, (usize, ScalarType)>,
    structural_args: arena::IdTable<VmPoolEntryId, FastStructuralArg>,
    record_fields: arena::IdTable<VmPoolEntryId, (StructuralFieldId, usize, ScalarType)>,
    field_ids: arena::IdTable<VmPoolEntryId, StructuralFieldId>,
    domains: arena::IdTable<VmPoolEntryId, semantic_vocabulary::StructuralDomainId>,
    edge_rebinds: arena::IdTable<VmPoolEntryId, FastEdgeRebind>,
    places: arena::IdTable<VmPoolEntryId, PlaceId>,
    cleanups: arena::IdTable<VmPoolEntryId, FastCleanupAction>,
    structural_results: arena::IdTable<VmPoolEntryId, terminal_psi::StructuralOperationResult>,
}

impl CompiledMachinePoolsBuilder {
    fn new() -> Self {
        Self {
            ops: arena::IdTable::default(),
            op_charge_sites: arena::IdTable::default(),
            slot_indices: arena::IdTable::default(),
            param_slots: arena::IdTable::default(),
            structural_args: arena::IdTable::default(),
            record_fields: arena::IdTable::default(),
            field_ids: arena::IdTable::default(),
            domains: arena::IdTable::default(),
            edge_rebinds: arena::IdTable::default(),
            places: arena::IdTable::default(),
            cleanups: arena::IdTable::default(),
            structural_results: arena::IdTable::default(),
        }
    }

    fn range<T>(
        pool: &mut arena::IdTable<VmPoolEntryId, T>,
        iter: impl IntoIterator<Item = T>,
    ) -> VmPoolRange {
        let start = u32::try_from(pool.len()).expect("VM pool index fits in u32");
        for item in iter {
            let _ = pool.push(item);
        }
        let len = u32::try_from(pool.len() - start as usize).expect("VM pool length fits in u32");
        if len == 0 {
            VmPoolRange::EMPTY
        } else {
            VmPoolRange { start, len }
        }
    }

    fn push_slice<T: Copy>(
        pool: &mut arena::IdTable<VmPoolEntryId, T>,
        slice: &[T],
    ) -> VmPoolRange {
        if slice.is_empty() {
            return VmPoolRange::EMPTY;
        }
        let start = u32::try_from(pool.len()).expect("VM pool index fits in u32");
        for &item in slice {
            let _ = pool.push(item);
        }
        let len = u32::try_from(slice.len()).expect("VM pool length fits in u32");
        VmPoolRange { start, len }
    }

    fn push_structural_result(&mut self, result: terminal_psi::StructuralOperationResult) -> u32 {
        let index =
            u32::try_from(self.structural_results.len()).expect("VM structural result fits in u32");
        let _ = self.structural_results.push(result);
        index
    }

    fn finish(self) -> CompiledMachinePools {
        CompiledMachinePools {
            ops: std::sync::Arc::from(self.ops.into_values()),
            op_charge_sites: std::sync::Arc::from(self.op_charge_sites.into_values()),
            slot_indices: std::sync::Arc::from(self.slot_indices.into_values()),
            param_slots: std::sync::Arc::from(self.param_slots.into_values()),
            structural_args: std::sync::Arc::from(self.structural_args.into_values()),
            record_fields: std::sync::Arc::from(self.record_fields.into_values()),
            field_ids: std::sync::Arc::from(self.field_ids.into_values()),
            domains: std::sync::Arc::from(self.domains.into_values()),
            edge_rebinds: std::sync::Arc::from(self.edge_rebinds.into_values()),
            places: std::sync::Arc::from(self.places.into_values()),
            cleanups: std::sync::Arc::from(self.cleanups.into_values()),
            structural_results: std::sync::Arc::from(self.structural_results.into_values()),
        }
    }
}

// One scratch row per block for lowering and edge construction.
struct BlockPlan {
    scalar_parameters: Option<VmPoolRange>,
    operation_places: std::ops::Range<usize>,
    has_primitive_local: bool,
    retire: (VmPoolRange, bool),
}

impl CompiledProgram {
    pub(crate) fn compile(program: &AdmittedTerminalProgram<'_>) -> Self {
        let module = &*program.catalogs;

        // Build dense MachineId -> machine_idx table, plus sorted overflow for large IDs.
        let mut max_mid: u64 = 0;
        let mut overflow_machine_map = Vec::new();
        for m in &module.machines {
            if m.id.get() <= 65_536 {
                max_mid = max_mid.max(m.id.get());
            }
        }
        let mut dense_machine_map = vec![u32::MAX; max_mid as usize];
        for (machine_index, m) in module.machines.iter().enumerate() {
            if let Ok(pos) = usize::try_from(m.id.get() - 1)
                && pos < dense_machine_map.len()
            {
                dense_machine_map[pos] = machine_index as u32;
            } else {
                overflow_machine_map.push((m.id, machine_index));
            }
        }
        if overflow_machine_map.len() > 1 && !overflow_machine_map.is_sorted_by_key(|&(id, _)| id) {
            overflow_machine_map.sort_unstable_by_key(|&(id, _)| id);
        }

        let machine_count = module.machines.len();
        let mut machines = Vec::with_capacity(machine_count);
        machines.resize_with(machine_count, std::sync::OnceLock::new);
        let pure_scalar_states = (0..machine_count)
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect::<Vec<_>>();
        let borrowed_callable_states = (0..machine_count)
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect::<Vec<_>>();

        let mut max_type_id: u64 = 0;
        for declaration in &module.types.structural_types {
            if declaration.id.get() <= 65_536 {
                max_type_id = max_type_id.max(declaration.id.get());
            }
        }
        let claim_free_type_states = (0..max_type_id)
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect::<Vec<_>>();
        let plain_inline_type_states = (0..max_type_id)
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect::<Vec<_>>();

        let mut max_boundary_id: u64 = 0;
        for declaration in &module.interfaces.boundary_machines {
            if declaration.id.get() <= 65_536 {
                max_boundary_id = max_boundary_id.max(declaration.id.get());
            }
        }
        let boundary_check_states = (0..max_boundary_id)
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect::<Vec<_>>();
        let mut zeroed_storage_cache = Vec::with_capacity(max_type_id as usize);
        zeroed_storage_cache.resize_with(max_type_id as usize, std::sync::OnceLock::new);

        Self {
            machines: std::sync::Arc::from(machines),
            dense_machine_map: std::sync::Arc::from(dense_machine_map),
            overflow_machine_map: std::sync::Arc::from(overflow_machine_map),
            pure_scalar_states: std::sync::Arc::from(pure_scalar_states),
            borrowed_callable_states: std::sync::Arc::from(borrowed_callable_states),
            claim_free_type_states: std::sync::Arc::from(claim_free_type_states),
            plain_inline_type_states: std::sync::Arc::from(plain_inline_type_states),
            boundary_check_states: std::sync::Arc::from(boundary_check_states),
            zeroed_storage_cache: std::sync::Arc::from(zeroed_storage_cache),
        }
    }

    pub(crate) fn cached_zeroed_storage(
        &self,
        structural_type: StructuralTypeId,
        compute: impl FnOnce() -> Option<terminal_semantics::ZeroedStructuralStorage>,
    ) -> Option<std::sync::Arc<terminal_semantics::ZeroedStructuralStorage>> {
        let slot = usize::try_from(structural_type.get().saturating_sub(1))
            .ok()
            .and_then(|pos| self.zeroed_storage_cache.get(pos))?;
        slot.get_or_init(|| compute().map(std::sync::Arc::new))
            .clone()
    }

    #[inline]
    pub(crate) fn compiled_machine_if_ready(
        &self,
        machine_id: MachineId,
    ) -> Option<&CompiledMachine> {
        let machine_idx = self.machine_index(machine_id)?;
        self.machines
            .get(machine_idx)?
            .get()?
            .as_ref()
            .map(control::CheckedMachine::get)
    }

    #[inline]
    pub(crate) fn compiled_block_if_ready(
        &self,
        machine_id: MachineId,
        block_id: BlockId,
        body: crate::embedding::program::body_view::MachineBodyView<'_>,
    ) -> Option<(&CompiledMachine, &CompiledBlock)> {
        let compiled_machine = self.compiled_machine_if_ready(machine_id)?;
        let block_idx = compiled_machine.block_index(body, block_id)?;
        let compiled_block = compiled_machine.blocks.get(block_idx)?;
        Some((compiled_machine, compiled_block))
    }

    #[inline]
    pub(crate) fn structural_type_is_claim_free(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        structural_type: StructuralTypeId,
    ) -> bool {
        let cache_slot = usize::try_from(structural_type.get().saturating_sub(1))
            .ok()
            .and_then(|pos| self.claim_free_type_states.get(pos));
        if let Some(slot) = cache_slot {
            match slot.load(std::sync::atomic::Ordering::Relaxed) {
                1 => return false,
                2 => return true,
                _ => {}
            }
        }
        let types = program.structural_types();
        program_structural_type_is_claim_free(self, program, &types, structural_type)
    }

    fn boundary_check_flags(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
    ) -> u8 {
        let cache_slot = usize::try_from(declaration.id.get().saturating_sub(1))
            .ok()
            .and_then(|pos| self.boundary_check_states.get(pos));
        if let Some(slot) = cache_slot {
            let cached = slot.load(std::sync::atomic::Ordering::Relaxed);
            if (cached & 0b001) != 0 {
                return cached;
            }
        }
        let types = program.structural_types();
        let needs_non_observation =
            declaration.requires_checked_non_observation(|id| types.get(&id));
        let needs_checked_result = declaration.requires_checked_result(
            &program.catalogs.types.structural_domains,
            &program.catalogs.types.scalar_qualifications.domains,
        );
        let has_owned_non_unrestricted_param =
            declaration.structural_parameters.iter().any(|parameter| {
                parameter.access == StructuralAccess::Owned
                    && parameter.multiplicity != StructuralMultiplicity::Unrestricted
            });
        let flags = 0b001
            | (u8::from(needs_non_observation) << 1)
            | (u8::from(needs_checked_result) << 2)
            | (u8::from(has_owned_non_unrestricted_param) << 3);
        if let Some(slot) = cache_slot {
            slot.store(flags, std::sync::atomic::Ordering::Relaxed);
        }
        flags
    }

    #[inline]
    pub(crate) fn boundary_requires_checked_non_observation(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
    ) -> bool {
        (self.boundary_check_flags(program, declaration) & 0b010) != 0
    }

    #[inline]
    pub(crate) fn boundary_requires_checked_result(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
    ) -> bool {
        (self.boundary_check_flags(program, declaration) & 0b100) != 0
    }

    #[inline]
    pub(crate) fn boundary_has_owned_non_unrestricted_param(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
    ) -> bool {
        (self.boundary_check_flags(program, declaration) & 0b01000) != 0
    }

    fn cached_machine_flag(
        slot: &std::sync::atomic::AtomicU8,
        compute: impl FnOnce() -> bool,
    ) -> bool {
        match slot.load(std::sync::atomic::Ordering::Relaxed) {
            1 => return false,
            2 => return true,
            _ => {}
        }
        let eligible = compute();
        slot.store(
            if eligible { 2 } else { 1 },
            std::sync::atomic::Ordering::Relaxed,
        );
        eligible
    }

    pub(super) fn is_pure_scalar_callee(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        pure_scalar_state_index: usize,
    ) -> bool {
        Self::cached_machine_flag(&self.pure_scalar_states[pure_scalar_state_index], || {
            let machine = &program.catalogs.machines[pure_scalar_state_index];
            machine.structural_parameters.is_empty()
                && machine.entry_claims.is_empty()
                && machine.content_entry_claims.is_empty()
                && machine.block_entry_claims.is_empty()
                && matches!(
                    machine.result,
                    TerminalMachineResult::Scalar(_) | TerminalMachineResult::Unit
                )
                && machine
                    .parameters
                    .iter()
                    .all(|param| ScalarSlots::dense_index(param.id).is_some())
        })
    }

    pub(super) fn is_fast_structural_callee(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        types: &crate::embedding::program::ProgramDeclarations<
            '_,
            terminal_psi::StructuralTypeDeclaration,
        >,
        borrowed_callable_state_index: usize,
    ) -> bool {
        Self::cached_machine_flag(
            &self.borrowed_callable_states[borrowed_callable_state_index],
            || {
                let machine = &program.catalogs.machines[borrowed_callable_state_index];
                machine.entry_claims.is_empty()
                    && machine.content_entry_claims.is_empty()
                    && machine.block_entry_claims.is_empty()
                    && match &machine.result {
                        TerminalMachineResult::Unit | TerminalMachineResult::Scalar(_) => {
                            !machine.structural_parameters.is_empty()
                        }
                        TerminalMachineResult::Structural(signature) => {
                            signature.multiplicity != StructuralMultiplicity::Linear
                                && signature.projected_qualifications.is_empty()
                                && signature.reference_sources.is_empty()
                                && program_structural_type_is_claim_free(
                                    self,
                                    program,
                                    types,
                                    signature.structural_type,
                                )
                                && types.get(&signature.structural_type).is_some_and(|decl| {
                                    !matches!(decl.shape, StructuralTypeShape::Reference { .. })
                                })
                        }
                    }
                    && machine
                        .parameters
                        .iter()
                        .all(|param| ScalarSlots::dense_index(param.id).is_some())
                    && machine.structural_parameters.iter().all(|parameter| {
                        classify_fast_parameter(self, parameter, types, program).is_some()
                    })
            },
        )
    }

    /// Returns the compiled representation of `module.machines[idx]`,
    /// compiling it on first execution so short invocations (such as
    /// calling policies or layout policies) never compile unvisited machines.
    pub(super) fn machine(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        idx: usize,
    ) -> Result<&CompiledMachine, TerminalInterpretError> {
        self.machines
            .get(idx)
            .ok_or_else(malformed)?
            .get_or_init(|| self.translate(program, idx))
            .as_ref()
            .map(control::CheckedMachine::get)
            .ok_or_else(malformed)
    }

    pub(super) fn translate(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        idx: usize,
    ) -> Option<control::CheckedMachine> {
        let code = self.compile_machine(program, idx);
        control::CheckedMachine::check(&program.catalogs, idx, code)
    }

    pub(super) fn compile_machine(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        machine_index: usize,
    ) -> CompiledMachine {
        let module = &*program.catalogs;
        let machine = &module.machines[machine_index];
        let body =
            crate::embedding::program::body_view::machine_body_in_module(module, machine_index)
                .expect("admitted machine has body");
        let block_count = body.block_count();
        let types = program.structural_types();
        let mut needs_package_sites = false;
        let block_slots = BlockSlots::new(body);
        let find_block_index = |id| block_slots.lookup(id);
        let lookup_machine = |id: MachineId| -> Option<usize> { self.machine_index(id) };

        let mut pools = CompiledMachinePoolsBuilder::new();
        let mut has_primitive_locals = false;
        let mut primitive_local_places_vec: Vec<PlaceId> = Vec::new();
        let mut plans = Vec::with_capacity(block_count);
        let mut all_op_places = Vec::new();
        let mut has_block_structural_params = false;
        for block_index in 0..block_count {
            let block_fields = body
                .block_fields(block_index)
                .expect("block index within body");
            let parameter_start =
                u32::try_from(pools.param_slots.len()).expect("VM pool index fits");
            let mut all_dense = true;
            for parameter in block_fields.parameters {
                if let Some(slot) = ScalarSlots::dense_index(parameter.id) {
                    let _ = pools.param_slots.push((slot, parameter.scalar_type));
                } else {
                    all_dense = false;
                }
            }
            let parameter_length =
                u32::try_from(pools.param_slots.len() - parameter_start as usize)
                    .expect("VM pool len fits");
            let scalar_parameters = if parameter_length == 0 {
                VmPoolRange::EMPTY
            } else {
                VmPoolRange {
                    start: parameter_start,
                    len: parameter_length,
                }
            };
            let op_places_start = all_op_places.len();
            let mut primitive_local = false;
            let op_count = body.block_operation_count(block_index);
            for operation_index in 0..op_count {
                let op = body
                    .operation_at(block_index, operation_index)
                    .expect("operation index within block");
                needs_package_sites = needs_package_sites
                    || matches!(
                        &op.kind,
                        OperationKind::StructuralScalarFieldStore { path, .. }
                            if path
                                .iter()
                                .all(|segment| matches!(segment, StructuralPathSegment::Field(_)))
                    )
                    || matches!(
                        &op.kind,
                        OperationKind::PrimitiveScalarRead { path, .. } if matches!(path.len(), 1 | 2)
                    )
                    || matches!(&op.kind, OperationKind::EstablishRecord { .. })
                    || matches!(
                        &op.kind,
                        OperationKind::StructuralLeafCopy { path, .. } if path.len() <= 1
                    )
                    || matches!(&op.kind, OperationKind::StoreStructuralField { .. })
                    || matches!(&op.kind, OperationKind::MoveStructuralValue { .. });
                if let Some(result) = op.result.structural() {
                    all_op_places.push(result.place);
                    if matches!(op.kind, OperationKind::EstablishPrimitiveLocal { .. }) {
                        primitive_local = true;
                        has_primitive_locals = true;
                        primitive_local_places_vec.push(result.place);
                    }
                }
            }
            has_block_structural_params |= !block_fields.structural_parameters.is_empty();
            plans.push(BlockPlan {
                scalar_parameters: all_dense.then_some(scalar_parameters),
                operation_places: op_places_start..all_op_places.len(),
                has_primitive_local: primitive_local,
                retire: (VmPoolRange::EMPTY, false),
            });
        }
        let package_sites = if needs_package_sites {
            program.package_sites().ok()
        } else {
            None
        };

        // Without structural values there is nothing to retire. A single
        // returning block also has no incoming edge, even with locals.
        let single_returning_block = block_count == 1
            && matches!(
                body.terminator_tag_at(0),
                Some(
                    terminal_psi::machines::body_slab::TermTag::Return
                        | terminal_psi::machines::body_slab::TermTag::ReturnUnit
                        | terminal_psi::machines::body_slab::TermTag::ReturnStructural
                )
            );
        if (has_block_structural_params || !all_op_places.is_empty()) && !single_returning_block {
            let mut pred_offsets = vec![0u32; block_count + 1];
            for block_index in 0..block_count {
                body.visit_successor_targets(block_index, |target| {
                    if let Some(target_idx) = find_block_index(target) {
                        pred_offsets[target_idx + 1] += 1;
                    }
                });
            }
            for target_idx in 0..block_count {
                pred_offsets[target_idx + 1] += pred_offsets[target_idx];
            }
            let total_edges = pred_offsets[block_count] as usize;
            let mut pred_slots = vec![0u32; total_edges];
            for source_idx in 0..block_count {
                let source_u32 = u32::try_from(source_idx).expect("block index fits in u32");
                body.visit_successor_targets(source_idx, |target| {
                    if let Some(target_idx) = find_block_index(target) {
                        let write_idx = pred_offsets[target_idx] as usize;
                        pred_slots[write_idx] = source_u32;
                        pred_offsets[target_idx] = (write_idx + 1) as u32;
                    }
                });
            }
            pred_offsets.copy_within(0..block_count, 1);
            pred_offsets[0] = 0;
            let words_per_row = block_count.div_ceil(64);
            let mut can_reach = vec![0u64; block_count * words_per_row];
            for target_idx in 0..block_count {
                let row_offset = target_idx * words_per_row;
                let start = pred_offsets[target_idx] as usize;
                let end = pred_offsets[target_idx + 1] as usize;
                for &pred_u32 in &pred_slots[start..end] {
                    let pred_idx = pred_u32 as usize;
                    can_reach[row_offset + (pred_idx >> 6)] |= 1u64 << (pred_idx & 63);
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for target_idx in 0..block_count {
                    let start = pred_offsets[target_idx] as usize;
                    let end = pred_offsets[target_idx + 1] as usize;
                    if start == end {
                        continue;
                    }
                    let target_offset = target_idx * words_per_row;
                    for &pred_u32 in &pred_slots[start..end] {
                        let pred_idx = pred_u32 as usize;
                        if pred_idx == target_idx {
                            continue;
                        }
                        let pred_offset = pred_idx * words_per_row;
                        for word in 0..words_per_row {
                            let incoming = can_reach[pred_offset + word];
                            let slot = &mut can_reach[target_offset + word];
                            let next = *slot | incoming;
                            if next != *slot {
                                *slot = next;
                                changed = true;
                            }
                        }
                    }
                }
            }
            let mut structural_mask = vec![0u64; words_per_row];
            for (index, plan) in plans.iter().enumerate() {
                if !plan.operation_places.is_empty()
                    || body
                        .block_fields(index)
                        .is_some_and(|fields| !fields.structural_parameters.is_empty())
                {
                    structural_mask[index >> 6] |= 1u64 << (index & 63);
                }
            }
            let reaches = |from_idx: usize, to_idx: usize| -> bool {
                let row_offset = to_idx * words_per_row;
                (can_reach[row_offset + (from_idx >> 6)] & (1u64 << (from_idx & 63))) != 0
            };
            let dominators = (block_count > 1).then(|| body.dominators(machine.entry));
            let dom_positions: Vec<Option<usize>> = dominators
                .as_ref()
                .map(|tree| {
                    (0..block_count)
                        .map(|block_index| tree.position_of_slot(block_index))
                        .collect()
                })
                .unwrap_or_default();
            let mut pos_to_block: Vec<Option<usize>> = if dominators.is_some() {
                vec![None; block_count]
            } else {
                Vec::new()
            };
            if dominators.is_some() {
                for (block_index, &pos) in dom_positions.iter().enumerate() {
                    if let Some(pos) = pos
                        && pos < pos_to_block.len()
                    {
                        pos_to_block[pos] = Some(block_index);
                    }
                }
            }
            let mut dom_bits = vec![0u64; words_per_row];
            let mut retire = Vec::new();
            for block_index in 0..block_count {
                retire.clear();
                let mut retire_primitive_local = false;
                if reaches(block_index, block_index) {
                    let plan = &plans[block_index];
                    retire.extend_from_slice(&all_op_places[plan.operation_places.clone()]);
                    retire_primitive_local |= plan.has_primitive_local;
                }
                if let Some(dominators) = &dominators {
                    dom_bits.fill(0);
                    let mut cursor = dom_positions[block_index];
                    while let Some(pos) = cursor {
                        if let Some(dom_block_idx) = pos_to_block.get(pos).copied().flatten() {
                            dom_bits[dom_block_idx >> 6] |= 1u64 << (dom_block_idx & 63);
                        }
                        cursor = dominators.immediate_dominator_position(pos);
                    }
                    dom_bits[block_index >> 6] |= 1u64 << (block_index & 63);
                    let row_offset = block_index * words_per_row;
                    for word in 0..words_per_row {
                        let mut bits =
                            can_reach[row_offset + word] & structural_mask[word] & !dom_bits[word];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let other_idx = (word << 6) + bit;
                            if let Some(other_fields) = body.block_fields(other_idx) {
                                retire.extend(
                                    other_fields
                                        .structural_parameters
                                        .iter()
                                        .map(|parameter| parameter.place),
                                );
                            }
                            let plan = &plans[other_idx];
                            retire.extend_from_slice(&all_op_places[plan.operation_places.clone()]);
                            retire_primitive_local |= plan.has_primitive_local;
                        }
                    }
                }
                if retire.len() > 1 && !retire.windows(2).all(|pair| pair[0] < pair[1]) {
                    if !retire.is_sorted() {
                        retire.sort_unstable();
                    }
                    retire.dedup();
                }
                plans[block_index].retire = (
                    CompiledMachinePoolsBuilder::push_slice(&mut pools.places, &retire),
                    retire_primitive_local,
                );
            }
        }

        let mut loan_completion_ops_vec: Vec<semantic_vocabulary::OperationId> = machine
            .loan_completions
            .iter()
            .map(|completion| completion.operation)
            .collect();
        if loan_completion_ops_vec.len() > 1 {
            if !loan_completion_ops_vec.is_sorted() {
                loan_completion_ops_vec.sort_unstable();
            }
            loan_completion_ops_vec.dedup();
        }
        let loan_completion_ops: std::sync::Arc<[semantic_vocabulary::OperationId]> =
            std::sync::Arc::from(loan_completion_ops_vec);

        let mut qual_change_edges: Vec<EdgeId> = Vec::new();
        if !module.types.structural_qualification_changes.is_empty() {
            let changes = &module.types.structural_qualification_changes;
            let start = changes.partition_point(|change| change.machine < machine.id);
            for change in &changes[start..] {
                if change.machine != machine.id {
                    break;
                }
                if qual_change_edges.last() != Some(&change.edge) {
                    qual_change_edges.push(change.edge);
                }
            }
            if qual_change_edges.len() > 1 && !qual_change_edges.is_sorted() {
                qual_change_edges.sort_unstable();
                qual_change_edges.dedup();
            }
        }

        let return_type_is_claim_free = match &machine.result {
            TerminalMachineResult::Structural(signature) => program_structural_type_is_claim_free(
                self,
                program,
                &types,
                signature.structural_type,
            ),
            TerminalMachineResult::Unit | TerminalMachineResult::Scalar(_) => false,
        };
        let module_has_secret_storage = module
            .types
            .scalar_qualifications
            .primitives
            .iter()
            .any(|row| row.value_type.secrecy.is_secret())
            || module
                .types
                .scalar_qualifications
                .fields
                .iter()
                .any(|row| row.value_type.secrecy.is_secret());
        let machine_has_secrets = module_has_secret_storage
            || machine
                .contract
                .parameters
                .iter()
                .any(|parameter| parameter.secrecy.is_secret())
            || matches!(
                &machine.result,
                TerminalMachineResult::Scalar(value) if value.secrecy.is_secret()
            )
            || (0..block_count).any(|block_index| {
                let fields = body
                    .block_fields(block_index)
                    .expect("block index within body");
                fields
                    .parameters
                    .iter()
                    .any(|parameter| parameter.secrecy.is_secret())
                    || (0..body.block_operation_count(block_index)).any(|operation_index| {
                        let op = body
                            .operation_at(block_index, operation_index)
                            .expect("operation index within block");
                        op.result
                            .scalar()
                            .is_some_and(|value| value.secrecy.is_secret())
                            || matches!(
                                op.kind,
                                OperationKind::ScalarSelect { .. }
                                    | OperationKind::ScalarClassify { .. }
                                    | OperationKind::ScalarDeclassify { .. }
                                    | OperationKind::ReclassifyStorage { .. }
                            )
                    })
            });
        let mut compiled_blocks = Vec::with_capacity(block_count);
        for block_index in 0..block_count {
            let block_fields = body
                .block_fields(block_index)
                .expect("block index within body");
            let ops_start = u32::try_from(pools.ops.len()).expect("VM ops index fits in u32");
            let mut straight_line_op_units = Some(0u64);
            let op_count = body.block_operation_count(block_index);
            for operation_index in 0..op_count {
                let op = body
                    .operation_at(block_index, operation_index)
                    .expect("operation index within block");
                let compiled_op = if machine_has_secrets {
                    CompiledOp::Cold
                } else {
                    compile_op(
                        op.as_ref(),
                        machine,
                        body,
                        program,
                        module,
                        &types,
                        package_sites,
                        self,
                        has_block_structural_params,
                        &loan_completion_ops,
                        &lookup_machine,
                        &mut pools,
                    )
                };
                let op_units = terminal_work::WorkSchedule::CURRENT.operation_units(&op.kind);
                straight_line_op_units = if compiled_op.is_hot_straight_line() && op_units >= 1 {
                    straight_line_op_units.and_then(|total| total.checked_add(op_units))
                } else {
                    None
                };
                let _ = pools.ops.push(compiled_op);
                let _ = pools.op_charge_sites.push((op.id, op_units));
            }
            let ops_len =
                u32::try_from(pools.ops.len() - ops_start as usize).expect("VM ops len fits");
            let ops = if ops_len == 0 {
                VmPoolRange::EMPTY
            } else {
                VmPoolRange {
                    start: ops_start,
                    len: ops_len,
                }
            };

            let terminator = if machine_has_secrets || block_fields.assembly_exit.is_some() {
                CompiledTerminator::Cold
            } else {
                let block_terminator = body
                    .terminator_at(block_index)
                    .expect("block terminator exists");
                compile_terminator(
                    block_terminator.as_ref(),
                    machine,
                    body,
                    program,
                    self,
                    &qual_change_edges,
                    &types,
                    &find_block_index,
                    &plans,
                    has_primitive_locals,
                    return_type_is_claim_free,
                    &mut pools,
                )
            };
            let (retire_places, retire_has_primitive_locals) = plans[block_index].retire;
            compiled_blocks.push(CompiledBlock {
                ops,
                straight_line_op_units,
                terminator,
                retire_places,
                retire_has_primitive_locals,
            });
        }

        let primitive_local_places =
            CompiledMachinePoolsBuilder::push_slice(&mut pools.places, &primitive_local_places_vec);
        let scalar_params = CompiledMachinePoolsBuilder::range(
            &mut pools.param_slots,
            machine.parameters.iter().filter_map(|parameter| {
                Some((
                    ScalarSlots::dense_index(parameter.id)?,
                    parameter.scalar_type,
                ))
            }),
        );
        let structural_params = machine
            .structural_parameters
            .iter()
            .filter_map(|parameter| {
                Some((
                    parameter.place,
                    parameter.structural_type,
                    classify_fast_parameter(self, parameter, &types, program)?,
                ))
            })
            .collect::<Vec<_>>();

        let entry_block_idx = find_block_index(machine.entry).unwrap_or(0);
        CompiledMachine {
            block_slots,
            id: machine.id,
            entry_block_id: machine.entry,
            entry_block_idx,
            blocks: std::sync::Arc::from(compiled_blocks),
            scalar_params,
            structural_params: std::sync::Arc::from(structural_params),
            primitive_local_places,
            loan_completion_ops,
            pools: pools.finish(),
        }
    }

    #[inline]
    pub(crate) fn machine_index(&self, id: MachineId) -> Option<usize> {
        let pos = usize::try_from(id.get().checked_sub(1)?).ok()?;
        if let Some(&idx) = self.dense_machine_map.get(pos)
            && idx != u32::MAX
        {
            return Some(idx as usize);
        }
        let &(first, first_idx) = self.overflow_machine_map.first()?;
        if id < first {
            return None;
        }
        if id == first {
            return Some(first_idx);
        }
        let last_index = self.overflow_machine_map.len() - 1;
        if last_index == 0 {
            return None;
        }
        let (last, last_idx) = self.overflow_machine_map[last_index];
        if id > last {
            return None;
        }
        if id == last {
            return Some(last_idx);
        }
        if last_index <= 1 {
            return None;
        }
        let first_raw = first.get();
        let offset = (id.get() - first_raw) as usize;
        if last.get() - first_raw == last_index as u64 {
            return Some(self.overflow_machine_map[offset].1);
        }
        if offset < last_index && self.overflow_machine_map[offset].0 == id {
            return Some(self.overflow_machine_map[offset].1);
        }
        self.overflow_machine_map[1..last_index]
            .binary_search_by_key(&id, |&(candidate, _)| candidate)
            .ok()
            .map(|position| self.overflow_machine_map[position + 1].1)
    }
}

// An array can be the entire place or a field. Keep the path shape explicit:
// a field identity of zero is not a sentinel for the root.
fn indexed_array(
    path: &[StructuralPathSegment],
) -> Option<(Option<terminal_psi::TerminalIdentityIndex>, ValueId)> {
    match path {
        [StructuralPathSegment::RuntimeIndex { index, .. }] => Some((None, *index)),
        [
            StructuralPathSegment::Field(field),
            StructuralPathSegment::RuntimeIndex { index, .. },
        ] => Some((Some(*field), *index)),
        _ => None,
    }
}

fn array_type(
    root: &terminal_psi::StructuralTypeDeclaration,
    field: Option<terminal_psi::TerminalIdentityIndex>,
) -> Option<StructuralTypeId> {
    let Some(field) = field else {
        return Some(root.id);
    };
    let terminal_psi::StructuralTypeShape::Record { fields, .. } = &root.shape else {
        return None;
    };
    terminal_psi::live_field(fields, field)?
        .field_type
        .as_structural()
}

pub(super) fn compile_op(
    operation: &Operation,
    machine: &terminal_psi::TerminalMachine,
    body: crate::embedding::program::body_view::MachineBodyView<'_>,
    program: &AdmittedTerminalProgram<'_>,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    package_sites: Option<&terminal_semantics::packages::CheckedPackageSites>,
    compiled_program: &CompiledProgram,
    has_block_structural_params: bool,
    loan_completion_ops: &[semantic_vocabulary::OperationId],
    lookup_machine: &impl Fn(MachineId) -> Option<usize>,
    pools: &mut CompiledMachinePoolsBuilder,
) -> CompiledOp {
    if operation.suspension_crossing.is_some() {
        return CompiledOp::Cold;
    }
    let dense = ScalarSlots::dense_index;
    match &operation.kind {
        OperationKind::IntegerConstant { value } => {
            if let Some(res) = operation.result.scalar()
                && let Some(dst) = dense(res.id)
                && let Some(scalar_type) = res.scalar_type.as_integer()
                && scalar_type.admits(*value)
            {
                return CompiledOp::IntegerConstant {
                    dst,
                    scalar_type,
                    value: *value,
                };
            }
        }
        OperationKind::BooleanConstant { value } => {
            if let Some(res) = operation.result.scalar()
                && let ScalarType::BooleanBits(width) = res.scalar_type
                && let Some(dst) = dense(res.id)
            {
                return CompiledOp::BooleanConstant {
                    width,
                    dst,
                    value: *value,
                };
            }
        }
        OperationKind::BooleanNot { operand } => {
            if let Some(res) = operation.result.scalar()
                && let ScalarType::BooleanBits(width) = res.scalar_type
                && let (Some(dst), Some(src)) = (dense(res.id), dense(*operand))
            {
                return CompiledOp::BoolNot { width, dst, src };
            }
        }
        OperationKind::BooleanEqual { left, right } => {
            if let Some(res) = operation.result.scalar()
                && let ScalarType::BooleanBits(width) = res.scalar_type
                && let (Some(dst), Some(lhs), Some(rhs)) =
                    (dense(res.id), dense(*left), dense(*right))
            {
                return CompiledOp::BoolEq {
                    width,
                    dst,
                    lhs,
                    rhs,
                };
            }
        }
        OperationKind::IntegerEqual { left, right } => {
            if let Some(res) = operation.result.scalar()
                && let ScalarType::BooleanBits(width) = res.scalar_type
                && let (Some(dst), Some(lhs), Some(rhs)) =
                    (dense(res.id), dense(*left), dense(*right))
            {
                return CompiledOp::IntCmp {
                    width,
                    op: FastIntCmpOp::Eq,
                    dst,
                    lhs,
                    rhs,
                };
            }
        }
        OperationKind::IntegerLessThan { left, right } => {
            if let Some(res) = operation.result.scalar()
                && let ScalarType::BooleanBits(width) = res.scalar_type
                && let (Some(dst), Some(lhs), Some(rhs)) =
                    (dense(res.id), dense(*left), dense(*right))
            {
                return CompiledOp::IntCmp {
                    width,
                    op: FastIntCmpOp::Lt,
                    dst,
                    lhs,
                    rhs,
                };
            }
        }
        OperationKind::IntegerLessOrEqual { left, right } => {
            if let Some(res) = operation.result.scalar()
                && let ScalarType::BooleanBits(width) = res.scalar_type
                && let (Some(dst), Some(lhs), Some(rhs)) =
                    (dense(res.id), dense(*left), dense(*right))
            {
                return CompiledOp::IntCmp {
                    width,
                    op: FastIntCmpOp::Le,
                    dst,
                    lhs,
                    rhs,
                };
            }
        }
        OperationKind::IntegerBitwiseNot { operand } => {
            if let Some(res) = operation.result.scalar()
                && let Some(ty) = res.scalar_type.as_integer()
                && ty.bits().is_some_and(|b| b <= 128)
                && let (Some(dst), Some(src)) = (dense(res.id), dense(*operand))
            {
                return CompiledOp::IntBitNot { dst, src, ty };
            }
        }
        OperationKind::IntegerWiden { operand } => {
            if let Some(res) = operation.result.scalar()
                && let Some(dst_ty) = res.scalar_type.as_integer()
                && dst_ty.bits().is_some_and(|b| b <= 128)
                && let (Some(dst), Some(src)) = (dense(res.id), dense(*operand))
            {
                return CompiledOp::IntCast {
                    exact: false,
                    dst,
                    src,
                    dst_ty,
                    obligation: None,
                };
            }
        }
        OperationKind::IntegerExactCast {
            operand,
            obligation,
        } => {
            if let Some(res) = operation.result.scalar()
                && let Some(dst_ty) = res.scalar_type.as_integer()
                && dst_ty.bits().is_some_and(|b| b <= 128)
                && let (Some(dst), Some(src)) = (dense(res.id), dense(*operand))
            {
                return CompiledOp::IntCast {
                    exact: true,
                    dst,
                    src,
                    dst_ty,
                    obligation: Some(*obligation),
                };
            }
        }
        OperationKind::ExactIntegerAdd { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. } => {
            if let Some(fast) = compile_fast_int_binop(operation) {
                return fast;
            }
        }
        OperationKind::Call {
            callee,
            arguments,
            crash_continuations,
            ..
        } => {
            if crash_continuations.is_empty()
                && loan_completion_ops.binary_search(&operation.id).is_err()
                && let Some(callee_idx) = lookup_machine(*callee)
                && compiled_program.is_pure_scalar_callee(program, callee_idx)
                && let Some(arg_slots) = arguments
                    .iter()
                    .map(|a| dense(*a))
                    .collect::<Option<Vec<_>>>()
            {
                let callee_result = &module.machines[callee_idx].result;
                let dst = match (&operation.result, callee_result) {
                    (
                        terminal_psi::OperationResult::Scalar(res),
                        TerminalMachineResult::Scalar(expected),
                    ) if res.scalar_type == expected.scalar_type => {
                        let Some(slot) = dense(res.id) else {
                            return CompiledOp::Cold;
                        };
                        Some((slot, res.id))
                    }
                    (terminal_psi::OperationResult::Unit, TerminalMachineResult::Unit) => None,
                    _ => return CompiledOp::Cold,
                };
                return CompiledOp::PureScalarCall {
                    callee_idx,
                    args: CompiledMachinePoolsBuilder::range(&mut pools.slot_indices, arg_slots),
                    dst,
                };
            }
        }
        OperationKind::CallUnit {
            callee,
            structural_arguments,
            claim_transfers,
            crash_continuations,
            ..
        }
        | OperationKind::CallStructuralScalar {
            callee,
            structural_arguments,
            claim_transfers,
            crash_continuations,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            callee,
            structural_arguments,
            claim_transfers,
            crash_continuations,
            ..
        }
        | OperationKind::CallStructural {
            callee,
            structural_arguments,
            claim_transfers,
            crash_continuations,
            ..
        } => {
            let arguments =
                if let OperationKind::CallUnit { arguments, .. }
                | OperationKind::CallStructuralScalar { arguments, .. }
                | OperationKind::CallStructuralWithScalarArguments { arguments, .. } =
                    &operation.kind
                {
                    arguments.as_slice()
                } else {
                    &[]
                };
            if let Some(fast) = compile_fast_borrowed_call(
                FastBorrowedCallEnv {
                    operation,
                    machine,
                    module,
                    types,
                    program,
                    compiled_program,
                    loan_completion_ops,
                    lookup_machine,
                },
                FastBorrowedCallArgs {
                    callee: *callee,
                    arguments,
                    structural_arguments,
                    claim_transfers,
                    crash_continuations,
                },
                pools,
            ) {
                return fast;
            }
        }
        OperationKind::EstablishRecord { fields } => {
            if let Some(result) = operation.result.structural()
                && result.multiplicity != StructuralMultiplicity::Linear
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.qualification_establishments.is_empty()
                && result.claims.is_empty()
                && let Some(sites) = package_sites
                && let Some(decl) = types.get(&result.structural_type)
                && decl.quotient_carrier.is_none()
                && let StructuralTypeShape::Record {
                    fields: field_decls,
                    ..
                } = &decl.shape
            {
                let live_decls: Vec<_> = field_decls
                    .iter()
                    .filter(|field| !field.relevance.is_erased())
                    .collect();
                if fields.len() == live_decls.len() && !fields.is_empty() {
                    let mut compiled_fields = Vec::with_capacity(fields.len());
                    let mut all_plain_scalars = true;
                    for (binding, field_declaration) in fields.iter().zip(live_decls.iter()) {
                        if binding.field != field_declaration.id
                            || sites
                                .field_type(machine.id, operation.id, binding.field)
                                .is_some()
                            || sites
                                .repacked_field(machine.id, operation.id, binding.field)
                                .is_some()
                            || matches!(
                                field_declaration.field_type,
                                terminal_psi::StructuralFieldType::Atomic(_)
                                    | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                            )
                        {
                            all_plain_scalars = false;
                            break;
                        }
                        let Some(scalar_type) = field_declaration.field_type.scalar_type() else {
                            all_plain_scalars = false;
                            break;
                        };
                        if matches!(scalar_type, ScalarType::Callable(_)) {
                            all_plain_scalars = false;
                            break;
                        }
                        let operand = match &binding.value {
                            terminal_psi::RecordFieldValue::Scalar { value, .. }
                            | terminal_psi::RecordFieldValue::PendingScalar { value } => *value,
                            terminal_psi::RecordFieldValue::Structural(_)
                            | terminal_psi::RecordFieldValue::Uninitialized => {
                                all_plain_scalars = false;
                                break;
                            }
                        };
                        let Some(slot) = dense(operand) else {
                            all_plain_scalars = false;
                            break;
                        };
                        compiled_fields.push((binding.field, slot, scalar_type));
                    }
                    if all_plain_scalars {
                        return CompiledOp::FastEstablishScalarRecord {
                            place: result.place,
                            structural_type: result.structural_type,
                            is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                            fields: CompiledMachinePoolsBuilder::range(
                                &mut pools.record_fields,
                                compiled_fields,
                            ),
                        };
                    }
                    let has_overlay_fields = program
                        .target_layouts
                        .as_ref()
                        .is_some_and(|layouts| !layouts.overlay_fields.is_empty());
                    if !decl.owns_linear_claim
                        && !decl.shape.is_access_record()
                        && (!has_overlay_fields
                            || fields.iter().all(|field| {
                                !matches!(
                                    field.value,
                                    terminal_psi::RecordFieldValue::Uninitialized
                                )
                            }))
                        && let Some(plain_fields) = compile_plain_aggregate_fields(
                            compiled_program,
                            machine,
                            body,
                            types,
                            live_decls.iter().map(|&field| {
                                (
                                    field,
                                    crate::boundary::values::StructuralFieldNamespace::Member,
                                    None,
                                )
                            }),
                            fields,
                            result.multiplicity == StructuralMultiplicity::Affine,
                            Some((sites, operation.id)),
                            dense,
                        )
                    {
                        return CompiledOp::FastEstablishPlainRecord {
                            place: result.place,
                            structural_type: result.structural_type,
                            is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                            fields: plain_fields,
                        };
                    }
                }
            }
        }
        OperationKind::StructuralLeafCopy { source, path } => {
            if path.len() <= 1
                && let Some(result) = operation.result.structural()
                && matches!(
                    result.multiplicity,
                    StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                )
                && result.projected_qualifications.is_empty()
                && result.qualification_establishments.is_empty()
                && result.claims.is_empty()
                && let Some(sites) = package_sites
                && sites.projected_field(machine.id, operation.id).is_none()
                && terminal_semantics::quotients::quotient_copy_adaptation(
                    module, machine, operation,
                )
                .is_none()
                && let Some(expected_source_type) = machine.structural_place_type(*source)
                && let Some(decl) = types.get(&result.structural_type)
            {
                let parent_field = match path.as_slice() {
                    [] => {
                        if expected_source_type == result.structural_type {
                            Some(None)
                        } else {
                            None
                        }
                    }
                    [StructuralPathSegment::Field(field_id)] => {
                        if result.qualifications.is_empty()
                            && record_field_structural_type(types, expected_source_type, *field_id)
                                == Some(result.structural_type)
                        {
                            Some(Some(*field_id))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(parent_field) = parent_field {
                    let descriptor_kind = if decl.shape.is_borrowed_byte_carrier()
                        && can_fast_borrow_descriptor(
                            machine,
                            body,
                            has_block_structural_params,
                            *source,
                            expected_source_type,
                            StructuralAccess::SharedBorrow,
                        ) {
                        Some(FastDescriptorKind::ByteSequence)
                    } else if matches!(decl.shape, StructuralTypeShape::ElementView { .. })
                        && can_fast_borrow_descriptor(
                            machine,
                            body,
                            has_block_structural_params,
                            *source,
                            expected_source_type,
                            StructuralAccess::SharedBorrow,
                        )
                    {
                        Some(FastDescriptorKind::ElementView)
                    } else {
                        None
                    };
                    if let Some(kind) = descriptor_kind {
                        return CompiledOp::FastSharedDescriptorCopy {
                            source: *source,
                            expected_source_type,
                            field: parent_field,
                            result_place: result.place,
                            result_type: result.structural_type,
                            result_qualifications: CompiledMachinePoolsBuilder::push_slice(
                                &mut pools.domains,
                                &result.qualifications,
                            ),
                            is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                            kind,
                        };
                    }
                    if result.qualifications.is_empty()
                        && let Some(fields) =
                            plain_scalar_record_fields(types, result.structural_type, pools)
                    {
                        return CompiledOp::FastCopyScalarRecord {
                            source: *source,
                            expected_source_type,
                            parent_field,
                            result_place: result.place,
                            result_type: result.structural_type,
                            is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                            fields,
                        };
                    }
                    if result.multiplicity == StructuralMultiplicity::Unrestricted
                        && result.qualifications.is_empty()
                        && is_plain_inline_value_type(
                            compiled_program,
                            types,
                            result.structural_type,
                            0,
                        )
                    {
                        return CompiledOp::FastCopyPlainInline {
                            source: *source,
                            expected_source_type,
                            parent_field,
                            result_place: result.place,
                            result_type: result.structural_type,
                        };
                    }
                }
            }
        }
        OperationKind::StoreStructuralField {
            disposition,
            destination,
            path,
            field,
            value,
            ..
        } => {
            if operation.result == terminal_psi::OperationResult::Unit
                && value.access == StructuralAccess::Owned
                && value.path.is_empty()
                && value.place != *destination
                && machine.content_entry_claims.is_empty()
                && matches!(
                    disposition,
                    terminal_psi::StructuralStoreDisposition::Vacant
                        | terminal_psi::StructuralStoreDisposition::ReplaceDiscardable
                )
                && terminal_semantics::structural_store_value_admitted(
                    machine,
                    *types,
                    *disposition,
                    value.place,
                )
                && let Some(expected_source_type) = machine.structural_place_type(value.place)
                && let Some(expected_destination_type) = machine.structural_place_type(*destination)
                && let Some(source_mult) = place_multiplicity(machine, body, value.place)
                && source_mult != StructuralMultiplicity::Linear
                && package_sites.is_some_and(|sites| {
                    sites.projected_field(machine.id, operation.id).is_none()
                        && sites.stored_type(machine.id, operation.id).is_none()
                })
            {
                let Some((destination_is_affine, is_local)) =
                    machine_or_block_structural_parameter(
                        machine,
                        body,
                        has_block_structural_params,
                        *destination,
                    )
                    .filter(|parameter| {
                        matches!(
                            parameter.access,
                            StructuralAccess::Owned
                                | StructuralAccess::MutableBorrow
                                | StructuralAccess::WriteOnlyBorrow
                        ) && parameter.qualifications.is_empty()
                            && parameter.projected_qualifications.is_empty()
                    })
                    .map(|parameter| {
                        (
                            parameter.multiplicity == StructuralMultiplicity::Affine,
                            false,
                        )
                    })
                    .or_else(|| {
                        let (producer, _) = body.producing_operation(machine, *destination)?;
                        let result = producer.result.structural()?;
                        (result.place == *destination
                            && result.multiplicity != StructuralMultiplicity::Linear
                            && result.qualifications.is_empty()
                            && result.projected_qualifications.is_empty())
                        .then_some((
                            result.multiplicity == StructuralMultiplicity::Affine,
                            matches!(producer.kind, OperationKind::EstablishStructuralLocal {}),
                        ))
                    })
                else {
                    return CompiledOp::Cold;
                };
                let source_is_affine = source_mult == StructuralMultiplicity::Affine;
                let is_vacant = *disposition == terminal_psi::StructuralStoreDisposition::Vacant;
                let returns_references = machine
                    .result
                    .structural()
                    .is_some_and(|s| !s.reference_sources.is_empty());
                // A vacant local already owns its binding. Initializing its whole
                // value is a move, unless the constructor leaves holes whose
                // projected ownership must be reconstructed by the generic store.
                if is_vacant
                    && is_local
                    && destination_is_affine
                    && source_is_affine
                    && path.is_empty()
                    && field.is_none()
                    && expected_destination_type == expected_source_type
                    && !returns_references
                    && let Some((producer, _)) = body.producing_operation(machine, value.place)
                    && !producer
                        .kind
                        .constructor_fields()
                        .is_some_and(|(_, fields)| {
                            fields
                                .iter()
                                .any(|f| f.value == terminal_psi::RecordFieldValue::Uninitialized)
                        })
                    && is_plain_inline_value_type(compiled_program, types, expected_source_type, 0)
                {
                    return CompiledOp::FastMovePlainValue {
                        source: value.place,
                        target: PlainMoveTarget::VacantLocal(*destination),
                        structural_type: expected_source_type,
                    };
                }
                if let Some(fields) = plain_scalar_record_fields(types, expected_source_type, pools)
                {
                    let parent_field = match (path.as_slice(), field) {
                        ([], None) if expected_destination_type == expected_source_type => {
                            Some(None)
                        }
                        ([], Some(field_id)) => record_field_identity_and_structural_type(
                            types,
                            expected_destination_type,
                            *field_id,
                        )
                        .filter(|&(_, field_ty)| field_ty == expected_source_type)
                        .map(|(identity, _)| Some(identity)),
                        ([StructuralPathSegment::Field(identity)], None)
                            if record_field_structural_type(
                                types,
                                expected_destination_type,
                                *identity,
                            ) == Some(expected_source_type) =>
                        {
                            Some(Some(*identity))
                        }
                        _ => None,
                    };
                    if let Some(parent_field) = parent_field {
                        return CompiledOp::FastStoreScalarRecord {
                            destination: *destination,
                            expected_destination_type,
                            parent_field,
                            source: value.place,
                            expected_source_type,
                            is_vacant,
                            destination_is_affine,
                            source_is_affine,
                            fields,
                        };
                    }
                } else if !returns_references
                    && !(is_vacant && destination_is_affine)
                    && is_plain_inline_value_type(compiled_program, types, expected_source_type, 0)
                    && let Some(steps) = resolve_inline_store_steps(
                        types,
                        expected_destination_type,
                        path,
                        *field,
                        expected_source_type,
                        dense,
                    )
                {
                    return CompiledOp::FastStorePlainInline {
                        destination: *destination,
                        expected_destination_type,
                        steps,
                        source: value.place,
                        expected_source_type,
                        is_vacant,
                        source_is_affine,
                    };
                }
            }
        }
        OperationKind::ByteSequenceSubslice {
            source,
            start,
            end,
            length,
            ..
        } => {
            if source.path.is_empty()
                && let Some(result) = operation.result.structural()
                && matches!(
                    result.multiplicity,
                    StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                )
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.qualification_establishments.is_empty()
                && result.claims.is_empty()
                && machine.structural_place(result.place).is_some_and(|place| {
                    place.kind.as_operation_result() == Some((operation.id, result.structural_type))
                })
                && terminal_semantics::descriptor_results::descriptor_value_access_in(
                    *types,
                    result.structural_type,
                    result.multiplicity,
                ) == Some(StructuralAccess::SharedBorrow)
                && types
                    .get(&result.structural_type)
                    .is_some_and(|decl| decl.shape.is_borrowed_byte_view())
                && let Some(expected_source_type) = machine.structural_place_type(source.place)
                && can_fast_borrow_descriptor(
                    machine,
                    body,
                    has_block_structural_params,
                    source.place,
                    expected_source_type,
                    StructuralAccess::SharedBorrow,
                )
                && terminal_semantics::descriptor_reborrow_matches(
                    *types,
                    expected_source_type,
                    source.access,
                    Some(StructuralAccess::SharedBorrow),
                    result.structural_type,
                    StructuralAccess::SharedBorrow,
                )
                && let (Some(start_slot), Some(end_slot), Some(length_slot)) =
                    (dense(*start), dense(*end), dense(*length))
            {
                return CompiledOp::FastByteSequenceSubslice {
                    source: source.place,
                    expected_source_type,
                    start_slot,
                    end_slot,
                    length_slot,
                    result_place: result.place,
                    result_type: result.structural_type,
                    is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                };
            }
        }
        OperationKind::EstablishStructuralLocal {} => {
            if let Some(result) = operation.result.structural()
                && matches!(
                    result.multiplicity,
                    StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                )
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.claims.is_empty()
                && let Some(declaration) = types.get(&result.structural_type)
                && terminal_semantics::validate_vacant_structural_local_declaration(
                    declaration,
                    result,
                )
                .is_ok()
            {
                return CompiledOp::FastEstablishStructuralLocal {
                    place: result.place,
                    structural_type: result.structural_type,
                    is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                };
            }
        }
        OperationKind::ReleaseReference { source, path } => {
            if path.is_empty()
                && operation.result == terminal_psi::OperationResult::Unit
                && let Some(expected_type) = machine.structural_place_type(*source)
                && let Some(decl) = types.get(&expected_type)
            {
                let kind = if decl.shape.is_borrowed_byte_carrier() {
                    Some(FastDescriptorKind::ByteSequence)
                } else if matches!(decl.shape, StructuralTypeShape::ElementView { .. }) {
                    Some(FastDescriptorKind::ElementView)
                } else {
                    None
                };
                if let Some(kind) = kind {
                    let owns_unrestricted = body.producing_operation(machine, *source).is_some_and(
                        |(producer, produced_type)| {
                            produced_type == expected_type
                                && producer.result.structural().is_some_and(|result| {
                                    result.place == *source
                                        && result.structural_type == expected_type
                                        && result.multiplicity
                                            == StructuralMultiplicity::Unrestricted
                                })
                        },
                    );
                    let records_retired_home = machine
                        .result
                        .structural()
                        .is_some_and(|signature| !signature.reference_sources.is_empty())
                        && body.producing_operation(machine, *source).is_some();
                    return CompiledOp::FastReleaseDescriptor {
                        source: *source,
                        expected_type,
                        kind,
                        owns_unrestricted,
                        records_retired_home,
                    };
                }
            }
        }
        OperationKind::ByteSequenceLength { source } => {
            let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
            if source.path.is_empty()
                && crate::storage::reference::access_covers(
                    source.access,
                    StructuralAccess::SharedBorrow,
                )
                && let Some(res) = operation.result.scalar()
                && res.scalar_type == ScalarType::Integer(u64_type)
                && let Some(dst) = dense(res.id)
                && let Some(expected_type) = machine.structural_place_type(source.place)
                && can_fast_borrow_descriptor(
                    machine,
                    body,
                    has_block_structural_params,
                    source.place,
                    expected_type,
                    StructuralAccess::SharedBorrow,
                )
                && types.get(&expected_type).is_some_and(|decl| {
                    decl.shape.is_borrowed_byte_carrier()
                        || decl.shape.is_bounded_owned_byte_sequence()
                })
            {
                return CompiledOp::FastByteSequenceLength {
                    dst,
                    source: source.place,
                    expected_type,
                };
            }
        }
        OperationKind::ByteSequenceRead {
            source,
            index,
            length,
            ..
        } => {
            if source.path.is_empty()
                && crate::storage::reference::access_covers(
                    source.access,
                    StructuralAccess::SharedBorrow,
                )
                && let Some(res) = operation.result.scalar()
                && res.qualifications == Default::default()
                && let ScalarType::Integer(result_int_type) = res.scalar_type
                && result_int_type.sign() == IntegerSign::Unsigned
                && !result_int_type.is_address()
                && let Some(width) = match result_int_type.bits() {
                    Some(8) => Some(1u8),
                    Some(32) => Some(4u8),
                    Some(64) => Some(8u8),
                    _ => None,
                }
                && let (Some(dst), Some(index_slot), Some(length_slot)) =
                    (dense(res.id), dense(*index), dense(*length))
                && let Some(expected_type) = machine.structural_place_type(source.place)
                && can_fast_borrow_descriptor(
                    machine,
                    body,
                    has_block_structural_params,
                    source.place,
                    expected_type,
                    StructuralAccess::SharedBorrow,
                )
                && types.get(&expected_type).is_some_and(|decl| {
                    decl.shape.is_borrowed_byte_carrier()
                        || decl.shape.is_bounded_owned_byte_sequence()
                })
            {
                return CompiledOp::FastByteSequenceRead {
                    dst,
                    source: source.place,
                    expected_type,
                    index_slot,
                    length_slot,
                    result_int_type,
                    width,
                };
            }
        }
        OperationKind::ElementViewLength { source } => {
            let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
            if source.path.is_empty()
                && let Some(res) = operation.result.scalar()
                && res.scalar_type == ScalarType::Integer(u64_type)
                && let Some(dst) = dense(res.id)
                && let Some(expected_type) = machine.structural_place_type(source.place)
                && (source.access == StructuralAccess::WriteOnlyBorrow
                    || (crate::storage::reference::access_covers(
                        source.access,
                        StructuralAccess::SharedBorrow,
                    ) && can_fast_borrow_descriptor(
                        machine,
                        body,
                        has_block_structural_params,
                        source.place,
                        expected_type,
                        StructuralAccess::SharedBorrow,
                    )))
                && types.get(&expected_type).is_some_and(|decl| {
                    matches!(decl.shape, StructuralTypeShape::ElementView { .. })
                })
            {
                return CompiledOp::FastElementViewLength {
                    dst,
                    source: source.place,
                    expected_type,
                };
            }
        }
        OperationKind::PrimitiveScalarRead { source, path } => {
            if let [StructuralPathSegment::Field(field_identity)] = path.as_slice()
                && let Some(res) = operation.result.scalar()
                // Callable fields can retain a narrower bound descriptor. The
                // general read checks its route against the field contract.
                && !matches!(res.scalar_type, ScalarType::Callable(_))
                && let Some(dst) = dense(res.id)
                && package_sites
                    .is_some_and(|sites| sites.projected_field(machine.id, operation.id).is_none())
                && !matches!(
                    machine_or_block_structural_parameter(
                        machine,
                        body,
                        has_block_structural_params,
                        *source,
                    ),
                    Some(param) if param.access == StructuralAccess::WriteOnlyBorrow
                )
                && let Some(expected_type) = machine.structural_place_type(*source)
                && let Some(decl) = types.get(&expected_type)
                && let StructuralTypeShape::Record { fields, .. } = &decl.shape
                && let Some(field_declaration) = terminal_psi::live_field(fields, *field_identity)
                && !matches!(
                    field_declaration.field_type,
                    terminal_psi::StructuralFieldType::Atomic(_)
                        | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                )
                && field_declaration.field_type.scalar_type() == Some(res.scalar_type)
            {
                return CompiledOp::FastRecordFieldRead {
                    dst,
                    source: *source,
                    expected_type,
                    field: field_declaration.id,
                    scalar_type: res.scalar_type,
                };
            }
            if let Some((field_identity, index)) = indexed_array(path.as_slice())
                && let Some(res) = operation.result.scalar()
                && !matches!(res.scalar_type, ScalarType::Callable(_))
                && let Some(dst) = dense(res.id)
                && let Some(index_slot) = dense(index)
                && package_sites
                    .is_some_and(|sites| sites.projected_field(machine.id, operation.id).is_none())
                && !matches!(
                    machine_or_block_structural_parameter(
                        machine,
                        body,
                        has_block_structural_params,
                        *source,
                    ),
                    Some(param) if param.access == StructuralAccess::WriteOnlyBorrow
                )
                && let Some(expected_type) = machine.structural_place_type(*source)
                && let Some(decl) = types.get(&expected_type)
                && let Some(array_type) = array_type(decl, field_identity)
                && let Some(array_decl) = types.get(&array_type)
                && let StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(array_len),
                } = &array_decl.shape
                && let Some(element_decl) = types.get(element)
                && let StructuralTypeShape::PrimitiveScalar(element_scalar) = element_decl.shape
                && element_scalar == res.scalar_type
            {
                return CompiledOp::FastFixedArrayRead {
                    dst,
                    source: *source,
                    expected_type,
                    field_identity,
                    index_slot,
                    array_len: *array_len,
                    scalar_type: res.scalar_type,
                };
            }
        }
        OperationKind::WriteOnlyPrimitiveStore {
            destination,
            path,
            value,
            ..
        } => {
            if let Some((field_identity, index)) = indexed_array(path.as_slice())
                && matches!(operation.result, terminal_psi::OperationResult::Unit)
                && let Some(value_slot) = dense(*value)
                && let Some(index_slot) = dense(index)
                && let Some(param) = machine_or_block_structural_parameter(
                    machine,
                    body,
                    has_block_structural_params,
                    *destination,
                )
                && matches!(
                    param.access,
                    StructuralAccess::Owned
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                )
                && param.qualifications.is_empty()
                && param.projected_qualifications.is_empty()
                && param.additional_input_qualifications.is_empty()
                && machine.content_entry_claims.is_empty()
                && let Some(decl) = types.get(&param.structural_type)
                && let Some(array_type) = array_type(decl, field_identity)
                && let Some(array_decl) = types.get(&array_type)
                && let StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(array_len),
                } = &array_decl.shape
                && *array_len > 0
                && let Some(element_decl) = types.get(element)
                && let StructuralTypeShape::PrimitiveScalar(element_scalar) = element_decl.shape
                && !matches!(element_scalar, ScalarType::Callable(_))
            {
                let field_path;
                let probe_path: &[StructuralPathSegment] = if let Some(field) = field_identity {
                    field_path = [
                        StructuralPathSegment::Field(field),
                        StructuralPathSegment::FixedIndex(0),
                    ];
                    &field_path
                } else {
                    &[StructuralPathSegment::FixedIndex(0)]
                };
                if terminal_semantics::primitive_store_preserves_custody(
                    param.multiplicity,
                    false,
                    probe_path,
                ) && let Ok(plan) =
                    program.primitive_store_plan(machine.id, operation, *destination, probe_path)
                    && !plan.validates_utf8
                    && plan.restriction.is_none()
                {
                    return CompiledOp::FastFixedArrayStore {
                        destination: *destination,
                        expected_type: param.structural_type,
                        field_identity,
                        index_slot,
                        value_slot,
                        array_len: *array_len,
                        scalar_type: element_scalar,
                    };
                }
            }
        }
        OperationKind::StructuralScalarFieldStore {
            destination,
            path,
            field,
            value,
            ..
        } => {
            let static_field_path = path
                .iter()
                .all(|segment| matches!(segment, StructuralPathSegment::Field(_)));
            let dest_carrier = if let Some(param) = machine_or_block_structural_parameter(
                machine,
                body,
                has_block_structural_params,
                *destination,
            ) && matches!(
                param.access,
                StructuralAccess::Owned
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
            ) {
                Some((
                    param.structural_type,
                    param.qualifications.as_slice(),
                    param.projected_qualifications.as_slice(),
                ))
            } else if let Some((producer, declared_type)) =
                body.producing_operation(machine, *destination)
                && let Some(result) = producer.result.structural()
                && result.place == *destination
                && result.structural_type == declared_type
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
            {
                Some((result.structural_type, &[][..], &[][..]))
            } else {
                None
            };
            let target_record_type = dest_carrier.and_then(|(root_type, _, _)| {
                let mut current = root_type;
                for segment in path {
                    let StructuralPathSegment::Field(identity) = segment else {
                        return None;
                    };
                    current = record_field_structural_type(types, current, *identity)?;
                }
                Some(current)
            });
            if static_field_path
                && matches!(operation.result, terminal_psi::OperationResult::Unit)
                && let Some(value_slot) = dense(*value)
                && let Some(sites) = package_sites
                && sites.stored_field_type(machine.id, operation.id).is_none()
                && let Some((root_type, whole, projected)) = dest_carrier
                && let Some(record_type) = target_record_type
                && let Some(decl) = types.get(&record_type)
                && let StructuralTypeShape::Record { fields, .. } = &decl.shape
                && let Some(member) = terminal_psi::live_field_by_id(fields, *field)
                && fields
                    .iter()
                    .filter(|candidate| candidate.id == *field && !candidate.relevance.is_erased())
                    .take(2)
                    .count()
                    == 1
                && !matches!(
                    member.field_type,
                    terminal_psi::StructuralFieldType::Atomic(_)
                        | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                )
                && let Some(scalar_type) = member.field_type.scalar_type()
                && !matches!(scalar_type, ScalarType::Callable(_))
                && (whole.is_empty() && projected.is_empty()
                    || terminal_semantics::scalar_field_store_preserves_domain_content(
                        types.values(),
                        module.types.structural_domains.iter(),
                        &module.identities,
                        root_type,
                        whole,
                        projected,
                        path,
                        *field,
                    ))
                && (machine.content_entry_claims.is_empty()
                    || terminal_semantics::scalar_field_store_preserves_content(
                        types.values(),
                        module.types.structural_domains.iter(),
                        &module.identities,
                        root_type,
                        *destination,
                        machine.content_entry_claims.iter(),
                        path,
                        *field,
                    ))
            {
                return CompiledOp::FastRecordFieldStore {
                    destination: *destination,
                    expected_type: root_type,
                    path: path.as_slice().into(),
                    field: *field,
                    value_slot,
                    scalar_type,
                };
            }
        }
        OperationKind::EstablishScalarCase {
            result_case,
            fields,
        } => {
            if let Some(result) = operation.result.structural()
                && matches!(
                    result.multiplicity,
                    StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                )
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.claims.is_empty()
                && let Some(decl) = types.get(&result.structural_type)
                && decl.quotient_carrier.is_none()
                && let Some((common, cases)) = decl.shape.sum_members()
                && let Some(selected) = cases.iter().find(|case| case.id == *result_case)
            {
                let mut compiled_fields = Vec::with_capacity(fields.len());
                let mut field_iter = fields.iter();
                let mut all_plain = true;
                for (member, namespace) in common
                    .iter()
                    .filter(|field| {
                        !matches!(
                            field.field_type,
                            terminal_psi::StructuralFieldType::Erased { .. }
                        )
                    })
                    .map(|field| {
                        (
                            field,
                            crate::boundary::values::StructuralFieldNamespace::Member,
                        )
                    })
                    .chain(
                        selected
                            .fields
                            .iter()
                            .filter(|field| {
                                !(field.relevance.is_erased()
                                    && matches!(
                                        field.field_type,
                                        terminal_psi::StructuralFieldType::Erased { .. }
                                    ))
                            })
                            .map(|field| {
                                (
                                    field,
                                    crate::boundary::values::StructuralFieldNamespace::CasePayload,
                                )
                            }),
                    )
                {
                    let Some(binding) = field_iter.next() else {
                        all_plain = false;
                        break;
                    };
                    if binding.field != member.id || member.relevance.is_erased() {
                        all_plain = false;
                        break;
                    }
                    let terminal_psi::StructuralFieldType::Scalar(scalar_type) = member.field_type
                    else {
                        all_plain = false;
                        break;
                    };
                    if matches!(scalar_type, ScalarType::Callable(_)) {
                        all_plain = false;
                        break;
                    }
                    let Some(value_slot) = dense(binding.value) else {
                        all_plain = false;
                        break;
                    };
                    compiled_fields.push((namespace, member.id, value_slot, scalar_type));
                }
                if all_plain && field_iter.next().is_none() {
                    return CompiledOp::FastEstablishScalarCase {
                        place: result.place,
                        structural_type: result.structural_type,
                        result_case: *result_case,
                        is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                        fields: std::sync::Arc::from(compiled_fields),
                    };
                }
            }
        }
        OperationKind::EstablishZeroedStructural {} => {
            if let Some(result) = operation.result.structural()
                && matches!(
                    result.multiplicity,
                    StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                )
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.claims.is_empty()
                && !program
                    .target_layouts
                    .as_ref()
                    .is_some_and(|layouts| !layouts.overlay_fields.is_empty())
                && let Some(plan) = compile_zeroed_plan(types, result.structural_type)
            {
                return CompiledOp::FastEstablishZeroed {
                    place: result.place,
                    structural_type: result.structural_type,
                    is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                    plan,
                };
            }
        }
        OperationKind::EstablishStructuralCase {
            result_case,
            fields,
        } => {
            if let Some(result) = operation.result.structural()
                && matches!(
                    result.multiplicity,
                    StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                )
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.claims.is_empty()
                && let Some(decl) = types.get(&result.structural_type)
                && decl.quotient_carrier.is_none()
                && !decl.owns_linear_claim
                && let Some((common, cases)) = decl.shape.sum_members()
                && let Some(selected) = cases.iter().find(|case| case.id == *result_case)
            {
                let roster = common
                    .iter()
                    .filter(|field| {
                        !matches!(
                            field.field_type,
                            terminal_psi::StructuralFieldType::Erased { .. }
                        )
                    })
                    .map(|field| {
                        (
                            field,
                            crate::boundary::values::StructuralFieldNamespace::Member,
                            None,
                        )
                    })
                    .chain(
                        selected
                            .fields
                            .iter()
                            .filter(|field| {
                                !(field.relevance.is_erased()
                                    && matches!(
                                        field.field_type,
                                        terminal_psi::StructuralFieldType::Erased { .. }
                                    ))
                            })
                            .map(|field| {
                                (
                                    field,
                                    crate::boundary::values::StructuralFieldNamespace::CasePayload,
                                    Some(*result_case),
                                )
                            }),
                    );
                if let Some(plain_fields) = compile_plain_aggregate_fields(
                    compiled_program,
                    machine,
                    body,
                    types,
                    roster,
                    fields,
                    result.multiplicity == StructuralMultiplicity::Affine,
                    None,
                    dense,
                ) {
                    return CompiledOp::FastEstablishPlainCase {
                        place: result.place,
                        structural_type: result.structural_type,
                        result_case: *result_case,
                        is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                        fields: plain_fields,
                    };
                }
            }
        }
        OperationKind::MoveStructuralValue { source } => {
            if source.access == StructuralAccess::Owned
                && source.path.is_empty()
                && let Some(result) = operation.result.structural()
                && result.multiplicity == StructuralMultiplicity::Affine
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.qualification_establishments.is_empty()
                && result.claims.is_empty()
                && machine.structural_place_type(source.place) == Some(result.structural_type)
                && place_multiplicity(machine, body, source.place)
                    == Some(StructuralMultiplicity::Affine)
                && !machine_or_block_structural_parameter(
                    machine,
                    body,
                    has_block_structural_params,
                    source.place,
                )
                .is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
                && package_sites
                    .is_some_and(|sites| sites.projected_field(machine.id, operation.id).is_none())
                && is_plain_inline_value_type(compiled_program, types, result.structural_type, 0)
            {
                return CompiledOp::FastMovePlainValue {
                    source: source.place,
                    target: PlainMoveTarget::Result(result.place),
                    structural_type: result.structural_type,
                };
            }
        }
        OperationKind::EstablishScalarArray { elements } => {
            if let Some(result) = operation.result.structural()
                && result.multiplicity == StructuralMultiplicity::Unrestricted
                && result.claims.is_empty()
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.qualification_establishments.is_empty()
                && let Some((scalar_type, count)) =
                    types.scalar_array_leaf_shape(result.structural_type)
                && u64::try_from(elements.len()).ok() == Some(count)
                && let Some(element_slots) = elements
                    .iter()
                    .map(|element| dense(*element))
                    .collect::<Option<Vec<_>>>()
            {
                return CompiledOp::FastEstablishScalarArray {
                    place: result.place,
                    structural_type: result.structural_type,
                    scalar_type,
                    element_slots: CompiledMachinePoolsBuilder::range(
                        &mut pools.slot_indices,
                        element_slots,
                    ),
                };
            }
        }
        OperationKind::EstablishPrimitiveLocal { value, .. } => {
            if let Some(result) = operation.result.structural()
                && result.multiplicity == StructuralMultiplicity::Unrestricted
                && result.claims.is_empty()
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.qualification_establishments.is_empty()
                && machine.structural_place(result.place).is_some_and(|place| {
                    place.kind.as_operation_result() == Some((operation.id, result.structural_type))
                })
                && let Some(decl) = types.get(&result.structural_type)
                && decl.scalar_restriction.is_none()
                && let StructuralTypeShape::PrimitiveScalar(scalar_type) = decl.shape
                && let Some(value_slot) = dense(*value)
            {
                return CompiledOp::FastEstablishPrimitiveLocal {
                    place: result.place,
                    structural_type: result.structural_type,
                    value_slot,
                    scalar_type,
                };
            }
        }
        OperationKind::CpuSupports { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. }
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
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. }
        | OperationKind::AtomicFence { .. } => {}
    }
    CompiledOp::Cold
}

pub(super) struct FastBorrowedCallEnv<'a, F> {
    pub(super) operation: &'a Operation,
    pub(super) machine: &'a terminal_psi::TerminalMachine,
    pub(super) module: &'a terminal_psi::TerminalModule,
    pub(super) types: &'a crate::embedding::program::ProgramDeclarations<
        'a,
        terminal_psi::StructuralTypeDeclaration,
    >,
    pub(super) program: &'a AdmittedTerminalProgram<'a>,
    pub(super) compiled_program: &'a CompiledProgram,
    pub(super) loan_completion_ops: &'a [semantic_vocabulary::OperationId],
    pub(super) lookup_machine: &'a F,
}

#[derive(Clone, Copy)]
pub(super) struct FastBorrowedCallArgs<'a> {
    pub(super) callee: MachineId,
    pub(super) arguments: &'a [ValueId],
    pub(super) structural_arguments: &'a [terminal_psi::StructuralArgument],
    pub(super) claim_transfers: &'a [terminal_psi::ClaimTransfer],
    pub(super) crash_continuations: &'a [terminal_psi::CrashRouteBucket],
}

pub(super) fn compile_fast_borrowed_call<F: Fn(MachineId) -> Option<usize>>(
    env: FastBorrowedCallEnv<'_, F>,
    args: FastBorrowedCallArgs<'_>,
    pools: &mut CompiledMachinePoolsBuilder,
) -> Option<CompiledOp> {
    let FastBorrowedCallEnv {
        operation,
        machine: _machine,
        module,
        types,
        program,
        compiled_program,
        loan_completion_ops,
        lookup_machine,
    } = env;
    let FastBorrowedCallArgs {
        callee,
        arguments,
        structural_arguments,
        claim_transfers,
        crash_continuations,
    } = args;
    if !claim_transfers.is_empty()
        || !crash_continuations.is_empty()
        || loan_completion_ops.binary_search(&operation.id).is_ok()
    {
        return None;
    }
    let callee_idx = lookup_machine(callee)?;
    if !compiled_program.is_fast_structural_callee(program, types, callee_idx) {
        return None;
    }
    let callee_machine = &module.machines[callee_idx];
    let dst = match (&operation.result, &callee_machine.result) {
        (terminal_psi::OperationResult::Unit, TerminalMachineResult::Unit) => {
            FastCallDestination::Unit
        }
        (terminal_psi::OperationResult::Scalar(res), TerminalMachineResult::Scalar(expected))
            if res.scalar_type == expected.scalar_type =>
        {
            FastCallDestination::Scalar {
                slot: ScalarSlots::dense_index(res.id)?,
                id: res.id,
            }
        }
        (
            terminal_psi::OperationResult::Structural(res),
            TerminalMachineResult::Structural(expected),
        ) if res.structural_type == expected.structural_type
            && res.multiplicity == expected.multiplicity
            && res.multiplicity != StructuralMultiplicity::Linear
            && res.qualifications == expected.qualifications
            && res.projected_qualifications.is_empty()
            && res.qualification_establishments.is_empty()
            && res.claims.is_empty() =>
        {
            FastCallDestination::Structural(pools.push_structural_result((**res).clone()))
        }
        _ => return None,
    };
    if arguments.len() != callee_machine.parameters.len()
        || structural_arguments.len() != callee_machine.structural_parameters.len()
    {
        return None;
    }
    let scalar_args = arguments
        .iter()
        .map(|arg| ScalarSlots::dense_index(*arg))
        .collect::<Option<Vec<_>>>()?;
    let mut structural_args = Vec::with_capacity(structural_arguments.len());
    for (arg, parameter) in structural_arguments
        .iter()
        .zip(&callee_machine.structural_parameters)
    {
        let kind = classify_fast_parameter(compiled_program, parameter, types, program)?;
        if !arg.path.is_empty() || arg.access != parameter.access {
            return None;
        }
        if kind.is_affine_owned()
            && structural_args
                .iter()
                .any(|prev: &FastStructuralArg| prev.place == arg.place)
        {
            return None;
        }
        structural_args.push(FastStructuralArg {
            place: arg.place,
            expected_type: parameter.structural_type,
            required_qualifications: CompiledMachinePoolsBuilder::push_slice(
                &mut pools.domains,
                &parameter.qualifications,
            ),
            kind,
        });
    }
    // Reject calls where an affine owned source is also passed to another parameter.
    if structural_args.len() > 1 {
        for (index, arg) in structural_args.iter().enumerate() {
            if arg.kind.is_affine_owned()
                && structural_args
                    .iter()
                    .enumerate()
                    .any(|(other_index, other)| other_index != index && other.place == arg.place)
            {
                return None;
            }
        }
    }
    Some(CompiledOp::FastBorrowedCall {
        callee_idx,
        scalar_args: CompiledMachinePoolsBuilder::range(&mut pools.slot_indices, scalar_args),
        structural_args: CompiledMachinePoolsBuilder::range(
            &mut pools.structural_args,
            structural_args,
        ),
        dst,
    })
}

pub(super) fn compile_fast_cleanup_actions(
    actions: &[terminal_psi::TerminalAffineCleanupAction],
    pools: &mut CompiledMachinePoolsBuilder,
) -> Option<VmPoolRange> {
    if actions.is_empty() {
        return Some(VmPoolRange::EMPTY);
    }
    let mut compiled = Vec::with_capacity(actions.len());
    for action in actions {
        match action {
            terminal_psi::TerminalAffineCleanupAction::DiscardRoot(place) => {
                compiled.push(FastCleanupAction::DiscardRoot(*place));
            }
            terminal_psi::TerminalAffineCleanupAction::RetireHome(place) => {
                compiled.push(FastCleanupAction::RetireHome(*place));
            }
            terminal_psi::TerminalAffineCleanupAction::DiscardResidual(_)
            | terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_) => return None,
        }
    }
    Some(CompiledMachinePoolsBuilder::range(
        &mut pools.cleanups,
        compiled,
    ))
}

fn record_field_structural(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    record_type: StructuralTypeId,
    matches_field: impl Fn(&terminal_psi::StructuralFieldDeclaration) -> bool,
) -> Option<(terminal_psi::TerminalIdentityIndex, StructuralTypeId)> {
    let declaration = types.get(&record_type)?;
    if declaration.quotient_carrier.is_some() {
        return None;
    }
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    let field = fields
        .iter()
        .find(|candidate| matches_field(candidate) && !candidate.relevance.is_erased())?;
    let terminal_psi::StructuralFieldType::Structural(structural_type) = &field.field_type else {
        return None;
    };
    Some((field.identity, *structural_type))
}

pub(super) fn record_field_structural_type(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    record_type: StructuralTypeId,
    field_identity: terminal_psi::TerminalIdentityIndex,
) -> Option<StructuralTypeId> {
    record_field_structural(types, record_type, |candidate| {
        candidate.identity == field_identity
    })
    .map(|(_, structural_type)| structural_type)
}

pub(super) fn record_field_identity_and_structural_type(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    record_type: StructuralTypeId,
    field_id: StructuralFieldId,
) -> Option<(terminal_psi::TerminalIdentityIndex, StructuralTypeId)> {
    record_field_structural(types, record_type, |candidate| candidate.id == field_id)
}

pub(super) fn plain_scalar_record_fields(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    record_type: StructuralTypeId,
    pools: &mut CompiledMachinePoolsBuilder,
) -> Option<VmPoolRange> {
    let declaration = types.get(&record_type)?;
    if declaration.quotient_carrier.is_some() || declaration.owns_linear_claim {
        return None;
    }
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    let mut result = Vec::with_capacity(fields.len());
    for field in fields {
        if field.relevance.is_erased() {
            continue;
        }
        if matches!(
            field.field_type,
            terminal_psi::StructuralFieldType::Atomic(_)
                | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
        ) {
            return None;
        }
        let scalar_type = field.field_type.scalar_type()?;
        if matches!(scalar_type, ScalarType::Callable(_)) {
            return None;
        }
        result.push(field.id);
    }
    if result.is_empty() {
        return None;
    }
    Some(CompiledMachinePoolsBuilder::range(
        &mut pools.field_ids,
        result,
    ))
}

fn plain_u8_array_length(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    structural_type: StructuralTypeId,
) -> Option<u64> {
    let decl = types.get(&structural_type)?;
    if decl.quotient_carrier.is_some() || decl.owns_linear_claim {
        return None;
    }
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = &decl.shape
    else {
        return None;
    };
    if *length == 0 {
        return None;
    }
    let elem_decl = types.get(element)?;
    if elem_decl.scalar_restriction.is_some() {
        return None;
    }
    matches!(
        elem_decl.shape,
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(carrier))
            if carrier.bits() == Some(8)
                && !carrier.is_address()
                && carrier.sign() == IntegerSign::Unsigned
    )
    .then_some(*length)
}

fn is_zero_length_plain_scalar_array(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    element: StructuralTypeId,
    length: u64,
) -> bool {
    length == 0
        && types.get(&element).is_some_and(|elem| {
            elem.quotient_carrier.is_none()
                && !elem.owns_linear_claim
                && elem.scalar_restriction.is_none()
                && matches!(
                    elem.shape,
                    StructuralTypeShape::PrimitiveScalar(scalar)
                        if !matches!(scalar, ScalarType::Callable(_))
                )
        })
}

fn is_plain_inline_value_type(
    compiled_program: &CompiledProgram,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    structural_type: StructuralTypeId,
    depth: u8,
) -> bool {
    if depth >= 8 {
        return false;
    }
    let cache_slot = if depth == 0 {
        usize::try_from(structural_type.get().saturating_sub(1))
            .ok()
            .and_then(|pos| compiled_program.plain_inline_type_states.get(pos))
    } else {
        None
    };
    if let Some(slot) = cache_slot {
        match slot.load(std::sync::atomic::Ordering::Relaxed) {
            1 => return false,
            2 => return true,
            _ => {}
        }
    }
    let result = (|| {
        let Some(decl) = types.get(&structural_type) else {
            return false;
        };
        if decl.quotient_carrier.is_some() || decl.owns_linear_claim {
            return false;
        }
        let field_is_plain = |field: &terminal_psi::StructuralFieldDeclaration| {
            if field.relevance.is_erased()
                && matches!(
                    field.field_type,
                    terminal_psi::StructuralFieldType::Erased { .. }
                )
            {
                return true;
            }
            if field.relevance.is_erased() {
                return false;
            }
            match &field.field_type {
                terminal_psi::StructuralFieldType::Scalar(scalar) => {
                    !matches!(scalar, ScalarType::Callable(_))
                }
                terminal_psi::StructuralFieldType::IeeeFloat(_)
                | terminal_psi::StructuralFieldType::BoundedInteger(_)
                | terminal_psi::StructuralFieldType::RefinedScalar(_) => true,
                terminal_psi::StructuralFieldType::Structural(child) => {
                    is_plain_inline_value_type(compiled_program, types, *child, depth + 1)
                }
                terminal_psi::StructuralFieldType::ByteSequence(_)
                | terminal_psi::StructuralFieldType::PredicateByteSequence { .. }
                | terminal_psi::StructuralFieldType::Atomic(_)
                | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                | terminal_psi::StructuralFieldType::Erased { .. } => false,
            }
        };
        match &decl.shape {
            StructuralTypeShape::Record { fields, .. } => {
                !decl.shape.is_access_record() && fields.iter().all(field_is_plain)
            }
            StructuralTypeShape::Sum { cases } => cases
                .iter()
                .all(|case| case.fields.iter().all(field_is_plain)),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                fields.iter().all(field_is_plain)
                    && cases
                        .iter()
                        .all(|case| case.fields.iter().all(field_is_plain))
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                plain_u8_array_length(types, structural_type).is_some()
                    || is_zero_length_plain_scalar_array(types, *element, *length)
                    || (types.get(element).is_some_and(|elem| {
                        !matches!(elem.shape, StructuralTypeShape::PrimitiveScalar(_))
                    }) && is_plain_inline_value_type(
                        compiled_program,
                        types,
                        *element,
                        depth + 1,
                    ))
            }
            StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        }
    })();
    if let Some(slot) = cache_slot {
        slot.store(
            if result { 2 } else { 1 },
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    result
}

fn is_plain_inline_or_shared_bytes_type(
    compiled_program: &CompiledProgram,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    structural_type: StructuralTypeId,
    depth: u8,
) -> bool {
    if depth >= 8 {
        return false;
    }
    if depth == 0 && is_plain_inline_value_type(compiled_program, types, structural_type, 0) {
        return true;
    }
    let Some(decl) = types.get(&structural_type) else {
        return false;
    };
    if decl.quotient_carrier.is_some() || decl.owns_linear_claim {
        return false;
    }
    let field_is_allowed = |field: &terminal_psi::StructuralFieldDeclaration| {
        if field.relevance.is_erased()
            && matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::Erased { .. }
            )
        {
            return true;
        }
        if field.relevance.is_erased() {
            return false;
        }
        match &field.field_type {
            terminal_psi::StructuralFieldType::Scalar(scalar) => {
                !matches!(scalar, ScalarType::Callable(_))
            }
            terminal_psi::StructuralFieldType::IeeeFloat(_)
            | terminal_psi::StructuralFieldType::BoundedInteger(_)
            | terminal_psi::StructuralFieldType::RefinedScalar(_) => true,
            terminal_psi::StructuralFieldType::ByteSequence(carrier) => {
                carrier.is_shared_readable_view()
            }
            terminal_psi::StructuralFieldType::Structural(child) => {
                is_plain_inline_or_shared_bytes_type(compiled_program, types, *child, depth + 1)
            }
            terminal_psi::StructuralFieldType::PredicateByteSequence { .. }
            | terminal_psi::StructuralFieldType::Atomic(_)
            | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
            | terminal_psi::StructuralFieldType::Erased { .. } => false,
        }
    };
    match &decl.shape {
        StructuralTypeShape::ByteSequence(carrier) => carrier.is_shared_readable_view(),
        StructuralTypeShape::Record { fields, .. } => {
            !decl.shape.is_access_record() && fields.iter().all(field_is_allowed)
        }
        StructuralTypeShape::Sum { cases } => cases
            .iter()
            .all(|case| case.fields.iter().all(field_is_allowed)),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            fields.iter().all(field_is_allowed)
                && cases
                    .iter()
                    .all(|case| case.fields.iter().all(field_is_allowed))
        }
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } => {
            plain_u8_array_length(types, structural_type).is_some()
                || is_zero_length_plain_scalar_array(types, *element, *length)
                || (types.get(element).is_some_and(|elem| {
                    !matches!(elem.shape, StructuralTypeShape::PrimitiveScalar(_))
                }) && is_plain_inline_or_shared_bytes_type(
                    compiled_program,
                    types,
                    *element,
                    depth + 1,
                ))
        }
        StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => false,
    }
}

fn place_multiplicity(
    machine: &terminal_psi::TerminalMachine,
    body: crate::embedding::program::body_view::MachineBodyView<'_>,
    place: PlaceId,
) -> Option<StructuralMultiplicity> {
    machine_or_block_structural_parameter(machine, body, true, place)
        .map(|parameter| parameter.multiplicity)
        .or_else(|| {
            body.producing_operation(machine, place)
                .and_then(|(producer, _)| {
                    producer
                        .result
                        .structural()
                        .map(|result| result.multiplicity)
                })
        })
}

fn compile_zeroed_plan(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    structural_type: StructuralTypeId,
) -> Option<std::sync::Arc<PrecomputedZeroedPlan>> {
    let mut reachable = Vec::new();
    let mut seen = Vec::new();
    let mut pending = vec![structural_type];
    while let Some(type_id) = pending.pop() {
        if seen.contains(&type_id) {
            continue;
        }
        seen.push(type_id);
        let Some(declaration) = types.get(&type_id) else {
            continue;
        };
        reachable.push(declaration);
        match &declaration.shape {
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. }
            | StructuralTypeShape::Reference {
                referent: element, ..
            } => pending.push(*element),
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                for field in declaration.shape.fields() {
                    if let Some(child) = field.field_type.as_structural().or(field.inline_carrier) {
                        pending.push(child);
                    }
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
    }
    let storage =
        terminal_semantics::zeroed_structural_storage(reachable.into_iter(), structural_type, &[])?;
    let mut scalar_fields = Vec::new();
    let mut cases = Vec::new();
    for leaf in &storage.leaves {
        let storage_path: std::sync::Arc<[StructuralPathSegment]> = std::sync::Arc::from(
            crate::boundary::values::structural_storage_path(leaf.path()),
        );
        match leaf {
            terminal_semantics::ZeroedStructuralLeaf::RecordField {
                field, scalar_type, ..
            } => {
                let zero = TerminalScalarValue::zero(*scalar_type)?;
                scalar_fields.push((
                    storage_path,
                    crate::boundary::values::StructuralFieldNamespace::Member,
                    *field,
                    zero,
                ));
            }
            terminal_semantics::ZeroedStructuralLeaf::CaseField {
                field, scalar_type, ..
            } => {
                let zero = TerminalScalarValue::zero(*scalar_type)?;
                scalar_fields.push((
                    storage_path,
                    crate::boundary::values::StructuralFieldNamespace::CasePayload,
                    *field,
                    zero,
                ));
            }
            terminal_semantics::ZeroedStructuralLeaf::SumSelection {
                structural_type,
                case,
                ..
            } => {
                cases.push((storage_path, *structural_type, *case));
            }
            terminal_semantics::ZeroedStructuralLeaf::EmptyView { .. }
            | terminal_semantics::ZeroedStructuralLeaf::EmptyScalarArray { .. }
            | terminal_semantics::ZeroedStructuralLeaf::ByteArray { .. }
            | terminal_semantics::ZeroedStructuralLeaf::ArrayScalar { .. } => return None,
        }
    }
    let arrays: Vec<(std::sync::Arc<[StructuralPathSegment]>, StructuralTypeId)> = storage
        .arrays
        .into_iter()
        .map(|array| (std::sync::Arc::from(array.path), array.array_type))
        .collect();
    Some(std::sync::Arc::new(PrecomputedZeroedPlan {
        scalar_fields: std::sync::Arc::from(scalar_fields),
        cases: std::sync::Arc::from(cases),
        arrays: std::sync::Arc::from(arrays),
    }))
}

fn compile_plain_aggregate_fields<'a>(
    compiled_program: &CompiledProgram,
    machine: &terminal_psi::TerminalMachine,
    body: crate::embedding::program::body_view::MachineBodyView<'_>,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    roster: impl Iterator<
        Item = (
            &'a terminal_psi::StructuralFieldDeclaration,
            crate::boundary::values::StructuralFieldNamespace,
            Option<semantic_vocabulary::StructuralCaseId>,
        ),
    >,
    fields: &[terminal_psi::RecordFieldInitializer],
    result_is_affine: bool,
    package_site_check: Option<(
        &terminal_semantics::packages::CheckedPackageSites,
        semantic_vocabulary::OperationId,
    )>,
    dense: fn(ValueId) -> Option<usize>,
) -> Option<std::sync::Arc<[FastPlainFieldInit]>> {
    let mut compiled = Vec::with_capacity(fields.len());
    let mut structural_sources: Vec<(PlaceId, bool)> = Vec::new();
    let mut field_iter = fields.iter();
    for (declaration, namespace, case_id) in roster {
        let binding = field_iter.next()?;
        if binding.field != declaration.id || declaration.relevance.is_erased() {
            return None;
        }
        if let Some((sites, operation_id)) = package_site_check
            && (sites
                .field_type(machine.id, operation_id, binding.field)
                .is_some()
                || sites
                    .repacked_field(machine.id, operation_id, binding.field)
                    .is_some())
        {
            return None;
        }
        match &binding.value {
            terminal_psi::RecordFieldValue::Uninitialized if !result_is_affine => continue,
            terminal_psi::RecordFieldValue::Uninitialized => return None,
            terminal_psi::RecordFieldValue::Scalar { value: operand, .. }
            | terminal_psi::RecordFieldValue::PendingScalar { value: operand } => {
                if matches!(
                    declaration.field_type,
                    terminal_psi::StructuralFieldType::Atomic(_)
                        | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                ) {
                    return None;
                }
                let scalar_type = declaration.field_type.scalar_type()?;
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    return None;
                }
                let value_slot = dense(*operand)?;
                if matches!(
                    declaration.field_type,
                    terminal_psi::StructuralFieldType::Scalar(_)
                ) {
                    compiled.push(FastPlainFieldInit::Scalar {
                        namespace,
                        field: binding.field,
                        value_slot,
                        scalar_type,
                    });
                } else {
                    compiled.push(FastPlainFieldInit::RestrictedScalar {
                        namespace,
                        field: binding.field,
                        value_slot,
                        scalar_type,
                        restriction: declaration.field_type.clone(),
                    });
                }
            }
            terminal_psi::RecordFieldValue::Structural(argument) => {
                if argument.access != StructuralAccess::Owned || !argument.path.is_empty() {
                    return None;
                }
                if declaration
                    .field_type
                    .byte_sequence_carrier()
                    .is_some_and(|carrier| carrier.is_shared_readable_view())
                {
                    let source_type = machine.structural_place_type(argument.place)?;
                    if !types
                        .get(&source_type)
                        .is_some_and(|row| row.shape.is_shared_readable_byte_view())
                    {
                        return None;
                    }
                    let source_mult = place_multiplicity(machine, body, argument.place)?;
                    if source_mult == StructuralMultiplicity::Linear {
                        return None;
                    }
                    let source_is_affine = source_mult == StructuralMultiplicity::Affine;
                    if structural_sources.iter().any(|&(prev_place, prev_affine)| {
                        prev_place == argument.place && (source_is_affine || prev_affine)
                    }) {
                        return None;
                    }
                    structural_sources.push((argument.place, source_is_affine));
                    compiled.push(FastPlainFieldInit::ImmutableByteField {
                        namespace,
                        field: binding.field,
                        source: argument.place,
                        expected_type: source_type,
                        field_type: declaration.field_type.clone(),
                        source_is_affine,
                    });
                    continue;
                }
                let terminal_psi::StructuralFieldType::Structural(child_type) =
                    declaration.field_type
                else {
                    return None;
                };
                if machine.structural_place_type(argument.place) != Some(child_type) {
                    return None;
                }
                let is_shared_byte_desc = types
                    .get(&child_type)
                    .is_some_and(|row| row.shape.is_shared_readable_byte_view());
                let byte_len = if is_shared_byte_desc {
                    None
                } else {
                    plain_u8_array_length(types, child_type)
                        .and_then(|len| usize::try_from(len).ok())
                };
                if !is_shared_byte_desc
                    && byte_len.is_none()
                    && !is_plain_inline_or_shared_bytes_type(compiled_program, types, child_type, 0)
                {
                    return None;
                }
                let source_mult = place_multiplicity(machine, body, argument.place)?;
                if source_mult == StructuralMultiplicity::Linear {
                    return None;
                }
                let source_is_affine = source_mult == StructuralMultiplicity::Affine;
                if structural_sources.iter().any(|&(prev_place, prev_affine)| {
                    prev_place == argument.place && (source_is_affine || prev_affine)
                }) {
                    return None;
                }
                structural_sources.push((argument.place, source_is_affine));
                let mut path = Vec::with_capacity(if case_id.is_some() { 2 } else { 1 });
                if let Some(case) = case_id {
                    path.push(StructuralPathSegment::Case(case));
                }
                path.push(StructuralPathSegment::Field(declaration.identity));
                if is_shared_byte_desc {
                    compiled.push(FastPlainFieldInit::ImmutableByteDescriptor {
                        path: std::sync::Arc::from(path),
                        source: argument.place,
                        expected_type: child_type,
                        source_is_affine,
                    });
                } else if let Some(length) = byte_len {
                    compiled.push(FastPlainFieldInit::ByteArray {
                        path: std::sync::Arc::from(path),
                        source: argument.place,
                        expected_type: child_type,
                        length,
                        source_is_affine,
                    });
                } else {
                    compiled.push(FastPlainFieldInit::Structural {
                        path: std::sync::Arc::from(path),
                        source: argument.place,
                        expected_type: child_type,
                        source_is_affine,
                    });
                }
            }
        }
    }
    if field_iter.next().is_some() {
        return None;
    }
    Some(std::sync::Arc::from(compiled))
}

fn resolve_inline_store_steps(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    expected_target_type: StructuralTypeId,
    dense: fn(ValueId) -> Option<usize>,
) -> Option<std::sync::Arc<[FastStorePathStep]>> {
    let mut steps = Vec::with_capacity(path.len() + usize::from(field.is_some()));
    let mut current = root_type;
    for segment in path {
        let decl = types.get(&current)?;
        match segment {
            StructuralPathSegment::Field(identity) => {
                let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
                    return None;
                };
                let member = terminal_psi::live_field(fields, *identity)?;
                let terminal_psi::StructuralFieldType::Structural(next_type) = member.field_type
                else {
                    return None;
                };
                steps.push(FastStorePathStep::Field(*identity));
                current = next_type;
            }
            StructuralPathSegment::FixedIndex(index) => {
                let StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(array_len),
                } = &decl.shape
                else {
                    return None;
                };
                if *index >= *array_len {
                    return None;
                }
                steps.push(FastStorePathStep::FixedIndex(*index));
                current = *element;
            }
            StructuralPathSegment::RuntimeIndex { index, .. } => {
                let StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(array_len),
                } = &decl.shape
                else {
                    return None;
                };
                let index_slot = dense(*index)?;
                steps.push(FastStorePathStep::RuntimeIndex {
                    index_slot,
                    array_len: *array_len,
                });
                current = *element;
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. }
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::Referent => return None,
        }
    }
    if let Some(field_id) = field {
        let decl = types.get(&current)?;
        let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
            return None;
        };
        let member = terminal_psi::live_field_by_id(fields, field_id)?;
        let terminal_psi::StructuralFieldType::Structural(next_type) = member.field_type else {
            return None;
        };
        steps.push(FastStorePathStep::Field(member.identity));
        current = next_type;
    }
    if current != expected_target_type {
        return None;
    }
    Some(std::sync::Arc::from(steps))
}

pub(crate) fn structural_type_is_claim_free<
    'types,
    L: terminal_semantics::owned_structure::DeclarationLookup<'types>,
>(
    claim_types: Option<&terminal_semantics::owned_structure::ClaimTypes<'types, L>>,
    structural_type: StructuralTypeId,
) -> bool {
    claim_types.is_some_and(|prepared| {
        terminal_semantics::owned_structure::validate_complete_component_claims(
            prepared,
            structural_type,
            &[],
            &[],
            &mut [],
            &|_| None,
        )
        .is_ok()
    })
}

fn compile_fast_int_binop(operation: &Operation) -> Option<CompiledOp> {
    macro_rules! binop_cases {
        ($kind:expr; $($variant:ident($op:ident: $lhs:ident, $rhs:ident $(, $obl:ident)?)),+ $(,)?) => {
            binop_cases!(@chain $kind; $($variant($op: $lhs, $rhs $(, $obl)?)),+)
        };
        (@chain $kind:expr; $variant:ident($op:ident: $lhs:ident, $rhs:ident $(, $obl:ident)?)) => {
            if let OperationKind::$variant { $lhs, $rhs $(, $obl)? } = $kind {
                Some((FastIntBinOp::$op, *$lhs, *$rhs, binop_cases!(@obl $($obl)?)))
            } else {
                None
            }
        };
        (@chain $kind:expr; $variant:ident($op:ident: $lhs:ident, $rhs:ident $(, $obl:ident)?), $($rest:tt)+) => {
            if let OperationKind::$variant { $lhs, $rhs $(, $obl)? } = $kind {
                Some((FastIntBinOp::$op, *$lhs, *$rhs, binop_cases!(@obl $($obl)?)))
            } else {
                binop_cases!(@chain $kind; $($rest)+)
            }
        };
        (@obl) => { None };
        (@obl $obl:ident) => { Some(*$obl) };
    }
    let (op, left, right, obligation) = binop_cases!(
        &operation.kind;
        ExactIntegerAdd(ExactAdd: left, right, obligation),
        WrappingIntegerAdd(WrappingAdd: left, right),
        ExactIntegerSubtract(ExactSub: left, right, obligation),
        WrappingIntegerSubtract(WrappingSub: left, right),
        ExactIntegerMultiply(ExactMul: left, right, obligation),
        WrappingIntegerMultiply(WrappingMul: left, right),
        ExactIntegerDivide(ExactDiv: left, right, obligation),
        ExactIntegerRemainder(ExactRem: left, right, obligation),
        WrappingIntegerDivide(WrappingDiv: left, right, obligation),
        WrappingIntegerRemainder(WrappingRem: left, right, obligation),
        SaturatingIntegerDivide(SatDiv: left, right, obligation),
        SaturatingIntegerRemainder(SatRem: left, right, obligation),
        SaturatingIntegerAdd(SatAdd: left, right),
        SaturatingIntegerSubtract(SatSub: left, right),
        SaturatingIntegerMultiply(SatMul: left, right),
        IntegerBitwiseAnd(BitAnd: left, right),
        IntegerBitwiseOr(BitOr: left, right),
        IntegerBitwiseXor(BitXor: left, right),
        WrappingIntegerShiftLeft(WrapShl: value, count),
        WrappingIntegerShiftRight(WrapShr: value, count),
        ExactIntegerShiftLeft(ExactShl: value, count, obligation),
        ExactIntegerShiftRight(ExactShr: value, count, obligation),
    )?;
    Some(compile_int_binop(operation, op, left, right, obligation))
}

pub(super) fn compile_int_binop(
    operation: &Operation,
    op: FastIntBinOp,
    left: ValueId,
    right: ValueId,
    obligation: Option<ObligationId>,
) -> CompiledOp {
    if let Some(res) = operation.result.scalar()
        && let Some(ty) = res.scalar_type.as_integer()
        && ty.bits().is_some_and(|b| b <= 128)
        && let (Some(dst), Some(lhs), Some(rhs)) = (
            ScalarSlots::dense_index(res.id),
            ScalarSlots::dense_index(left),
            ScalarSlots::dense_index(right),
        )
    {
        CompiledOp::IntBinOp {
            op,
            dst,
            lhs,
            rhs,
            ty,
            obligation,
        }
    } else {
        CompiledOp::Cold
    }
}

fn compile_fast_edge(
    edge: EdgeId,
    target: BlockId,
    arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    cleanup_actions: &[terminal_psi::TerminalAffineCleanupAction],
    machine: &terminal_psi::TerminalMachine,
    body: crate::embedding::program::body_view::MachineBodyView<'_>,
    program: &AdmittedTerminalProgram<'_>,
    compiled_program: &CompiledProgram,
    qual_change_edges: &[EdgeId],
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    plans: &[BlockPlan],
    pools: &mut CompiledMachinePoolsBuilder,
) -> Option<FastEdge> {
    if !machine.block_entry_claims.is_empty() {
        return None;
    }
    let fast_cleanups = compile_fast_cleanup_actions(cleanup_actions, pools)?;
    let target_block = find_block_idx(target)?;
    let (retire_places, retire_has_primitive_locals) = plans[target_block].retire;
    let param_slots = plans[target_block].scalar_parameters?;
    let target_declaration = body.block_fields(target_block)?;
    if arguments.len() != target_declaration.parameters.len()
        || structural_arguments.len() != target_declaration.structural_parameters.len()
    {
        return None;
    }
    let arg_slots = arguments
        .iter()
        .map(|arg| ScalarSlots::dense_index(*arg))
        .collect::<Option<Vec<_>>>()?;

    if !structural_arguments.is_empty() && qual_change_edges.binary_search(&edge).is_ok() {
        return None;
    }
    let mut rebind_places = Vec::with_capacity(structural_arguments.len());
    for (arg, parameter) in structural_arguments
        .iter()
        .zip(target_declaration.structural_parameters)
    {
        let kind = classify_fast_parameter(compiled_program, parameter, types, program)?;
        if !arg.path.is_empty() || arg.access != parameter.access {
            return None;
        }
        rebind_places.push(FastEdgeRebind {
            arg_place: arg.place,
            param_place: parameter.place,
            expected_type: parameter.structural_type,
            required_qualifications: CompiledMachinePoolsBuilder::push_slice(
                &mut pools.domains,
                &parameter.qualifications,
            ),
            kind,
        });
    }
    if rebind_places.len() > 1 {
        for (index, rebind) in rebind_places.iter().enumerate() {
            if rebind.kind.is_affine_owned()
                && rebind_places
                    .iter()
                    .enumerate()
                    .any(|(other_index, other)| {
                        other_index != index && other.arg_place == rebind.arg_place
                    })
            {
                return None;
            }
        }
    }

    let has_self_rebind = param_slots
        .slice(pools.param_slots.values().as_slice())
        .iter()
        .enumerate()
        .any(|(param_position, &(param_slot, _))| {
            param_slot != arg_slots[param_position]
                && arg_slots[param_position + 1..].contains(&param_slot)
        });

    let retire_dense_mask = {
        let start = retire_places.start as usize;
        let end = start + retire_places.len as usize;
        compute_retire_dense_mask(&pools.places.as_slice()[start..end])
    };
    Some(FastEdge {
        edge,
        edge_units: 1,
        target_id: target,
        target_block_idx: target_block,
        arg_slots: CompiledMachinePoolsBuilder::range(&mut pools.slot_indices, arg_slots),
        param_slots,
        has_self_rebind,
        rebind_places: CompiledMachinePoolsBuilder::range(&mut pools.edge_rebinds, rebind_places),
        retire_places,
        retire_dense_mask,
        retire_has_primitive_locals,
        cleanup_actions: fast_cleanups,
        records_retired_homes: machine
            .result
            .structural()
            .is_some_and(|signature| !signature.reference_sources.is_empty()),
    })
}

fn compile_terminator(
    terminator: &Terminator,
    machine: &terminal_psi::TerminalMachine,
    body: crate::embedding::program::body_view::MachineBodyView<'_>,
    program: &AdmittedTerminalProgram<'_>,
    compiled_program: &CompiledProgram,
    qual_change_edges: &[EdgeId],
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_index: &impl Fn(BlockId) -> Option<usize>,
    plans: &[BlockPlan],
    has_primitive_locals: bool,
    return_type_is_claim_free: bool,
    pools: &mut CompiledMachinePoolsBuilder,
) -> CompiledTerminator {
    let terminator_units = terminal_work::WorkSchedule::CURRENT.terminator_units(terminator);
    let mut edge = |edge, target, arguments, structural_arguments, cleanup_actions| {
        let mut compiled = compile_fast_edge(
            edge,
            target,
            arguments,
            structural_arguments,
            cleanup_actions,
            machine,
            body,
            program,
            compiled_program,
            qual_change_edges,
            types,
            find_block_index,
            plans,
            pools,
        )?;
        compiled.edge_units = terminator_units;
        Some(compiled)
    };
    match terminator {
        Terminator::Jump {
            edge: edge_id,
            target,
            arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } => {
            if let Some(fast) = edge(
                *edge_id,
                *target,
                arguments,
                structural_arguments,
                cleanup_actions,
            ) {
                return CompiledTerminator::FastJump(fast);
            }
        }
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            if let Some(cond_slot) = ScalarSlots::dense_index(*condition)
                && let Some(true_edge) = edge(
                    when_true.edge,
                    when_true.target,
                    &when_true.arguments,
                    &when_true.structural_arguments,
                    &when_true.cleanup_actions,
                )
                && let Some(false_edge) = edge(
                    when_false.edge,
                    when_false.target,
                    &when_false.arguments,
                    &when_false.structural_arguments,
                    &when_false.cleanup_actions,
                )
            {
                return CompiledTerminator::FastConditional {
                    cond_slot,
                    when_true: true_edge,
                    when_false: false_edge,
                };
            }
        }
        Terminator::Return {
            edge,
            value,
            cleanup_actions,
            ..
        } => {
            if let Some(fast_cleanups) = compile_fast_cleanup_actions(cleanup_actions, pools)
                && let TerminalMachineResult::Scalar(expected) = &machine.result
                && let Some(value_slot) = ScalarSlots::dense_index(*value)
            {
                return CompiledTerminator::FastReturnScalar {
                    edge: *edge,
                    edge_units: terminator_units,
                    value_slot,
                    expected_type: expected.scalar_type,
                    has_primitive_locals,
                    cleanup_actions: fast_cleanups,
                };
            }
        }
        Terminator::ReturnUnit {
            edge,
            cleanup_actions,
            ..
        } => {
            if matches!(machine.result, TerminalMachineResult::Unit)
                && let Some(fast_cleanups) = compile_fast_cleanup_actions(cleanup_actions, pools)
            {
                return CompiledTerminator::FastReturnUnit {
                    edge: *edge,
                    edge_units: terminator_units,
                    has_primitive_locals,
                    cleanup_actions: fast_cleanups,
                };
            }
        }
        Terminator::ReturnStructural {
            edge,
            source,
            returned_claims,
            cleanup_actions,
            ..
        } => {
            if returned_claims.is_empty()
                && return_type_is_claim_free
                && let TerminalMachineResult::Structural(signature) = &machine.result
                && signature.multiplicity != StructuralMultiplicity::Linear
                && signature.projected_qualifications.is_empty()
                && signature.reference_sources.is_empty()
                && types.get(&signature.structural_type).is_some_and(|decl| {
                    !matches!(decl.shape, StructuralTypeShape::Reference { .. })
                })
                && let Some(fast_cleanups) = compile_fast_cleanup_actions(cleanup_actions, pools)
                && !fast_cleanups
                    .slice(pools.cleanups.values().as_slice())
                    .iter()
                    .any(|action| match action {
                        FastCleanupAction::DiscardRoot(place)
                        | FastCleanupAction::RetireHome(place) => *place == *source,
                    })
            {
                return CompiledTerminator::FastReturnStructural {
                    edge: *edge,
                    edge_units: terminator_units,
                    source: *source,
                    expected_type: signature.structural_type,
                    expected_qualifications: CompiledMachinePoolsBuilder::push_slice(
                        &mut pools.domains,
                        &signature.qualifications,
                    ),
                    multiplicity: signature.multiplicity,
                    has_primitive_locals,
                    cleanup_actions: fast_cleanups,
                };
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => {}
    }
    CompiledTerminator::Cold
}

#[cfg(test)]
mod startup_tests {
    use super::*;
    use crate::engine::calls::frames::tests::{empty_program, publish_fixture};

    fn machines() -> crate::TerminalProgram<'static> {
        let mut program = empty_program();
        let module = std::sync::Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut();
        for number in 2..=512 {
            let mut machine = module.machines[0].clone();
            machine.id = MachineId::new(number).unwrap();
            machine.contract.id = semantic_vocabulary::ContractId::new(number).unwrap();
            module.machines.push(machine);
        }
        publish_fixture(&program)
    }

    fn lower(
        compiled: &CompiledProgram,
        program: &AdmittedTerminalProgram<'_>,
        workers: usize,
    ) -> Result<(), (usize, TerminalInterpretError)> {
        // Join contiguous chunks in module order, regardless of which worker
        // reaches the verifier first.
        let count = program.catalogs.machines.len();
        let width = count.div_ceil(workers);
        std::thread::scope(|scope| {
            let handles = (0..count)
                .step_by(width)
                .map(|start| {
                    scope.spawn(move || {
                        for index in start..(start + width).min(count) {
                            compiled
                                .machine(program, index)
                                .map_err(|error| (index, error))?;
                        }
                        Ok(())
                    })
                })
                .collect::<Vec<_>>();
            for handle in handles {
                handle.join().unwrap()?;
            }
            Ok(())
        })
    }

    #[test]
    fn concurrent_machine_lowering_preserves_execution_and_first_refusal() {
        for workers in [1, 4] {
            let program = machines();
            lower(
                program.program.compiled().unwrap(),
                &program.program,
                workers,
            )
            .unwrap();
            let mut instance = program.instantiate(Default::default()).unwrap();
            assert!(matches!(
                instance.invoke(&mut terminal_work::WorkMeter::unbounded()),
                Ok(crate::TerminalExecutionStatus::Complete(
                    crate::TerminalExecutionResult::Unit
                ))
            ));
        }
        let mut fixture = empty_program();
        let module = std::sync::Arc::get_mut(&mut fixture)
            .unwrap()
            .fixture_module_mut();
        module.machines = machines().module().machines.clone();
        for index in [7, 300] {
            module.machines[index].entry = BlockId::new(99).unwrap();
        }
        let serial = lower(&CompiledProgram::compile(&fixture), &fixture, 1);
        assert!(matches!(
            serial,
            Err((7, TerminalInterpretError::VerifiedOperationMalformed { .. }))
        ));
        assert_eq!(
            lower(&CompiledProgram::compile(&fixture), &fixture, 4),
            serial
        );
    }

    #[test]
    fn measure_machine_startup() {
        let program = machines();
        let admitted = &program.program;
        let mut samples = [0; 101];
        for sample in &mut samples {
            let start = std::time::Instant::now();
            let compiled = CompiledProgram::compile(admitted);
            for index in 0..512 {
                std::hint::black_box(compiled.machine(admitted, index).unwrap());
            }
            *sample = start.elapsed().as_nanos();
        }
        samples.sort_unstable();
        eprintln!("512 machines median {} ns", samples[50]);
    }
}
