// Compilation from admitted Terminal Psi machines into dense fast-VM bytecode.

use super::*;

// Fast calls and edges copy plain record/sum descriptors and immutable
// shared byte-sequence or element-view descriptors (both borrowed and
// claim-free owned). Primitive borrows, scalar arrays, linear values,
// and mutable byte/view loans keep the full loan-binding path.
pub(super) fn classify_fast_parameter(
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
        if !program_structural_type_is_claim_free(program, types, parameter.structural_type) {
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
        StructuralTypeShape::PrimitiveScalar(_) => None,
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
    program: &AdmittedTerminalProgram<'_>,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    structural_type: StructuralTypeId,
) -> bool {
    let Ok(claim_roster) = program.claim_roster() else {
        return false;
    };
    let claim_lookup = |identity| types.get(&identity);
    let prepared = terminal_semantics::owned_structure::ClaimTypes::prepared(
        &claim_lookup,
        claim_roster.as_ref(),
    );
    structural_type_is_claim_free(Some(&prepared), structural_type)
}

pub(super) fn can_fast_borrow_descriptor(
    machine: &terminal_psi::TerminalMachine,
    place: PlaceId,
    expected_type: StructuralTypeId,
    requested: StructuralAccess,
) -> bool {
    if let Some(parameter) = machine.structural_parameter(place).or_else(|| {
        machine
            .blocks
            .iter()
            .flat_map(|block| block.structural_parameters.iter())
            .find(|parameter| parameter.place == place)
    }) {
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
            semantic_vocabulary::StructuralPlaceKind::OperationResult { producer, .. } => machine
                .operation(producer)
                .and_then(|operation| operation.result.structural())
                .is_some_and(|result| result.multiplicity == StructuralMultiplicity::Unrestricted),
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
        for (idx, m) in module.machines.iter().enumerate() {
            if let Ok(pos) = usize::try_from(m.id.get() - 1)
                && pos < dense_machine_map.len()
            {
                dense_machine_map[pos] = idx as u32;
            } else {
                overflow_machine_map.push((m.id, idx));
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

        Self {
            machines: std::sync::Arc::from(machines),
            dense_machine_map: std::sync::Arc::from(dense_machine_map),
            overflow_machine_map: std::sync::Arc::from(overflow_machine_map),
            pure_scalar_states: std::sync::Arc::from(pure_scalar_states),
            borrowed_callable_states: std::sync::Arc::from(borrowed_callable_states),
        }
    }

    pub(super) fn is_pure_scalar_callee(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        idx: usize,
    ) -> bool {
        let slot = &self.pure_scalar_states[idx];
        let state = slot.load(std::sync::atomic::Ordering::Relaxed);
        if state == 1 {
            return false;
        }
        if state == 2 {
            return true;
        }
        let machine = &program.catalogs.machines[idx];
        let eligible = machine.structural_parameters.is_empty()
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
                .all(|param| ScalarSlots::dense_index(param.id).is_some());
        slot.store(
            if eligible { 2 } else { 1 },
            std::sync::atomic::Ordering::Relaxed,
        );
        eligible
    }

    pub(super) fn is_fast_structural_callee(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        types: &crate::embedding::program::ProgramDeclarations<
            '_,
            terminal_psi::StructuralTypeDeclaration,
        >,
        idx: usize,
    ) -> bool {
        let slot = &self.borrowed_callable_states[idx];
        let state = slot.load(std::sync::atomic::Ordering::Relaxed);
        if state == 1 {
            return false;
        }
        if state == 2 {
            return true;
        }
        let machine = &program.catalogs.machines[idx];
        let eligible = machine.entry_claims.is_empty()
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
            && machine
                .structural_parameters
                .iter()
                .all(|parameter| classify_fast_parameter(parameter, types, program).is_some());
        slot.store(
            if eligible { 2 } else { 1 },
            std::sync::atomic::Ordering::Relaxed,
        );
        eligible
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
        idx: usize,
    ) -> CompiledMachine {
        let module = &*program.catalogs;
        let machine = &module.machines[idx];
        let types = program.structural_types();
        let needs_package_sites = machine.blocks.iter().any(|block| {
            block.operations.iter().any(|op| {
                matches!(
                    &op.kind,
                    OperationKind::StructuralScalarFieldStore { path, .. }
                        if path
                            .iter()
                            .all(|segment| matches!(segment, StructuralPathSegment::Field(_)))
                ) || matches!(
                    &op.kind,
                    OperationKind::PrimitiveScalarRead { path, .. } if matches!(path.len(), 1 | 2)
                ) || matches!(&op.kind, OperationKind::EstablishRecord { .. })
                    || matches!(
                        &op.kind,
                        OperationKind::StructuralLeafCopy { path, .. } if path.len() <= 1
                    )
                    || matches!(&op.kind, OperationKind::StoreStructuralField { .. })
                    || matches!(&op.kind, OperationKind::MoveStructuralValue { .. })
            })
        });
        let package_sites = if needs_package_sites {
            program.package_sites().ok()
        } else {
            None
        };
        let lookup_machine = |id: MachineId| -> Option<usize> { self.machine_index(id) };

        let mut pools = CompiledMachinePoolsBuilder::new();
        let mut has_primitive_locals = false;
        let mut block_scalar_params: Vec<VmPoolRange> = Vec::with_capacity(machine.blocks.len());
        let mut block_scalar_params_dense = Vec::with_capacity(machine.blocks.len());
        let mut block_op_places: Vec<Vec<PlaceId>> = Vec::with_capacity(machine.blocks.len());
        let mut block_has_primitive_local: Vec<bool> = Vec::with_capacity(machine.blocks.len());
        let mut structural_blocks: Vec<(usize, BlockId)> = Vec::new();
        for (block_idx, block) in machine.blocks.iter().enumerate() {
            let param_start = u32::try_from(pools.param_slots.len()).expect("VM pool index fits");
            let mut all_dense = true;
            for param in &block.parameters {
                if let Some(slot) = ScalarSlots::dense_index(param.id) {
                    let _ = pools.param_slots.push((slot, param.scalar_type));
                } else {
                    all_dense = false;
                }
            }
            let param_len = u32::try_from(pools.param_slots.len() - param_start as usize)
                .expect("VM pool len fits");
            block_scalar_params.push(if param_len == 0 {
                VmPoolRange::EMPTY
            } else {
                VmPoolRange {
                    start: param_start,
                    len: param_len,
                }
            });
            block_scalar_params_dense.push(all_dense);
            let mut op_places = Vec::new();
            let mut primitive_local = false;
            for op in &block.operations {
                if let Some(result) = op.result.structural() {
                    op_places.push(result.place);
                    if matches!(op.kind, OperationKind::EstablishPrimitiveLocal { .. }) {
                        primitive_local = true;
                        has_primitive_locals = true;
                    }
                }
            }
            if !op_places.is_empty() || !block.structural_parameters.is_empty() {
                structural_blocks.push((block_idx, block.id));
            }
            block_op_places.push(op_places);
            block_has_primitive_local.push(primitive_local);
        }

        let block_retire_places: Vec<(VmPoolRange, bool)> = if structural_blocks.is_empty() {
            (0..machine.blocks.len())
                .map(|_| (VmPoolRange::EMPTY, false))
                .collect()
        } else {
            let dominators = (machine.blocks.len() > 1)
                .then(|| terminal_semantics::control_graph::dominators(machine));
            machine
                .blocks
                .iter()
                .enumerate()
                .map(|(block_idx, block)| {
                    let mut retire = block_op_places[block_idx].clone();
                    let mut retire_primitive_local = block_has_primitive_local[block_idx];
                    if let Some(dominators) = &dominators {
                        for &(other_idx, other_id) in &structural_blocks {
                            if other_idx != block_idx && !dominators.dominates(other_id, block.id) {
                                retire.extend(
                                    machine.blocks[other_idx]
                                        .structural_parameters
                                        .iter()
                                        .map(|param| param.place),
                                );
                                retire.extend_from_slice(&block_op_places[other_idx]);
                                retire_primitive_local |= block_has_primitive_local[other_idx];
                            }
                        }
                    }
                    if retire.len() > 1 && !retire.windows(2).all(|pair| pair[0] < pair[1]) {
                        if !retire.is_sorted() {
                            retire.sort_unstable();
                        }
                        retire.dedup();
                    }
                    (
                        CompiledMachinePoolsBuilder::push_slice(&mut pools.places, &retire),
                        retire_primitive_local,
                    )
                })
                .collect()
        };

        let find_block_idx = |id: BlockId| -> Option<usize> {
            let pos = usize::try_from(id.get().checked_sub(1)?).ok()?;
            if machine.blocks.get(pos).is_some_and(|b| b.id == id) {
                return Some(pos);
            }
            machine.blocks.iter().position(|b| b.id == id)
        };

        let return_type_is_claim_free = match &machine.result {
            TerminalMachineResult::Structural(signature) => {
                program_structural_type_is_claim_free(program, &types, signature.structural_type)
            }
            TerminalMachineResult::Unit | TerminalMachineResult::Scalar(_) => false,
        };
        let mut compiled_blocks = Vec::with_capacity(machine.blocks.len());
        for block in &machine.blocks {
            let ops_start = u32::try_from(pools.ops.len()).expect("VM ops index fits in u32");
            for op in &block.operations {
                let compiled_op = compile_op(
                    op,
                    machine,
                    program,
                    module,
                    &types,
                    package_sites,
                    self,
                    &lookup_machine,
                    &mut pools,
                );
                let _ = pools.ops.push(compiled_op);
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

            let terminator = if block.assembly_exit.is_some() {
                CompiledTerminator::Generic
            } else {
                compile_terminator(
                    &block.terminator,
                    machine,
                    program,
                    module,
                    &types,
                    &find_block_idx,
                    &block_scalar_params,
                    &block_scalar_params_dense,
                    &block_retire_places,
                    has_primitive_locals,
                    return_type_is_claim_free,
                    &mut pools,
                )
            };

            compiled_blocks.push(CompiledBlock { ops, terminator });
        }

        let scalar_params = CompiledMachinePoolsBuilder::range(
            &mut pools.param_slots,
            machine
                .parameters
                .iter()
                .filter_map(|param| Some((ScalarSlots::dense_index(param.id)?, param.scalar_type))),
        );
        let structural_params = machine
            .structural_parameters
            .iter()
            .filter_map(|param| {
                Some((
                    param.place,
                    param.structural_type,
                    classify_fast_parameter(param, &types, program)?,
                ))
            })
            .collect::<Vec<_>>();

        CompiledMachine {
            id: machine.id,
            entry_block_id: machine.entry,
            blocks: std::sync::Arc::from(compiled_blocks),
            scalar_params,
            structural_params: std::sync::Arc::from(structural_params),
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

pub(super) fn compile_op(
    operation: &Operation,
    machine: &terminal_psi::TerminalMachine,
    program: &AdmittedTerminalProgram<'_>,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    package_sites: Option<&terminal_semantics::packages::CheckedPackageSites>,
    compiled_program: &CompiledProgram,
    lookup_machine: &impl Fn(MachineId) -> Option<usize>,
    pools: &mut CompiledMachinePoolsBuilder,
) -> CompiledOp {
    if operation.suspension_crossing.is_some() {
        return CompiledOp::Generic;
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
        OperationKind::ExactIntegerAdd {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactAdd,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerAdd { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::WrappingAdd, *left, *right, None);
        }
        OperationKind::ExactIntegerSubtract {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactSub,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerSubtract { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::WrappingSub, *left, *right, None);
        }
        OperationKind::ExactIntegerMultiply {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactMul,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerMultiply { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::WrappingMul, *left, *right, None);
        }
        OperationKind::ExactIntegerDivide {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactDiv,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::ExactIntegerRemainder {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactRem,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerDivide {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::WrappingDiv,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerRemainder {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::WrappingRem,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::SaturatingIntegerDivide {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::SatDiv,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::SaturatingIntegerRemainder {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::SatRem,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::SaturatingIntegerAdd { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::SatAdd, *left, *right, None);
        }
        OperationKind::SaturatingIntegerSubtract { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::SatSub, *left, *right, None);
        }
        OperationKind::SaturatingIntegerMultiply { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::SatMul, *left, *right, None);
        }
        OperationKind::IntegerBitwiseAnd { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::BitAnd, *left, *right, None);
        }
        OperationKind::IntegerBitwiseOr { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::BitOr, *left, *right, None);
        }
        OperationKind::IntegerBitwiseXor { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::BitXor, *left, *right, None);
        }
        OperationKind::WrappingIntegerShiftLeft { value, count } => {
            return compile_int_binop(operation, FastIntBinOp::WrapShl, *value, *count, None);
        }
        OperationKind::WrappingIntegerShiftRight { value, count } => {
            return compile_int_binop(operation, FastIntBinOp::WrapShr, *value, *count, None);
        }
        OperationKind::ExactIntegerShiftLeft {
            value,
            count,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactShl,
                *value,
                *count,
                Some(*obligation),
            );
        }
        OperationKind::ExactIntegerShiftRight {
            value,
            count,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactShr,
                *value,
                *count,
                Some(*obligation),
            );
        }
        OperationKind::Call {
            callee,
            arguments,
            crash_continuations,
            ..
        } => {
            if crash_continuations.is_empty()
                && !machine
                    .loan_completions
                    .iter()
                    .any(|completion| completion.operation == operation.id)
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
                            return CompiledOp::Generic;
                        };
                        Some((slot, res.id))
                    }
                    (terminal_psi::OperationResult::Unit, TerminalMachineResult::Unit) => None,
                    _ => return CompiledOp::Generic,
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
            arguments,
            structural_arguments,
            claim_transfers,
            crash_continuations,
            ..
        }
        | OperationKind::CallStructuralScalar {
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            crash_continuations,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            crash_continuations,
            ..
        } => {
            if let Some(fast) = compile_fast_borrowed_call(
                FastBorrowedCallEnv {
                    operation,
                    machine,
                    module,
                    types,
                    program,
                    compiled_program,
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
        OperationKind::CallStructural {
            callee,
            structural_arguments,
            claim_transfers,
            crash_continuations,
            ..
        } => {
            if let Some(fast) = compile_fast_borrowed_call(
                FastBorrowedCallEnv {
                    operation,
                    machine,
                    module,
                    types,
                    program,
                    compiled_program,
                    lookup_machine,
                },
                FastBorrowedCallArgs {
                    callee: *callee,
                    arguments: &[],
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
                    for (binding, field_decl) in fields.iter().zip(live_decls.iter()) {
                        if binding.field != field_decl.id
                            || sites
                                .field_type(machine.id, operation.id, binding.field)
                                .is_some()
                            || sites
                                .repacked_field(machine.id, operation.id, binding.field)
                                .is_some()
                            || matches!(
                                field_decl.field_type,
                                terminal_psi::StructuralFieldType::Atomic(_)
                                    | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                            )
                        {
                            all_plain_scalars = false;
                            break;
                        }
                        let Some(scalar_type) = field_decl.field_type.scalar_type() else {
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
                    if !decl.owns_linear_claim
                        && !decl.shape.is_access_record()
                        && let Some(plain_fields) = compile_plain_aggregate_fields(
                            machine,
                            types,
                            live_decls.iter().map(|&field| {
                                (
                                    field,
                                    crate::boundary::values::StructuralFieldNamespace::Member,
                                    None,
                                )
                            }),
                            fields,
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
                            *source,
                            expected_source_type,
                            StructuralAccess::SharedBorrow,
                        ) {
                        Some(FastDescriptorKind::ByteSequence)
                    } else if matches!(decl.shape, StructuralTypeShape::ElementView { .. })
                        && can_fast_borrow_descriptor(
                            machine,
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
                        && is_plain_inline_value_type(types, result.structural_type, 0)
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
                && let Some(source_mult) = place_multiplicity(machine, value.place)
                && source_mult != StructuralMultiplicity::Linear
                && package_sites.is_some_and(|sites| {
                    sites.projected_field(machine.id, operation.id).is_none()
                        && sites.stored_type(machine.id, operation.id).is_none()
                })
            {
                let Some((destination_is_affine, is_local)) = machine
                    .structural_parameter(*destination)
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
                        let (producer, _) = machine.producing_operation(*destination)?;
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
                    return CompiledOp::Generic;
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
                    && let Some((producer, _)) = machine.producing_operation(value.place)
                    && !producer
                        .kind
                        .constructor_fields()
                        .is_some_and(|(_, fields)| {
                            fields
                                .iter()
                                .any(|f| f.value == terminal_psi::RecordFieldValue::Uninitialized)
                        })
                    && is_plain_inline_value_type(types, expected_source_type, 0)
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
                    && is_plain_inline_value_type(types, expected_source_type, 0)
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
                    let owns_unrestricted = machine.producing_operation(*source).is_some_and(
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
                        && machine.producing_operation(*source).is_some();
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
                    machine.structural_parameter(*source),
                    Some(param) if param.access == StructuralAccess::WriteOnlyBorrow
                )
                && let Some(expected_type) = machine.structural_place_type(*source)
                && let Some(decl) = types.get(&expected_type)
                && let StructuralTypeShape::Record { fields, .. } = &decl.shape
                && let Some(field_decl) = terminal_psi::live_field(fields, *field_identity)
                && !matches!(
                    field_decl.field_type,
                    terminal_psi::StructuralFieldType::Atomic(_)
                        | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                )
                && field_decl.field_type.scalar_type() == Some(res.scalar_type)
            {
                return CompiledOp::FastRecordFieldRead {
                    dst,
                    source: *source,
                    expected_type,
                    field: field_decl.id,
                    scalar_type: res.scalar_type,
                };
            }
            if let [
                StructuralPathSegment::Field(field_identity),
                StructuralPathSegment::RuntimeIndex { index, .. },
            ] = path.as_slice()
                && let Some(res) = operation.result.scalar()
                && !matches!(res.scalar_type, ScalarType::Callable(_))
                && let Some(dst) = dense(res.id)
                && let Some(index_slot) = dense(*index)
                && package_sites
                    .is_some_and(|sites| sites.projected_field(machine.id, operation.id).is_none())
                && !matches!(
                    machine.structural_parameter(*source),
                    Some(param) if param.access == StructuralAccess::WriteOnlyBorrow
                )
                && let Some(expected_type) = machine.structural_place_type(*source)
                && let Some(decl) = types.get(&expected_type)
                && let StructuralTypeShape::Record { fields, .. } = &decl.shape
                && let Some(field_decl) = terminal_psi::live_field(fields, *field_identity)
                && let terminal_psi::StructuralFieldType::Structural(array_type) =
                    field_decl.field_type
                && let Some(array_decl) = types.get(&array_type)
                && let StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(array_len),
                } = &array_decl.shape
                && let Some(element_decl) = types.get(element)
                && let StructuralTypeShape::PrimitiveScalar(element_scalar) = element_decl.shape
                && element_scalar == res.scalar_type
            {
                return CompiledOp::FastRecordFixedArrayRead {
                    dst,
                    source: *source,
                    expected_type,
                    field_identity: *field_identity,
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
            if let [
                StructuralPathSegment::Field(field_identity),
                StructuralPathSegment::RuntimeIndex { index, .. },
            ] = path.as_slice()
                && matches!(operation.result, terminal_psi::OperationResult::Unit)
                && let Some(value_slot) = dense(*value)
                && let Some(index_slot) = dense(*index)
                && let Some(param) = machine.structural_parameter(*destination)
                && matches!(
                    param.access,
                    StructuralAccess::Owned
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                )
                && param.qualifications.is_empty()
                && param.projected_qualifications.is_empty()
                && machine.content_entry_claims.is_empty()
                && let Some(decl) = types.get(&param.structural_type)
                && let StructuralTypeShape::Record { fields, .. } = &decl.shape
                && let Some(field_decl) = terminal_psi::live_field(fields, *field_identity)
                && let terminal_psi::StructuralFieldType::Structural(array_type) =
                    field_decl.field_type
                && let Some(array_decl) = types.get(&array_type)
                && let StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(array_len),
                } = &array_decl.shape
                && *array_len > 0
                && let Some(element_decl) = types.get(element)
                && let StructuralTypeShape::PrimitiveScalar(element_scalar) = element_decl.shape
                && !matches!(element_scalar, ScalarType::Callable(_))
                && let probe_path = [
                    StructuralPathSegment::Field(*field_identity),
                    StructuralPathSegment::FixedIndex(0),
                ]
                && terminal_semantics::primitive_store_preserves_custody(
                    param.multiplicity,
                    false,
                    &probe_path,
                )
                && let Ok(plan) =
                    program.primitive_store_plan(machine.id, operation, *destination, &probe_path)
                && !plan.validates_utf8
                && plan.restriction.is_none()
            {
                return CompiledOp::FastRecordFixedArrayStore {
                    destination: *destination,
                    expected_type: param.structural_type,
                    field_identity: *field_identity,
                    index_slot,
                    value_slot,
                    array_len: *array_len,
                    scalar_type: element_scalar,
                };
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
            let dest_carrier = if let Some(param) = machine.structural_parameter(*destination)
                && matches!(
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
                machine.producing_operation(*destination)
                && let Some(result) = producer.result.structural()
                && result.place == *destination
                && result.structural_type == declared_type
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
            {
                Some((
                    result.structural_type,
                    result.qualifications.as_slice(),
                    result.projected_qualifications.as_slice(),
                ))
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
                if let Some(plain_fields) =
                    compile_plain_aggregate_fields(machine, types, roster, fields, None, dense)
                {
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
                && place_multiplicity(machine, source.place) == Some(StructuralMultiplicity::Affine)
                && !machine
                    .structural_parameter(source.place)
                    .is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
                && package_sites
                    .is_some_and(|sites| sites.projected_field(machine.id, operation.id).is_none())
                && is_plain_inline_value_type(types, result.structural_type, 0)
            {
                return CompiledOp::FastMovePlainValue {
                    source: source.place,
                    target: PlainMoveTarget::Result(result.place),
                    structural_type: result.structural_type,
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
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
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
        | OperationKind::BooleanStructuralField { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::AtomicFence { .. } => {}
    }
    CompiledOp::Generic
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
        machine,
        module,
        types,
        program,
        compiled_program,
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
        || machine
            .loan_completions
            .iter()
            .any(|completion| completion.operation == operation.id)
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
    for (arg, param) in structural_arguments
        .iter()
        .zip(&callee_machine.structural_parameters)
    {
        let kind = classify_fast_parameter(param, types, program)?;
        if !arg.path.is_empty() || arg.access != param.access {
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
            expected_type: param.structural_type,
            required_qualifications: CompiledMachinePoolsBuilder::push_slice(
                &mut pools.domains,
                &param.qualifications,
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

pub(super) fn record_field_structural_type(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    record_type: StructuralTypeId,
    field_identity: terminal_psi::TerminalIdentityIndex,
) -> Option<StructuralTypeId> {
    let decl = types.get(&record_type)?;
    if decl.quotient_carrier.is_some() {
        return None;
    }
    let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
        return None;
    };
    let field = fields.iter().find(|candidate| {
        candidate.identity == field_identity && !candidate.relevance.is_erased()
    })?;
    match &field.field_type {
        terminal_psi::StructuralFieldType::Structural(structural_type) => Some(*structural_type),
        terminal_psi::StructuralFieldType::Scalar(_)
        | terminal_psi::StructuralFieldType::BoundedInteger(_)
        | terminal_psi::StructuralFieldType::RefinedScalar(_)
        | terminal_psi::StructuralFieldType::IeeeFloat(_)
        | terminal_psi::StructuralFieldType::ByteSequence(_)
        | terminal_psi::StructuralFieldType::PredicateByteSequence { .. }
        | terminal_psi::StructuralFieldType::Atomic(_)
        | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
        | terminal_psi::StructuralFieldType::Erased { .. } => None,
    }
}

pub(super) fn record_field_identity_and_structural_type(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    record_type: StructuralTypeId,
    field_id: StructuralFieldId,
) -> Option<(terminal_psi::TerminalIdentityIndex, StructuralTypeId)> {
    let decl = types.get(&record_type)?;
    if decl.quotient_carrier.is_some() {
        return None;
    }
    let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
        return None;
    };
    let field = fields
        .iter()
        .find(|candidate| candidate.id == field_id && !candidate.relevance.is_erased())?;
    match &field.field_type {
        terminal_psi::StructuralFieldType::Structural(structural_type) => {
            Some((field.identity, *structural_type))
        }
        terminal_psi::StructuralFieldType::Scalar(_)
        | terminal_psi::StructuralFieldType::BoundedInteger(_)
        | terminal_psi::StructuralFieldType::RefinedScalar(_)
        | terminal_psi::StructuralFieldType::IeeeFloat(_)
        | terminal_psi::StructuralFieldType::ByteSequence(_)
        | terminal_psi::StructuralFieldType::PredicateByteSequence { .. }
        | terminal_psi::StructuralFieldType::Atomic(_)
        | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
        | terminal_psi::StructuralFieldType::Erased { .. } => None,
    }
}

pub(super) fn plain_scalar_record_fields(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    record_type: StructuralTypeId,
    pools: &mut CompiledMachinePoolsBuilder,
) -> Option<VmPoolRange> {
    let decl = types.get(&record_type)?;
    if decl.quotient_carrier.is_some() || decl.owns_linear_claim {
        return None;
    }
    let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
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

fn is_plain_inline_value_type(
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
            terminal_psi::StructuralFieldType::IeeeFloat(_) => true,
            terminal_psi::StructuralFieldType::Structural(child) => {
                is_plain_inline_value_type(types, *child, depth + 1)
            }
            terminal_psi::StructuralFieldType::BoundedInteger(_)
            | terminal_psi::StructuralFieldType::RefinedScalar(_)
            | terminal_psi::StructuralFieldType::ByteSequence(_)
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
            length: terminal_psi::ArrayExtent::Literal(_),
        } => {
            types
                .get(element)
                .is_some_and(|elem| !matches!(elem.shape, StructuralTypeShape::PrimitiveScalar(_)))
                && is_plain_inline_value_type(types, *element, depth + 1)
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
}

fn place_multiplicity(
    machine: &terminal_psi::TerminalMachine,
    place: PlaceId,
) -> Option<StructuralMultiplicity> {
    machine
        .structural_parameter(place)
        .map(|parameter| parameter.multiplicity)
        .or_else(|| {
            machine
                .producing_operation(place)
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
    machine: &terminal_psi::TerminalMachine,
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
            terminal_psi::RecordFieldValue::Uninitialized => return None,
            terminal_psi::RecordFieldValue::Scalar { value: operand, .. }
            | terminal_psi::RecordFieldValue::PendingScalar { value: operand } => {
                let terminal_psi::StructuralFieldType::Scalar(scalar_type) = declaration.field_type
                else {
                    return None;
                };
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    return None;
                }
                let value_slot = dense(*operand)?;
                compiled.push(FastPlainFieldInit::Scalar {
                    namespace,
                    field: binding.field,
                    value_slot,
                    scalar_type,
                });
            }
            terminal_psi::RecordFieldValue::Structural(argument) => {
                if argument.access != StructuralAccess::Owned || !argument.path.is_empty() {
                    return None;
                }
                let terminal_psi::StructuralFieldType::Structural(child_type) =
                    declaration.field_type
                else {
                    return None;
                };
                if machine.structural_place_type(argument.place) != Some(child_type)
                    || !is_plain_inline_value_type(types, child_type, 0)
                {
                    return None;
                }
                let source_mult = place_multiplicity(machine, argument.place)?;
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
                compiled.push(FastPlainFieldInit::Structural {
                    path: std::sync::Arc::from(path),
                    source: argument.place,
                    expected_type: child_type,
                    source_is_affine,
                });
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

pub(super) fn structural_type_is_claim_free<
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
        CompiledOp::Generic
    }
}

pub(super) fn compile_fast_edge(
    edge: EdgeId,
    target: BlockId,
    arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    cleanup_actions: &[terminal_psi::TerminalAffineCleanupAction],
    machine: &terminal_psi::TerminalMachine,
    program: &AdmittedTerminalProgram<'_>,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    block_scalar_params: &[VmPoolRange],
    block_scalar_params_dense: &[bool],
    block_retire_places: &[(VmPoolRange, bool)],
    pools: &mut CompiledMachinePoolsBuilder,
) -> Option<FastEdge> {
    if !machine.block_entry_claims.is_empty() {
        return None;
    }
    let fast_cleanups = compile_fast_cleanup_actions(cleanup_actions, pools)?;
    let target_block = find_block_idx(target)?;
    let &(retire_places, retire_has_primitive_locals) = &block_retire_places[target_block];
    if !block_scalar_params_dense[target_block] {
        return None;
    }
    let target_decl = &machine.blocks[target_block];
    if arguments.len() != target_decl.parameters.len()
        || structural_arguments.len() != target_decl.structural_parameters.len()
    {
        return None;
    }
    let arg_slots = arguments
        .iter()
        .map(|arg| ScalarSlots::dense_index(*arg))
        .collect::<Option<Vec<_>>>()?;

    let changes = &module.types.structural_qualification_changes;
    let mut rebind_places = Vec::with_capacity(structural_arguments.len());
    for (arg, param) in structural_arguments
        .iter()
        .zip(&target_decl.structural_parameters)
    {
        let kind = classify_fast_parameter(param, types, program)?;
        if !arg.path.is_empty() || arg.access != param.access {
            return None;
        }
        if !changes.is_empty()
            && changes
                .iter()
                .any(|change| change.machine == machine.id && change.edge == edge)
        {
            return None;
        }
        rebind_places.push(FastEdgeRebind {
            arg_place: arg.place,
            param_place: param.place,
            expected_type: param.structural_type,
            required_qualifications: CompiledMachinePoolsBuilder::push_slice(
                &mut pools.domains,
                &param.qualifications,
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

    let param_slots = block_scalar_params[target_block];
    let has_self_rebind = param_slots
        .slice(pools.param_slots.values().as_slice())
        .iter()
        .enumerate()
        .any(|(param_position, &(param_slot, _))| {
            param_slot != arg_slots[param_position]
                && arg_slots[param_position + 1..].contains(&param_slot)
        });

    Some(FastEdge {
        edge,
        target_id: target,
        target_block_idx: target_block,
        arg_slots: CompiledMachinePoolsBuilder::range(&mut pools.slot_indices, arg_slots),
        param_slots,
        has_self_rebind,
        rebind_places: CompiledMachinePoolsBuilder::range(&mut pools.edge_rebinds, rebind_places),
        retire_places,
        retire_has_primitive_locals,
        cleanup_actions: fast_cleanups,
        records_retired_homes: machine
            .result
            .structural()
            .is_some_and(|signature| !signature.reference_sources.is_empty()),
    })
}

pub(super) fn compile_terminator(
    terminator: &Terminator,
    machine: &terminal_psi::TerminalMachine,
    program: &AdmittedTerminalProgram<'_>,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    block_scalar_params: &[VmPoolRange],
    block_scalar_params_dense: &[bool],
    block_retire_places: &[(VmPoolRange, bool)],
    has_primitive_locals: bool,
    return_type_is_claim_free: bool,
    pools: &mut CompiledMachinePoolsBuilder,
) -> CompiledTerminator {
    match terminator {
        Terminator::Jump {
            edge,
            target,
            arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } => {
            if let Some(fast) = compile_fast_edge(
                *edge,
                *target,
                arguments,
                structural_arguments,
                cleanup_actions,
                machine,
                program,
                module,
                types,
                find_block_idx,
                block_scalar_params,
                block_scalar_params_dense,
                block_retire_places,
                pools,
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
                && let Some(true_edge) = compile_fast_edge(
                    when_true.edge,
                    when_true.target,
                    &when_true.arguments,
                    &when_true.structural_arguments,
                    &when_true.cleanup_actions,
                    machine,
                    program,
                    module,
                    types,
                    find_block_idx,
                    block_scalar_params,
                    block_scalar_params_dense,
                    block_retire_places,
                    pools,
                )
                && let Some(false_edge) = compile_fast_edge(
                    when_false.edge,
                    when_false.target,
                    &when_false.arguments,
                    &when_false.structural_arguments,
                    &when_false.cleanup_actions,
                    machine,
                    program,
                    module,
                    types,
                    find_block_idx,
                    block_scalar_params,
                    block_scalar_params_dense,
                    block_retire_places,
                    pools,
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
            value,
            cleanup_actions,
            ..
        } => {
            if let Some(fast_cleanups) = compile_fast_cleanup_actions(cleanup_actions, pools)
                && let TerminalMachineResult::Scalar(expected) = &machine.result
                && let Some(value_slot) = ScalarSlots::dense_index(*value)
            {
                return CompiledTerminator::FastReturnScalar {
                    value_slot,
                    expected_type: expected.scalar_type,
                    has_primitive_locals,
                    cleanup_actions: fast_cleanups,
                };
            }
        }
        Terminator::ReturnUnit {
            cleanup_actions, ..
        } => {
            if matches!(machine.result, TerminalMachineResult::Unit)
                && let Some(fast_cleanups) = compile_fast_cleanup_actions(cleanup_actions, pools)
            {
                return CompiledTerminator::FastReturnUnit {
                    has_primitive_locals,
                    cleanup_actions: fast_cleanups,
                };
            }
        }
        Terminator::ReturnStructural {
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
    CompiledTerminator::Generic
}
