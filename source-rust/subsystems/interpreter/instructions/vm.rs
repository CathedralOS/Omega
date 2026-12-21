// Pre-compiled flat VM representation and fast-path executor for an
// `AdmittedTerminalProgram`.
//
// Each admitted `TerminalMachine` is lowered lazily on first visit (stored in a
// per-machine `OnceLock`) into integer-indexed blocks, dense `ScalarSlots`
// register instructions, pre-resolved call/jump targets, and pre-validated
// record field and fixed-array accessors. Every lowered machine passes through
// `control::CheckedMachine::check` before publication so control-flow targets,
// call sites, and cleanup boundaries match the source Psi module.
//
// At runtime, `try_execute_compiled_op`, `try_execute_fast_edge`, and
// `try_execute_fast_return` execute the common dense paths directly and return
// `Ok(None)` whenever an operation encounters state outside the fast path
// (storage accounting, overlays, views, claims, wide integers, or non-local
// cells), falling back to the general reference interpreter with exact Psi
// semantics.

// Scope boundary: this module is strictly an execution accelerator over an
// already-admitted `TerminalModule`. It never relaxes semantic validation,
// never persists compiled bytecode across runs, and leaves all custody,
// cleanup, effect, and host-boundary semantics to the general interpreter.

// Justification: machines compile lazily via `OnceLock` so short invocations
// (such as calling policies or layout policies) never pay to lower unvisited
// machines. For hot record/array loops, `FastFieldTable` and `FastArrayTable`
// cache one version-tagged object at a time so repeated reads hit a flat `Vec`
// instead of hashing runtime place keys; `FastArrayTable` resets `active_count`
// on version turnover instead of dropping inner `Vec`s so backing capacity is
// reused across objects.

mod control;

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
    TerminalStructuralValue,
};
use crate::embedding::program::AdmittedTerminalProgram;
use crate::engine::execution::{OperationFlow, SuspendedCallResult, TerminalExecution};
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::scalar_slots::ScalarSlots;
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerType, IntegerValue, MachineId, ObligationId, PlaceId, ScalarType,
    StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralMultiplicity, StructuralPathSegment,
    StructuralTypeShape, TerminalMachineResult, Terminator,
};

#[derive(Debug, Clone, Copy)]
pub(crate) enum FastIntBinOp {
    ExactAdd,
    WrappingAdd,
    ExactSub,
    WrappingSub,
    ExactMul,
    WrappingMul,
    ExactDiv,
    ExactRem,
    WrappingDiv,
    WrappingRem,
    SatDiv,
    SatRem,
    SatAdd,
    SatSub,
    SatMul,
    BitAnd,
    BitOr,
    BitXor,
    WrapShl,
    WrapShr,
    ExactShl,
    ExactShr,
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum FastIntCmpOp {
    Eq,
    Lt,
    Le,
}

#[derive(Debug)]
pub(crate) enum CompiledOp {
    IntegerConstant {
        dst: usize,
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    BooleanConstant {
        width: semantic_vocabulary::BooleanWidth,
        dst: usize,
        value: bool,
    },
    IntBinOp {
        op: FastIntBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
        ty: IntegerType,
        obligation: Option<ObligationId>,
    },
    IntCmp {
        width: semantic_vocabulary::BooleanWidth,
        op: FastIntCmpOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    IntBitNot {
        dst: usize,
        src: usize,
        ty: IntegerType,
    },
    IntCast {
        exact: bool,
        dst: usize,
        src: usize,
        dst_ty: IntegerType,
        obligation: Option<ObligationId>,
    },
    BoolNot {
        width: semantic_vocabulary::BooleanWidth,
        dst: usize,
        src: usize,
    },
    BoolEq {
        width: semantic_vocabulary::BooleanWidth,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    /// Direct call to a pure-scalar machine (no structural parameters, claims,
    /// or services).
    PureScalarCall {
        callee_idx: usize,
        args: Box<[usize]>,
        dst: Option<(usize, ValueId)>,
    },
    /// Direct unit call to a machine taking only unrestricted borrowed
    /// structural parameters (empty path, no qualifications) and dense scalar
    /// parameters.
    FastBorrowedUnitCall {
        callee_idx: usize,
        scalar_args: Box<[usize]>,
        structural_args: Box<[(PlaceId, StructuralTypeId)]>,
    },
    /// Direct read of a single non-atomic scalar field of a record place.
    FastRecordFieldRead {
        dst: usize,
        source: PlaceId,
        expected_type: StructuralTypeId,
        field: StructuralFieldId,
        scalar_type: ScalarType,
    },
    /// Pre-validated write of a scalar field on a mutable/owned record parameter.
    FastRecordFieldStore {
        destination: PlaceId,
        expected_type: StructuralTypeId,
        field: StructuralFieldId,
        value_slot: usize,
        scalar_type: ScalarType,
    },
    /// Direct read of a runtime-indexed element of a fixed-size primitive
    /// scalar array field on a record place.
    FastRecordFixedArrayRead {
        dst: usize,
        source: PlaceId,
        expected_type: StructuralTypeId,
        field_identity: terminal_psi::TerminalIdentityIndex,
        index_slot: usize,
        array_len: u64,
        scalar_type: ScalarType,
    },
    /// Pre-validated write of a runtime-indexed element of a fixed-size
    /// primitive scalar array field on a mutable/owned record parameter.
    FastRecordFixedArrayStore {
        destination: PlaceId,
        expected_type: StructuralTypeId,
        field_identity: terminal_psi::TerminalIdentityIndex,
        index_slot: usize,
        value_slot: usize,
        array_len: u64,
        scalar_type: ScalarType,
    },
    /// Fallback to the general operation dispatcher.
    Generic,
}

#[derive(Debug, Default)]
pub(crate) struct FastFieldTable {
    version: u64, // Must match `structural_scalar_fields.version()` for cached entries to be valid.
    opaque_identity: u64, // Single cached root record identity (only empty-path roots are cached).
    valid: bool,  // False until the first `set`; distinguishes empty cache from version 0.
    fields: Vec<Option<TerminalScalarValue>>, // Indexed by `StructuralFieldId::get()` up to `MAX_FIELD_INDEX`.
}

impl FastFieldTable {
    const MAX_FIELD_INDEX: usize = 512;

    #[inline]
    fn get(
        &self,
        version: u64,
        opaque_identity: u64,
        field: StructuralFieldId,
    ) -> Option<&TerminalScalarValue> {
        if !self.valid || self.version != version || self.opaque_identity != opaque_identity {
            return None;
        }
        let index = usize::try_from(field.get()).ok()?;
        self.fields.get(index).and_then(Option::as_ref)
    }

    #[inline]
    fn set(
        &mut self,
        version: u64,
        opaque_identity: u64,
        field: StructuralFieldId,
        value: TerminalScalarValue,
    ) {
        let Ok(index) = usize::try_from(field.get()) else {
            return;
        };
        if index >= Self::MAX_FIELD_INDEX {
            return;
        }
        if !self.valid || self.version != version || self.opaque_identity != opaque_identity {
            self.fields.clear();
            self.version = version;
            self.opaque_identity = opaque_identity;
            self.valid = true;
        }
        if self.fields.len() <= index {
            self.fields.resize(index + 1, None);
        }
        self.fields[index] = Some(value);
    }
}

#[derive(Debug, Default)]
pub(crate) struct FastArrayTable {
    version: u64, // Must match `structural_primitive_storage.version()` for cached entries to be valid.
    opaque_identity: u64, // Single cached root record identity.
    valid: bool,  // False until the first `set`.
    active_count: usize, // Prefix of `arrays` currently populated for `(version, opaque_identity)`; reset to 0 on turnover to reuse Vec capacity.
    arrays: Vec<(
        terminal_psi::TerminalIdentityIndex,
        Vec<Option<TerminalScalarValue>>,
    )>, // Up to `MAX_TRACKED_ARRAYS` fixed-array fields, each up to `MAX_ARRAY_LEN` elements.
}

impl FastArrayTable {
    const MAX_ARRAY_LEN: usize = 2048;
    const MAX_TRACKED_ARRAYS: usize = 64;

    #[inline]
    fn get(
        &self,
        version: u64,
        opaque_identity: u64,
        field_identity: terminal_psi::TerminalIdentityIndex,
        element_index: usize,
    ) -> Option<&TerminalScalarValue> {
        if !self.valid || self.version != version || self.opaque_identity != opaque_identity {
            return None;
        }
        for (identity, elements) in &self.arrays[..self.active_count] {
            if *identity == field_identity {
                return elements.get(element_index).and_then(Option::as_ref);
            }
        }
        None
    }

    #[inline]
    fn set(
        &mut self,
        version: u64,
        opaque_identity: u64,
        field_identity: terminal_psi::TerminalIdentityIndex,
        element_index: usize,
        array_len: usize,
        value: TerminalScalarValue,
    ) {
        if array_len > Self::MAX_ARRAY_LEN || element_index >= array_len {
            return;
        }
        if !self.valid || self.version != version || self.opaque_identity != opaque_identity {
            // Retain previously allocated inner vectors so version/object
            // turnover reuses capacity instead of reallocating per array.
            self.active_count = 0;
            self.version = version;
            self.opaque_identity = opaque_identity;
            self.valid = true;
        }
        for (identity, elements) in &mut self.arrays[..self.active_count] {
            if *identity == field_identity {
                if elements.len() <= element_index {
                    elements.resize(array_len, None);
                }
                elements[element_index] = Some(value);
                return;
            }
        }
        if self.active_count < self.arrays.len() {
            let slot = &mut self.arrays[self.active_count];
            slot.0 = field_identity;
            slot.1.clear();
            slot.1.resize(array_len, None);
            slot.1[element_index] = Some(value);
            self.active_count += 1;
        } else if self.arrays.len() < Self::MAX_TRACKED_ARRAYS {
            let mut elements = vec![None; array_len];
            elements[element_index] = Some(value);
            self.arrays.push((field_identity, elements));
            self.active_count += 1;
        }
    }
}

#[derive(Debug)]
pub(crate) struct FastEdge {
    pub(crate) edge: EdgeId,
    pub(crate) target_id: BlockId,
    pub(crate) target_block_idx: usize,
    pub(crate) arg_slots: Box<[usize]>,
    pub(crate) param_slots: Box<[(usize, ScalarType)]>,
    /// True when writing `param_slots[i]` before reading a later `arg_slots[j]`
    /// (`j > i`) could clobber that source slot, requiring simultaneous staging.
    pub(crate) has_self_rebind: bool,
    /// Borrowed structural block parameters that rebind directly from a live
    /// borrowed structural place (`(arg_place, param_place, expected_type)`).
    pub(crate) rebind_places: Box<[(PlaceId, PlaceId, StructuralTypeId)]>,
    /// Sorted non-local borrowed structural block parameters from non-dominating
    /// blocks to remove from `structural_values` when entering `target_id`.
    pub(crate) retire_places: Box<[PlaceId]>,
}

#[derive(Debug)]
pub(crate) enum CompiledTerminator {
    FastJump(FastEdge),
    FastConditional {
        cond_slot: usize,
        when_true: FastEdge,
        when_false: FastEdge,
    },
    FastReturnScalar {
        value_slot: usize,
        expected_type: ScalarType,
        has_structural_locals: bool,
    },
    FastReturnUnit {
        has_structural_locals: bool,
    },
    Generic,
}

#[derive(Debug)]
pub(crate) struct CompiledBlock {
    pub(crate) ops: Vec<CompiledOp>,
    pub(crate) terminator: CompiledTerminator,
}

#[derive(Debug)]
pub(crate) struct CompiledMachine {
    pub(crate) id: MachineId, // Source machine identity; verified against `module.machines[idx]`.
    pub(crate) entry_block_id: BlockId, // Entry block ID entered on fast call dispatch.
    pub(crate) blocks: Vec<CompiledBlock>, // Indexed 1:1 with `TerminalMachine::blocks`.
    pub(crate) scalar_params: Box<[(usize, ScalarType)]>, // Dense `(slot, type)` pairs for entry scalar parameters.
    pub(crate) structural_params: Box<[(PlaceId, StructuralTypeId)]>, // Entry borrowed structural parameters for `FastBorrowedUnitCall`.
}

impl CompiledMachine {
    #[inline]
    pub(crate) fn block_index(
        &self,
        machine: &terminal_psi::TerminalMachine,
        id: BlockId,
    ) -> Option<usize> {
        let pos = usize::try_from(id.get().checked_sub(1)?).ok()?;
        if machine.blocks.get(pos).is_some_and(|b| b.id == id) {
            return Some(pos);
        }
        machine.blocks.iter().position(|b| b.id == id)
    }
}

#[derive(Debug)]
pub(crate) struct CompiledProgram {
    /// Lazily compiled per-machine bytecode, indexed in `module.machines` order.
    machines: Vec<std::sync::OnceLock<Option<control::CheckedMachine>>>,
    /// Dense lookup from `MachineId::get() - 1` -> index in `machines` (u32::MAX if absent).
    dense_machine_map: Vec<u32>,
    /// Sorted fallback map for machine IDs above the dense table cap.
    overflow_machine_map: Vec<(MachineId, usize)>,
    /// Precomputed pure-scalar eligibility for each machine in `module.machines` order.
    pure_scalar_flags: Vec<bool>,
    /// Precomputed borrowed-structural unit-call eligibility for each machine.
    borrowed_unit_callable_flags: Vec<bool>,
}

// Fast calls and edges only copy the descriptor. Primitive borrows need
// the loan that selects the caller's cell, even with an empty argument path.
fn can_copy_borrowed_parameter(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
) -> bool {
    matches!(
        parameter.access,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) && parameter.multiplicity == StructuralMultiplicity::Unrestricted
        && parameter.qualifications.is_empty()
        && parameter.projected_qualifications.is_empty()
        && types
            .get(&parameter.structural_type)
            .is_some_and(|declaration| {
                !matches!(
                    declaration.shape,
                    StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                )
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

        let pure_scalar_flags: Vec<bool> = module
            .machines
            .iter()
            .map(|m| {
                m.structural_parameters.is_empty()
                    && m.entry_claims.is_empty()
                    && m.content_entry_claims.is_empty()
                    && m.block_entry_claims.is_empty()
                    && matches!(
                        m.result,
                        TerminalMachineResult::Scalar(_) | TerminalMachineResult::Unit
                    )
                    && m.parameters
                        .iter()
                        .all(|p| ScalarSlots::dense_index(p.id).is_some())
            })
            .collect();

        let types = program.structural_types();
        let borrowed_unit_callable_flags: Vec<bool> = module
            .machines
            .iter()
            .map(|machine| {
                !machine.structural_parameters.is_empty()
                    && machine.entry_claims.is_empty()
                    && machine.content_entry_claims.is_empty()
                    && machine.block_entry_claims.is_empty()
                    && matches!(machine.result, TerminalMachineResult::Unit)
                    && machine
                        .parameters
                        .iter()
                        .all(|param| ScalarSlots::dense_index(param.id).is_some())
                    && machine
                        .structural_parameters
                        .iter()
                        .all(|parameter| can_copy_borrowed_parameter(parameter, &types))
            })
            .collect();

        let machines = (0..module.machines.len())
            .map(|_| std::sync::OnceLock::new())
            .collect();

        Self {
            machines,
            dense_machine_map,
            overflow_machine_map,
            pure_scalar_flags,
            borrowed_unit_callable_flags,
        }
    }

    /// Returns the compiled representation of `module.machines[idx]`,
    /// compiling it on first execution so short invocations (such as
    /// calling policies or layout policies) never compile unvisited machines.
    fn machine(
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

    fn translate(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        idx: usize,
    ) -> Option<control::CheckedMachine> {
        let code = self.compile_machine(program, idx);
        control::CheckedMachine::check(&program.catalogs, idx, code)
    }

    fn compile_machine(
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
                    OperationKind::StructuralScalarFieldStore { path, .. } if path.is_empty()
                ) || matches!(
                    &op.kind,
                    OperationKind::PrimitiveScalarRead { path, .. } if path.len() == 2
                )
            })
        });
        let package_sites = if needs_package_sites {
            program.package_sites().ok()
        } else {
            None
        };
        let lookup_machine = |id: MachineId| -> Option<usize> { self.machine_index(id) };

        let has_structural_locals = machine.structural_places.iter().any(|place| {
            !matches!(
                place.kind,
                semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
                    | semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
            )
        });

        // Precompute per-block metadata once so the dominance check avoids
        // rescanning operations for every block pair and skips dominator
        // construction entirely when no block carries structural state.
        let mut block_scalar_params: Vec<Box<[(usize, ScalarType)]>> =
            Vec::with_capacity(machine.blocks.len());
        let mut block_scalar_params_dense = Vec::with_capacity(machine.blocks.len());
        let mut block_has_structural_ops = Vec::with_capacity(machine.blocks.len());
        let mut block_pure_borrowed = Vec::with_capacity(machine.blocks.len());
        let mut structural_blocks: Vec<(usize, BlockId)> = Vec::new();
        for (block_idx, block) in machine.blocks.iter().enumerate() {
            let mut scalar_params = Vec::with_capacity(block.parameters.len());
            let mut all_dense = true;
            for param in &block.parameters {
                if let Some(slot) = ScalarSlots::dense_index(param.id) {
                    scalar_params.push((slot, param.scalar_type));
                } else {
                    all_dense = false;
                }
            }
            block_scalar_params.push(scalar_params.into_boxed_slice());
            block_scalar_params_dense.push(all_dense);
            let has_structural_ops = block
                .operations
                .iter()
                .any(|op| op.result.structural().is_some());
            let pure_borrowed = !has_structural_ops
                && block
                    .structural_parameters
                    .iter()
                    .all(|parameter| can_copy_borrowed_parameter(parameter, &types));
            if has_structural_ops || !block.structural_parameters.is_empty() {
                structural_blocks.push((block_idx, block.id));
            }
            block_has_structural_ops.push(has_structural_ops);
            block_pure_borrowed.push(pure_borrowed);
        }

        let all_blocks_have_structural_ops =
            block_has_structural_ops.iter().all(|&has_ops| has_ops);
        let block_retire_borrowed: Vec<Option<Box<[PlaceId]>>> = if structural_blocks.is_empty() {
            (0..machine.blocks.len())
                .map(|_| Some(Box::from([])))
                .collect()
        } else if all_blocks_have_structural_ops {
            (0..machine.blocks.len()).map(|_| None).collect()
        } else if machine.blocks.len() <= 1 {
            block_has_structural_ops
                .iter()
                .map(|&has_ops| (!has_ops).then(|| Box::from([])))
                .collect()
        } else {
            let dominators = terminal_semantics::control_graph::dominators(machine);
            machine
                .blocks
                .iter()
                .enumerate()
                .map(|(block_idx, block)| {
                    if block_has_structural_ops[block_idx] {
                        return None;
                    }
                    let mut retire = Vec::new();
                    for &(other_idx, other_id) in &structural_blocks {
                        if other_idx != block_idx && !dominators.dominates(other_id, block.id) {
                            if !block_pure_borrowed[other_idx] {
                                return None;
                            }
                            retire.extend(
                                machine.blocks[other_idx]
                                    .structural_parameters
                                    .iter()
                                    .map(|param| param.place),
                            );
                        }
                    }
                    if retire.len() > 1 && !retire.windows(2).all(|pair| pair[0] < pair[1]) {
                        if !retire.is_sorted() {
                            retire.sort_unstable();
                        }
                        retire.dedup();
                    }
                    Some(retire.into_boxed_slice())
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

        let mut compiled_blocks = Vec::with_capacity(machine.blocks.len());
        for block in &machine.blocks {
            let ops = block
                .operations
                .iter()
                .map(|op| {
                    compile_op(
                        op,
                        machine,
                        program,
                        module,
                        &types,
                        package_sites,
                        &self.pure_scalar_flags,
                        &self.borrowed_unit_callable_flags,
                        &lookup_machine,
                    )
                })
                .collect();

            let terminator = if block.assembly_exit.is_some() {
                CompiledTerminator::Generic
            } else {
                compile_terminator(
                    &block.terminator,
                    machine,
                    &types,
                    &find_block_idx,
                    &block_scalar_params,
                    &block_scalar_params_dense,
                    &block_retire_borrowed,
                    has_structural_locals,
                )
            };

            compiled_blocks.push(CompiledBlock { ops, terminator });
        }

        let scalar_params = machine
            .parameters
            .iter()
            .filter_map(|param| Some((ScalarSlots::dense_index(param.id)?, param.scalar_type)))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let structural_params = machine
            .structural_parameters
            .iter()
            .map(|param| (param.place, param.structural_type))
            .collect::<Vec<_>>()
            .into_boxed_slice();

        CompiledMachine {
            id: machine.id,
            entry_block_id: machine.entry,
            blocks: compiled_blocks,
            scalar_params,
            structural_params,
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

fn compile_op(
    operation: &Operation,
    machine: &terminal_psi::TerminalMachine,
    program: &AdmittedTerminalProgram<'_>,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    package_sites: Option<&terminal_semantics::packages::CheckedPackageSites>,
    pure_scalar_flags: &[bool],
    borrowed_unit_callable_flags: &[bool],
    lookup_machine: &impl Fn(MachineId) -> Option<usize>,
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
                && pure_scalar_flags[callee_idx]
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
                    args: arg_slots.into_boxed_slice(),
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
        } => {
            if claim_transfers.is_empty()
                && crash_continuations.is_empty()
                && matches!(operation.result, terminal_psi::OperationResult::Unit)
                && !machine
                    .loan_completions
                    .iter()
                    .any(|completion| completion.operation == operation.id)
                && let Some(callee_idx) = lookup_machine(*callee)
                && borrowed_unit_callable_flags[callee_idx]
            {
                let callee_machine = &module.machines[callee_idx];
                if arguments.len() == callee_machine.parameters.len()
                    && structural_arguments.len() == callee_machine.structural_parameters.len()
                    && let Some(scalar_args) = arguments
                        .iter()
                        .map(|arg| dense(*arg))
                        .collect::<Option<Vec<_>>>()
                {
                    let mut structural_args = Vec::with_capacity(structural_arguments.len());
                    let mut all_valid = true;
                    for (arg, param) in structural_arguments
                        .iter()
                        .zip(&callee_machine.structural_parameters)
                    {
                        if !arg.path.is_empty() || arg.access != param.access {
                            all_valid = false;
                            break;
                        }
                        structural_args.push((arg.place, param.structural_type));
                    }
                    if all_valid {
                        return CompiledOp::FastBorrowedUnitCall {
                            callee_idx,
                            scalar_args: scalar_args.into_boxed_slice(),
                            structural_args: structural_args.into_boxed_slice(),
                        };
                    }
                }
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
                && machine
                    .structural_parameter(*source)
                    .is_none_or(|param| param.access != StructuralAccess::WriteOnlyBorrow)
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
                && machine
                    .structural_parameter(*source)
                    .is_none_or(|param| param.access != StructuralAccess::WriteOnlyBorrow)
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
            if path.is_empty()
                && matches!(operation.result, terminal_psi::OperationResult::Unit)
                && let Some(value_slot) = dense(*value)
                && let Some(sites) = package_sites
                && sites.stored_field_type(machine.id, operation.id).is_none()
                && let Some(param) = machine.structural_parameter(*destination)
                && matches!(
                    param.access,
                    StructuralAccess::Owned
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                )
                && let Some(decl) = types.get(&param.structural_type)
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
                && terminal_semantics::scalar_field_store_preserves_domain_content(
                    types.values(),
                    module.types.structural_domains.iter(),
                    &module.identities,
                    param.structural_type,
                    &param.qualifications,
                    &param.projected_qualifications,
                    path,
                    *field,
                )
                && terminal_semantics::scalar_field_store_preserves_content(
                    types.values(),
                    module.types.structural_domains.iter(),
                    &module.identities,
                    param.structural_type,
                    *destination,
                    machine.content_entry_claims.iter(),
                    path,
                    *field,
                )
            {
                return CompiledOp::FastRecordFieldStore {
                    destination: *destination,
                    expected_type: param.structural_type,
                    field: *field,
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
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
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
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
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

fn compile_int_binop(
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

fn compile_fast_edge(
    edge: EdgeId,
    target: BlockId,
    arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    cleanup_actions: &[terminal_psi::TerminalAffineCleanupAction],
    machine: &terminal_psi::TerminalMachine,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    block_scalar_params: &[Box<[(usize, ScalarType)]>],
    block_scalar_params_dense: &[bool],
    block_retire_borrowed: &[Option<Box<[PlaceId]>>],
) -> Option<FastEdge> {
    if !cleanup_actions.is_empty() || !machine.block_entry_claims.is_empty() {
        return None;
    }
    let target_block = find_block_idx(target)?;
    let retire_places = block_retire_borrowed[target_block].as_ref()?;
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

    let mut rebind_places = Vec::with_capacity(structural_arguments.len());
    for (arg, param) in structural_arguments
        .iter()
        .zip(&target_decl.structural_parameters)
    {
        if !arg.path.is_empty()
            || arg.access != param.access
            || !can_copy_borrowed_parameter(param, types)
        {
            return None;
        }
        rebind_places.push((arg.place, param.place, param.structural_type));
    }

    let param_slots = block_scalar_params[target_block].clone();
    let has_self_rebind =
        param_slots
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
        arg_slots: arg_slots.into_boxed_slice(),
        param_slots,
        has_self_rebind,
        rebind_places: rebind_places.into_boxed_slice(),
        retire_places: retire_places.clone(),
    })
}

fn compile_terminator(
    terminator: &Terminator,
    machine: &terminal_psi::TerminalMachine,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    block_scalar_params: &[Box<[(usize, ScalarType)]>],
    block_scalar_params_dense: &[bool],
    block_retire_borrowed: &[Option<Box<[PlaceId]>>],
    has_structural_locals: bool,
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
                types,
                find_block_idx,
                block_scalar_params,
                block_scalar_params_dense,
                block_retire_borrowed,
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
                    types,
                    find_block_idx,
                    block_scalar_params,
                    block_scalar_params_dense,
                    block_retire_borrowed,
                )
                && let Some(false_edge) = compile_fast_edge(
                    when_false.edge,
                    when_false.target,
                    &when_false.arguments,
                    &when_false.structural_arguments,
                    &when_false.cleanup_actions,
                    machine,
                    types,
                    find_block_idx,
                    block_scalar_params,
                    block_scalar_params_dense,
                    block_retire_borrowed,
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
            if cleanup_actions.is_empty()
                && let TerminalMachineResult::Scalar(expected) = &machine.result
                && let Some(value_slot) = ScalarSlots::dense_index(*value)
            {
                return CompiledTerminator::FastReturnScalar {
                    value_slot,
                    expected_type: expected.scalar_type,
                    has_structural_locals,
                };
            }
        }
        Terminator::ReturnUnit {
            cleanup_actions, ..
        } if cleanup_actions.is_empty()
            && matches!(machine.result, TerminalMachineResult::Unit) =>
        {
            return CompiledTerminator::FastReturnUnit {
                has_structural_locals,
            };
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => {}
    }
    CompiledTerminator::Generic
}

impl TerminalExecution<'_> {
    /// Fast calls and edges copy only a structural value. A fixed array may
    /// have packed backing or carry an element view from an earlier borrow.
    /// Let ordinary binding capture that storage and its loan coordinates.
    #[inline]
    fn fast_borrowed_value(
        &self,
        place: PlaceId,
        expected_type: StructuralTypeId,
    ) -> Option<&TerminalStructuralValue> {
        let value = self.structural_values.get(&place)?;
        if value.structural_type != expected_type
            || !value.qualifications.is_empty()
            || !value.projected_qualifications.is_empty()
            || self.aggregate_argument_backings.contains_key(&place)
            || self.scalar_array_values.backing(&place).is_some()
            || self.element_view_values.contains_key(&place)
        {
            return None;
        }
        Some(value)
    }

    /// Execute a pre-compiled fast-path operation. Returns `Ok(Some(flow))` if
    /// handled by the fast path, or `Ok(None)` to fall back to the general
    /// dispatcher (e.g. for `WideInteger`, `HostAddress`, zeroed overlays, etc.).
    #[inline]
    pub(crate) fn try_execute_compiled_op(
        &mut self,
        compiled_op: &CompiledOp,
        program: &AdmittedTerminalProgram<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        match compiled_op {
            CompiledOp::IntegerConstant {
                dst,
                scalar_type,
                value,
            } => {
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *scalar_type,
                        value: *value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BooleanConstant { width, dst, value } => {
                self.values
                    .set_dense(*dst, TerminalScalarValue::BooleanBits(*value, *width))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BoolNot { width, dst, src } => {
                let Some(TerminalScalarValue::BooleanBits(v, _)) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::BooleanBits(!*v, *width))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BoolEq {
                width,
                dst,
                lhs,
                rhs,
            } => {
                let (
                    Some(TerminalScalarValue::BooleanBits(l, _)),
                    Some(TerminalScalarValue::BooleanBits(r, _)),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::BooleanBits(*l == *r, *width))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntCmp {
                width,
                op,
                dst,
                lhs,
                rhs,
            } => {
                let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: lt,
                        value: lv,
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: rt,
                        value: rv,
                    }),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                let (lt, lv, rt, rv) = (*lt, *lv, *rt, *rv);
                let ordering = if lt == rt {
                    match (lv, rv) {
                        (IntegerValue::Unsigned(a), IntegerValue::Unsigned(b)) => a.cmp(&b),
                        (IntegerValue::Signed(a), IntegerValue::Signed(b)) => a.cmp(&b),
                        _ => return Err(malformed()),
                    }
                } else {
                    lt.compare_with(lv, rt, rv).ok_or(malformed())?
                };
                let res = match op {
                    FastIntCmpOp::Eq => ordering.is_eq(),
                    FastIntCmpOp::Lt => ordering.is_lt(),
                    FastIntCmpOp::Le => !ordering.is_gt(),
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::BooleanBits(res, *width))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntBitNot { dst, src, ty } => {
                let Some(TerminalScalarValue::Integer {
                    scalar_type: st,
                    value: sv,
                }) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                if *st != *ty {
                    return Err(malformed());
                }
                let val = ty.bitwise_not(*sv).ok_or(malformed())?;
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *ty,
                        value: val,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntCast {
                exact,
                dst,
                src,
                dst_ty,
                obligation,
            } => {
                let Some(TerminalScalarValue::Integer {
                    scalar_type: st,
                    value: sv,
                }) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                let result = if *exact {
                    st.exact_cast_value_to(*dst_ty, *sv)
                } else {
                    st.widen_value_to(*dst_ty, *sv)
                };
                let value = match result {
                    Some(v) => v,
                    None => {
                        return Err(match obligation {
                            Some(ob) => {
                                TerminalInterpretError::ScalarObligationViolated { obligation: *ob }
                            }
                            None => malformed(),
                        });
                    }
                };
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *dst_ty,
                        value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntBinOp {
                op,
                dst,
                lhs,
                rhs,
                ty,
                obligation,
            } => {
                let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: lt,
                        value: lv,
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: rt,
                        value: rv,
                    }),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                let (lt, lv, rt, rv) = (*lt, *lv, *rt, *rv);
                let result = match op {
                    FastIntBinOp::ExactAdd => {
                        if !ty.admits_exact_add_operands(lt, rt) {
                            return Err(malformed());
                        }
                        ty.exact_add_values(lt, lv, rt, rv)
                    }
                    FastIntBinOp::ExactSub => {
                        if !ty.admits_exact_subtract_operands(lt, rt) {
                            return Err(malformed());
                        }
                        ty.exact_subtract_values(lt, lv, rt, rv)
                    }
                    FastIntBinOp::WrapShl => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.wrapping_shift_left(lv, rt, rv)
                    }
                    FastIntBinOp::WrapShr => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.wrapping_shift_right(lv, rt, rv)
                    }
                    FastIntBinOp::ExactShl => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.exact_shift_left(lv, rt, rv)
                    }
                    FastIntBinOp::ExactShr => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.exact_shift_right(lv, rt, rv)
                    }
                    FastIntBinOp::WrappingAdd
                    | FastIntBinOp::WrappingSub
                    | FastIntBinOp::ExactMul
                    | FastIntBinOp::WrappingMul
                    | FastIntBinOp::ExactDiv
                    | FastIntBinOp::ExactRem
                    | FastIntBinOp::WrappingDiv
                    | FastIntBinOp::WrappingRem
                    | FastIntBinOp::SatDiv
                    | FastIntBinOp::SatRem
                    | FastIntBinOp::SatAdd
                    | FastIntBinOp::SatSub
                    | FastIntBinOp::SatMul
                    | FastIntBinOp::BitAnd
                    | FastIntBinOp::BitOr
                    | FastIntBinOp::BitXor => {
                        if lt != *ty || rt != *ty {
                            return Err(malformed());
                        }
                        match op {
                            FastIntBinOp::WrappingAdd => ty.wrapping_add(lv, rv),
                            FastIntBinOp::WrappingSub => ty.wrapping_sub(lv, rv),
                            FastIntBinOp::ExactMul => ty.exact_mul(lv, rv),
                            FastIntBinOp::WrappingMul => ty.wrapping_mul(lv, rv),
                            FastIntBinOp::ExactDiv => ty.exact_div(lv, rv),
                            FastIntBinOp::ExactRem => ty.exact_rem(lv, rv),
                            FastIntBinOp::WrappingDiv => ty.wrapping_div(lv, rv),
                            FastIntBinOp::WrappingRem => ty.wrapping_rem(lv, rv),
                            FastIntBinOp::SatDiv => ty.saturating_div(lv, rv),
                            FastIntBinOp::SatRem => ty.saturating_rem(lv, rv),
                            FastIntBinOp::SatAdd => ty.saturating_add(lv, rv),
                            FastIntBinOp::SatSub => ty.saturating_sub(lv, rv),
                            FastIntBinOp::SatMul => ty.saturating_mul(lv, rv),
                            FastIntBinOp::BitAnd => ty.bitwise_and(lv, rv),
                            FastIntBinOp::BitOr => ty.bitwise_or(lv, rv),
                            FastIntBinOp::BitXor => ty.bitwise_xor(lv, rv),
                            FastIntBinOp::ExactAdd
                            | FastIntBinOp::ExactSub
                            | FastIntBinOp::WrapShl
                            | FastIntBinOp::WrapShr
                            | FastIntBinOp::ExactShl
                            | FastIntBinOp::ExactShr => unreachable!(),
                        }
                    }
                };
                let value = match result {
                    Some(v) => v,
                    None => {
                        return Err(match obligation {
                            Some(ob) => {
                                TerminalInterpretError::ScalarObligationViolated { obligation: *ob }
                            }
                            None => malformed(),
                        });
                    }
                };
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *ty,
                        value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::PureScalarCall {
                callee_idx,
                args,
                dst,
            } => {
                if self.account.is_some()
                    || self.call_observations.is_some()
                    || self.entry_results.is_some()
                    || self.scalar_entry_checks.is_some()
                {
                    return Ok(None);
                }
                if !std::ptr::eq(program, self.program.as_ref()) {
                    return Err(malformed());
                }
                let callee = program.compiled_machine(*callee_idx)?;
                if args.len() != callee.scalar_params.len() {
                    return Ok(None);
                }
                let result = match dst {
                    Some((_, id)) => SuspendedCallResult::Scalar(*id),
                    None => SuspendedCallResult::Unit,
                };
                if args.is_empty() {
                    self.suspend_with(result, Vec::new())?;
                } else if args.len() <= 8 {
                    let mut inline: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                    for (slot_out, (&arg_slot, &(_, expected_ty))) in inline[..args.len()]
                        .iter_mut()
                        .zip(args.iter().zip(callee.scalar_params.iter()))
                    {
                        let Some(val) = self.values.get_dense(arg_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty {
                            return Ok(None);
                        }
                        *slot_out = Some(val.clone());
                    }
                    self.suspend_with(result, Vec::new())?;
                    for ((param_slot, _), slot_in) in callee
                        .scalar_params
                        .iter()
                        .zip(inline[..args.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.values.set_dense(*param_slot, val)?;
                        }
                    }
                } else {
                    let mut arg_vals = Vec::with_capacity(args.len());
                    for (&arg_slot, &(_, expected_ty)) in
                        args.iter().zip(callee.scalar_params.iter())
                    {
                        let Some(val) = self.values.get_dense(arg_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty {
                            return Ok(None);
                        }
                        arg_vals.push(val.clone());
                    }
                    self.suspend_with(result, Vec::new())?;
                    for ((param_slot, _), val) in callee.scalar_params.iter().zip(arg_vals) {
                        self.values.set_dense(*param_slot, val)?;
                    }
                }
                self.current_machine = callee.id;
                self.current = callee.entry_block_id;
                self.next_operation = 0;
                Ok(Some(OperationFlow::Redispatch))
            }
            CompiledOp::FastBorrowedUnitCall {
                callee_idx,
                scalar_args,
                structural_args,
            } => {
                if self.account.is_some()
                    || self.call_observations.is_some()
                    || self.entry_results.is_some()
                    || self.scalar_entry_checks.is_some()
                    || !self.aggregate_argument_backings.is_empty()
                    || !self.opened_call_references.is_empty()
                {
                    return Ok(None);
                }
                if !std::ptr::eq(program, self.program.as_ref()) {
                    return Err(malformed());
                }
                let callee = program.compiled_machine(*callee_idx)?;
                if scalar_args.len() != callee.scalar_params.len()
                    || structural_args.len() != callee.structural_params.len()
                {
                    return Ok(None);
                }
                let mut inline_structural: [Option<TerminalStructuralValue>; 4] =
                    [const { None }; 4];
                let mut overflow_structural = Vec::new();
                if structural_args.len() <= 4 {
                    for (slot_out, &(arg_place, expected_ty)) in inline_structural
                        [..structural_args.len()]
                        .iter_mut()
                        .zip(structural_args.iter())
                    {
                        let Some(value) = self.fast_borrowed_value(arg_place, expected_ty) else {
                            return Ok(None);
                        };
                        *slot_out = Some(value.clone());
                    }
                } else {
                    overflow_structural.reserve(structural_args.len());
                    for &(arg_place, expected_ty) in structural_args.iter() {
                        let Some(value) = self.fast_borrowed_value(arg_place, expected_ty) else {
                            return Ok(None);
                        };
                        overflow_structural.push(value.clone());
                    }
                }
                let mut staged_scalars: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                let mut overflow_scalars = Vec::new();
                if scalar_args.len() <= 8 {
                    for (slot_out, (&arg_slot, &(_, expected_ty))) in staged_scalars
                        [..scalar_args.len()]
                        .iter_mut()
                        .zip(scalar_args.iter().zip(callee.scalar_params.iter()))
                    {
                        let Some(val) = self.values.get_dense(arg_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty {
                            return Ok(None);
                        }
                        *slot_out = Some(val.clone());
                    }
                } else {
                    overflow_scalars.reserve(scalar_args.len());
                    for (&arg_slot, &(_, expected_ty)) in
                        scalar_args.iter().zip(callee.scalar_params.iter())
                    {
                        let Some(val) = self.values.get_dense(arg_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty {
                            return Ok(None);
                        }
                        overflow_scalars.push(val.clone());
                    }
                }
                self.suspend_with(SuspendedCallResult::Unit, Vec::new())?;
                if structural_args.len() <= 4 {
                    for (&(param_place, _), slot_in) in callee
                        .structural_params
                        .iter()
                        .zip(inline_structural[..structural_args.len()].iter_mut())
                    {
                        if let Some(value) = slot_in.take() {
                            self.structural_values.insert(param_place, value)?;
                        }
                    }
                } else {
                    for (&(param_place, _), value) in
                        callee.structural_params.iter().zip(overflow_structural)
                    {
                        self.structural_values.insert(param_place, value)?;
                    }
                }
                if scalar_args.len() <= 8 {
                    for ((param_slot, _), slot_in) in callee
                        .scalar_params
                        .iter()
                        .zip(staged_scalars[..scalar_args.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.values.set_dense(*param_slot, val)?;
                        }
                    }
                } else {
                    for ((param_slot, _), val) in callee.scalar_params.iter().zip(overflow_scalars)
                    {
                        self.values.set_dense(*param_slot, val)?;
                    }
                }
                self.current_machine = callee.id;
                self.current = callee.entry_block_id;
                self.next_operation = 0;
                Ok(Some(OperationFlow::Redispatch))
            }
            CompiledOp::FastRecordFieldRead {
                dst,
                source,
                expected_type,
                field,
                scalar_type,
            } => {
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                {
                    return Ok(None);
                }
                let Some(sv) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if sv.structural_type != *expected_type {
                    return Ok(None);
                }
                if sv.path.is_empty() {
                    let version = self.structural_scalar_fields.version();
                    let identity = sv.opaque_identity;
                    if let Some(cached) = self.fast_field_table.get(version, identity, *field) {
                        if cached.scalar_type() != *scalar_type {
                            return Err(malformed());
                        }
                        self.values.set_dense(*dst, cached.clone())?;
                        return Ok(Some(OperationFlow::Advance));
                    }
                    let key = StructuralScalarRuntimeField::member(
                        StructuralRuntimePlace::from(sv),
                        *field,
                    );
                    let Some(cell) = self.structural_scalar_fields.get(&key) else {
                        return Ok(None);
                    };
                    let is_local =
                        matches!(cell, crate::storage::scalar_storage::ScalarCell::Local(_));
                    let value = cell.read()?;
                    if value.scalar_type() != *scalar_type
                        || !terminal_scalar_belongs_to_type(&value)
                    {
                        return Err(malformed());
                    }
                    if is_local {
                        self.fast_field_table
                            .set(version, identity, *field, value.clone());
                    }
                    self.values.set_dense(*dst, value)?;
                    return Ok(Some(OperationFlow::Advance));
                }
                let key =
                    StructuralScalarRuntimeField::member(StructuralRuntimePlace::from(sv), *field);
                let Some(cell) = self.structural_scalar_fields.get(&key) else {
                    return Ok(None);
                };
                let value = cell.read()?;
                if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
                    return Err(malformed());
                }
                self.values.set_dense(*dst, value)?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastRecordFieldStore {
                destination,
                expected_type,
                field,
                value_slot,
                scalar_type,
            } => {
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.provider_storage.completed_profiles.is_empty()
                    || !self.original_storage_roots.is_empty()
                {
                    return Ok(None);
                }
                let Some(parent) = self.structural_values.get(destination) else {
                    return Ok(None);
                };
                if parent.structural_type != *expected_type {
                    return Ok(None);
                }
                let Some(val) = self.values.get_dense(*value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(val) {
                    return Err(malformed());
                }
                let identity = parent.opaque_identity;
                let empty_path = parent.path.is_empty();
                let key = StructuralScalarRuntimeField::member(
                    StructuralRuntimePlace::from(parent),
                    *field,
                );
                let should_update_fast_field = empty_path
                    && usize::try_from(field.get())
                        .is_ok_and(|field_index| field_index < FastFieldTable::MAX_FIELD_INDEX);
                let val = val.clone();
                if self
                    .structural_scalar_fields
                    .write_local_in_place(&key, val.clone())
                {
                    if should_update_fast_field {
                        let version = self.structural_scalar_fields.version();
                        self.fast_field_table.set(version, identity, *field, val);
                    }
                } else if let Some(cell) = self.structural_scalar_fields.get_mut(&key) {
                    cell.write(val)?;
                } else if self.array_initialization.rows.is_empty() {
                    self.structural_scalar_fields.insert(key, val)?;
                } else {
                    return Ok(None);
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastRecordFixedArrayRead {
                dst,
                source,
                expected_type,
                field_identity,
                index_slot,
                array_len,
                scalar_type,
            } => {
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.structural_byte_storage.is_empty()
                    || !self.element_view_values.is_empty()
                    || !self.original_storage_roots.is_empty()
                {
                    return Ok(None);
                }
                let Some(parent) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if parent.structural_type != *expected_type || !parent.path.is_empty() {
                    return Ok(None);
                }
                let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
                    self.values.get_dense(*index_slot)
                else {
                    return Ok(None);
                };
                let element_index = match *raw_idx {
                    IntegerValue::Unsigned(unsigned_index) => {
                        let Ok(index) = u64::try_from(unsigned_index) else {
                            return Ok(None);
                        };
                        index
                    }
                    IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                        let Ok(index) = u64::try_from(signed_index) else {
                            return Ok(None);
                        };
                        index
                    }
                    _ => return Ok(None),
                };
                if element_index >= *array_len {
                    return Ok(None);
                }
                let identity = parent.opaque_identity;
                let version = self.structural_primitive_storage.version();
                if let Ok(index_usize) = usize::try_from(element_index)
                    && let Some(cached) =
                        self.fast_array_table
                            .get(version, identity, *field_identity, index_usize)
                {
                    if cached.scalar_type() != *scalar_type {
                        return Err(malformed());
                    }
                    self.values.set_dense(*dst, cached.clone())?;
                    return Ok(Some(OperationFlow::Advance));
                }
                self.scratch_array_place.opaque_identity = identity;
                self.scratch_array_place.path.clear();
                self.scratch_array_place
                    .path
                    .push(StructuralPathSegment::Field(*field_identity));
                self.scratch_array_place
                    .path
                    .push(StructuralPathSegment::FixedIndex(element_index));
                let Some(cell) = self
                    .structural_primitive_storage
                    .get(&self.scratch_array_place)
                else {
                    return Ok(None);
                };
                let is_local = matches!(cell, crate::storage::scalar_storage::ScalarCell::Local(_));
                let value = cell.read()?;
                if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
                    return Err(malformed());
                }
                if is_local
                    && let (Ok(index_usize), Ok(len_usize)) =
                        (usize::try_from(element_index), usize::try_from(*array_len))
                {
                    self.fast_array_table.set(
                        version,
                        identity,
                        *field_identity,
                        index_usize,
                        len_usize,
                        value.clone(),
                    );
                }
                self.values.set_dense(*dst, value)?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastRecordFixedArrayStore {
                destination,
                expected_type,
                field_identity,
                index_slot,
                value_slot,
                array_len,
                scalar_type,
            } => {
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.structural_byte_storage.is_empty()
                    || !self.element_view_values.is_empty()
                    || !self.original_storage_roots.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.provider_storage.completed_profiles.is_empty()
                {
                    return Ok(None);
                }
                let Some(parent) = self.structural_values.get(destination) else {
                    return Ok(None);
                };
                if parent.structural_type != *expected_type || !parent.path.is_empty() {
                    return Ok(None);
                }
                let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
                    self.values.get_dense(*index_slot)
                else {
                    return Ok(None);
                };
                let element_index = match *raw_idx {
                    IntegerValue::Unsigned(unsigned_index) => {
                        let Ok(index) = u64::try_from(unsigned_index) else {
                            return Ok(None);
                        };
                        index
                    }
                    IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                        let Ok(index) = u64::try_from(signed_index) else {
                            return Ok(None);
                        };
                        index
                    }
                    _ => return Ok(None),
                };
                if element_index >= *array_len {
                    return Ok(None);
                }
                let Some(val) = self.values.get_dense(*value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(val) {
                    return Err(malformed());
                }
                let identity = parent.opaque_identity;
                self.scratch_array_place.opaque_identity = identity;
                self.scratch_array_place.path.clear();
                self.scratch_array_place
                    .path
                    .push(StructuralPathSegment::Field(*field_identity));
                self.scratch_array_place
                    .path
                    .push(StructuralPathSegment::FixedIndex(element_index));
                let val = val.clone();
                if self
                    .structural_primitive_storage
                    .write_local_in_place(&self.scratch_array_place, val.clone())
                {
                    if let (Ok(index_usize), Ok(len_usize)) =
                        (usize::try_from(element_index), usize::try_from(*array_len))
                    {
                        let version = self.structural_primitive_storage.version();
                        self.fast_array_table.set(
                            version,
                            identity,
                            *field_identity,
                            index_usize,
                            len_usize,
                            val,
                        );
                    }
                } else if let Some(cell) = self
                    .structural_primitive_storage
                    .get_mut(&self.scratch_array_place)
                {
                    cell.write(val)?;
                } else if self.array_initialization.rows.is_empty() {
                    self.structural_primitive_storage
                        .insert(self.scratch_array_place.clone(), val)?;
                } else {
                    return Ok(None);
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::Generic => Ok(None),
        }
    }

    /// Execute a fast-path successor edge (no structural transfers or cleanups;
    /// supports rebinding unrestricted borrowed structural parameters and
    /// retiring non-local borrowed structural parameters from non-dominating
    /// blocks).
    #[inline]
    pub(crate) fn try_execute_fast_edge(
        &mut self,
        edge: &FastEdge,
        terminator: &Terminator,
        meter: &mut dyn terminal_work::ExecutionMeter,
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if self.account.is_some()
            || !self.live_affine_frontier.is_empty()
            || !self.live_claims.is_empty()
        {
            return Ok(None);
        }
        if !edge.retire_places.is_empty()
            && (!self.linear_homes.is_empty()
                || !self.access_view_occurrences.is_empty()
                || !self.aggregate_argument_backings.is_empty()
                || !self.scalar_array_values.is_empty()
                || !self.byte_sequence_values.is_empty()
                || !self.primitive_loan_values.is_empty()
                || !self.element_view_values.is_empty()
                || !self.reference_referents.is_empty()
                || !self.structural_byte_descriptors.is_empty()
                || !self.structural_element_view_fields.is_empty())
        {
            return Ok(None);
        }
        // Validate and stage any borrowed structural rebindings before retiring
        // non-dominating block parameters (an argument place may itself be in
        // `edge.retire_places`).
        let mut single_rebind = None;
        let mut inline_rebinds: [Option<(PlaceId, TerminalStructuralValue)>; 4] =
            [const { None }; 4];
        let mut inline_rebind_count = 0usize;
        let mut multi_rebind = Vec::new();
        if edge.rebind_places.len() == 1 {
            let (arg_place, param_place, expected_ty) = edge.rebind_places[0];
            let Some(value) = self.fast_borrowed_value(arg_place, expected_ty) else {
                return Ok(None);
            };
            if arg_place != param_place || !edge.retire_places.is_empty() {
                single_rebind = Some((param_place, value.clone()));
            }
        } else if edge.rebind_places.len() <= 4 && !edge.rebind_places.is_empty() {
            for (slot_out, &(arg_place, param_place, expected_ty)) in inline_rebinds
                [..edge.rebind_places.len()]
                .iter_mut()
                .zip(edge.rebind_places.iter())
            {
                let Some(value) = self.fast_borrowed_value(arg_place, expected_ty) else {
                    return Ok(None);
                };
                *slot_out = Some((param_place, value.clone()));
            }
            inline_rebind_count = edge.rebind_places.len();
        } else if !edge.rebind_places.is_empty() {
            multi_rebind.reserve(edge.rebind_places.len());
            for &(arg_place, param_place, expected_ty) in edge.rebind_places.iter() {
                let Some(value) = self.fast_borrowed_value(arg_place, expected_ty) else {
                    return Ok(None);
                };
                multi_rebind.push((param_place, value.clone()));
            }
        }
        // Read outgoing scalar arguments before overwriting parameters
        // (simultaneous binding). When `!edge.has_self_rebind`, sequential writes
        // cannot clobber any unread argument slot, so we skip staging buffers
        // completely and elide identity self-copies (`arg_slot == param_slot`).
        if edge.arg_slots.is_empty() {
            if let Err(error) = meter.charge_successor(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
                terminator,
            ) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
        } else if !edge.has_self_rebind {
            for (&arg_slot, &(_, expected_ty)) in edge.arg_slots.iter().zip(edge.param_slots.iter())
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
            }
            if let Err(error) = meter.charge_successor(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
                terminator,
            ) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            for (&arg_slot, &(param_slot, _)) in edge.arg_slots.iter().zip(edge.param_slots.iter())
            {
                if arg_slot != param_slot {
                    let val = self
                        .values
                        .get_dense(arg_slot)
                        .expect("validated dense argument slot before meter charge")
                        .clone();
                    self.values.set_dense(param_slot, val)?;
                }
            }
        } else if edge.arg_slots.len() <= 8 {
            let mut inline: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
            for (slot_out, (&arg_slot, &(_, expected_ty))) in inline[..edge.arg_slots.len()]
                .iter_mut()
                .zip(edge.arg_slots.iter().zip(edge.param_slots.iter()))
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                *slot_out = Some(val.clone());
            }
            if let Err(error) = meter.charge_successor(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
                terminator,
            ) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            for ((param_slot, _), slot_in) in edge
                .param_slots
                .iter()
                .zip(inline[..edge.arg_slots.len()].iter_mut())
            {
                if let Some(val) = slot_in.take() {
                    self.values.set_dense(*param_slot, val)?;
                }
            }
        } else {
            let mut staged = Vec::with_capacity(edge.arg_slots.len());
            for (&arg_slot, &(_, expected_ty)) in edge.arg_slots.iter().zip(edge.param_slots.iter())
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                staged.push(val.clone());
            }
            if let Err(error) = meter.charge_successor(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
                terminator,
            ) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            for ((param_slot, _), val) in edge.param_slots.iter().zip(staged) {
                self.values.set_dense(*param_slot, val)?;
            }
        }
        if !edge.retire_places.is_empty() {
            if self.structural_values.len() < edge.retire_places.len() {
                let last_index = edge.retire_places.len() - 1;
                let first_retire = edge.retire_places[0];
                let last_retire = edge.retire_places[last_index];
                let first_raw = first_retire.get();
                let is_contiguous = last_retire.get() - first_raw == last_index as u64;
                self.structural_values.retain(|&place, _| {
                    if place < first_retire || place > last_retire {
                        return true;
                    }
                    if is_contiguous || place == first_retire || place == last_retire {
                        return false;
                    }
                    if last_index <= 1 {
                        return true;
                    }
                    let offset = (place.get() - first_raw) as usize;
                    if offset < last_index && edge.retire_places[offset] == place {
                        return false;
                    }
                    edge.retire_places[1..last_index]
                        .binary_search(&place)
                        .is_err()
                });
            } else {
                for &place in edge.retire_places.iter() {
                    self.structural_values.remove(&place);
                }
            }
        }
        if let Some((param_place, value)) = single_rebind {
            self.structural_values.insert(param_place, value)?;
        } else if inline_rebind_count > 0 {
            for slot_in in &mut inline_rebinds[..inline_rebind_count] {
                if let Some((param_place, value)) = slot_in.take() {
                    self.structural_values.insert(param_place, value)?;
                }
            }
        } else {
            for (param_place, value) in multi_rebind {
                self.structural_values.insert(param_place, value)?;
            }
        }
        self.current = edge.target_id;
        self.next_operation = 0;
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }

    /// Execute a fast-path scalar/unit return back to an ordinary caller frame.
    #[inline]
    pub(crate) fn try_execute_fast_return(
        &mut self,
        returned: Option<(usize, ScalarType)>,
        has_structural_locals: bool,
        terminator: &Terminator,
        meter: &mut dyn terminal_work::ExecutionMeter,
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if self.account.is_some()
            || self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
            || !self.live_affine_frontier.is_empty()
            || !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.call_stack.is_empty()
            || self.returning_owned_activation()
            || self.activation_storage.has_ledgers()
        {
            return Ok(None);
        }
        if !self.structural_values.is_empty()
            && (has_structural_locals
                || !self.byte_sequence_values.is_empty()
                || !self.element_view_values.is_empty()
                || !self.scalar_array_values.is_empty()
                || !self.primitive_loan_values.is_empty()
                || !self.aggregate_argument_backings.is_empty()
                || !self.access_view_occurrences.is_empty())
        {
            return Ok(None);
        }
        // Peek caller to ensure it's a plain Scalar/Unit return with no loan completions.
        let Some(caller_ref) = self.call_stack.last() else {
            return Ok(None);
        };
        if !caller_ref.loan_completions.is_empty() {
            return Ok(None);
        }
        let caller_dst = match (&caller_ref.result, returned) {
            (SuspendedCallResult::Scalar(id), Some(_)) => Some(*id),
            (SuspendedCallResult::Unit, None) => None,
            _ => return Ok(None),
        };
        let returned_val = match returned {
            Some((slot, expected_type)) => {
                let Some(val) = self.values.get_dense(slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_type || !terminal_scalar_belongs_to_type(val) {
                    return Ok(None);
                }
                Some(val.clone())
            }
            None => None,
        };
        if let Err(error) = meter.charge_terminator(terminator) {
            return crate::boundary::results::meter_status(error)
                .map(crate::engine::execution::TerminatorFlow::Yield)
                .map(Some);
        }
        let caller = self.call_stack.pop().expect("checked non-empty");
        let _expected = self.restore_return_caller(caller);
        if !self.retired_descriptor_homes.is_empty() || self.scalar_array_values.has_retired() {
            self.retired_storage_dirty = true;
        }
        if let (Some(dst_id), Some(val)) = (caller_dst, returned_val) {
            self.values.insert(dst_id, val)?;
        }
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::effects::{
        TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    };
    use crate::boundary::results::{TerminalExecutionResult, TerminalExecutionStatus};
    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{IntegerSign, OperationId};
    use std::sync::Arc;
    use terminal_psi::{Block, OperationResult, TerminalMachine, ValueDeclaration};
    use terminal_work::WorkMeter;

    struct RejectingHandler;
    impl TerminalEffectHandler for RejectingHandler {
        fn handle_effect(
            &mut self,
            _: &TerminalEffect,
            _: crate::TerminalEffectMemory<'_>,
        ) -> Result<crate::TerminalEffectResult, TerminalEffectRejection> {
            unreachable!("pure test program emits no effects")
        }
    }

    fn u64_ty() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    fn val_decl(id: u64) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::Integer(u64_ty()),
            qualifications: Default::default(),
        }
    }

    fn run_module(module: terminal_psi::TerminalModule) -> TerminalExecutionResult {
        let program = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&module).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
            None,
            None,
        ));
        let mut execution =
            TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
                .unwrap();
        let mut meter = WorkMeter::with_budget(1_000);
        let mut handler = RejectingHandler;
        match execution.resume(&mut meter, &mut handler).unwrap() {
            TerminalExecutionStatus::Complete(result) => result,
            other @ TerminalExecutionStatus::SponsorExhausted(_)
            | other @ TerminalExecutionStatus::AwaitingEffect(_)
            | other @ TerminalExecutionStatus::HostComputationPending(_)
            | other @ TerminalExecutionStatus::Crashed(_)
            | other @ TerminalExecutionStatus::ExternalCompletion(_) => {
                panic!("expected Complete, got {other:?}")
            }
        }
    }

    #[test]
    fn pure_scalar_call_returning_via_slow_return_advances_caller_once() {
        let mut module = (**empty_program().catalogs).clone();
        let callee_id = MachineId::new(2).unwrap();
        let mut callee = module.machines[0].clone();
        callee.id = callee_id;
        let arg = val_decl(1);
        let one = val_decl(2);
        // ValueId above DENSE_LIMIT keeps `callee` pure-scalar while forcing
        // its `Return` terminator onto the slow `settle_return` path.
        let sum = val_decl(100_000);
        callee.contract.parameters = vec![arg];
        callee.contract.result = TerminalMachineResult::Scalar(sum);
        callee.blocks = vec![Block {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(one),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(1),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(sum),
                    OperationKind::WrappingIntegerAdd {
                        left: arg.id,
                        right: one.id,
                    },
                ),
            ],
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: sum.id,
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];
        module.machines.push(callee);

        let five = val_decl(1);
        let called = val_decl(2);
        let ten = val_decl(3);
        let total = val_decl(4);
        let caller = &mut module.machines[0];
        caller.contract.result = TerminalMachineResult::Scalar(total);
        caller.blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(five),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(5),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(called),
                OperationKind::Call {
                    callee: callee_id,
                    arguments: vec![five.id],
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Scalar(ten),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(10),
                },
            ),
            Operation::unsuspended(
                OperationId::new(4).unwrap(),
                OperationResult::Scalar(total),
                OperationKind::WrappingIntegerAdd {
                    left: called.id,
                    right: ten.id,
                },
            ),
        ];
        caller.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(2).unwrap(),
            value: total.id,
            cleanup_actions: Vec::new(),
        };

        assert_eq!(
            run_module(module),
            TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(16),
            })
        );
    }

    #[test]
    fn generic_call_returning_via_fast_return_does_not_skip_following_op() {
        let mut module = (**empty_program().catalogs).clone();
        let callee_id = MachineId::new(2).unwrap();
        let mut callee: TerminalMachine = module.machines[0].clone();
        callee.id = callee_id;
        callee.contract.result = TerminalMachineResult::Unit;
        callee.blocks = vec![Block {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: Vec::new(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];
        module.machines.push(callee);

        let answer = val_decl(1);
        let caller = &mut module.machines[0];
        caller.contract.result = TerminalMachineResult::Scalar(answer);
        // `CallUnit` takes the generic call path
        // while the pure-unit callee returns via `try_execute_fast_return`.
        caller.blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: callee_id,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(answer),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(42),
                },
            ),
        ];
        caller.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(2).unwrap(),
            value: answer.id,
            cleanup_actions: Vec::new(),
        };

        assert_eq!(
            run_module(module),
            TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(42),
            })
        );
    }

    #[test]
    fn vm_checks_the_call_and_continuation_even_on_a_recursive_edge() {
        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        let mut other = module.machines[0].clone();
        other.id = MachineId::new(2).unwrap();
        module.machines.push(other);
        let target = module.machines[0].id;
        let r = val_decl(1);
        module.machines[0].contract.result = TerminalMachineResult::Scalar(r);
        module.machines[0].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(r),
                OperationKind::Call {
                    callee: target,
                    arguments: vec![],
                    erased_arguments: vec![],
                    erased_proof_arguments: vec![],
                    requirement_obligations: vec![],
                    crash_continuations: vec![],
                },
            ));
        module.machines[0].blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: r.id,
            cleanup_actions: vec![],
        };
        let compiled = CompiledProgram::compile(&program);
        let checked = compiled.machine(&program, 0).unwrap();
        assert!(matches!(
            checked.blocks[0].ops[0],
            CompiledOp::PureScalarCall { callee_idx: 0, .. }
        ));
        assert!(compiled.machines[1].get().is_none());
        assert!(compiled.machine(&program, usize::MAX).is_err());

        let reject = |edit: fn(&mut CompiledMachine)| {
            let mut code = compiled.compile_machine(&program, 0);
            edit(&mut code);
            assert!(control::CheckedMachine::check(&program.catalogs, 0, code).is_none());
        };
        reject(|code| code.id = MachineId::new(2).unwrap());
        reject(|code| code.entry_block_id = BlockId::new(2).unwrap());
        reject(|code| code.blocks.clear());
        reject(|code| code.blocks[0].ops.clear());
        reject(|code| {
            code.blocks[0].ops[0] = CompiledOp::BooleanConstant {
                width: semantic_vocabulary::BooleanWidth::BYTE,
                dst: 0,
                value: true,
            }
        });
        reject(|code| {
            let CompiledOp::PureScalarCall { callee_idx, .. } = &mut code.blocks[0].ops[0] else {
                unreachable!()
            };
            *callee_idx = 1;
        });
        reject(|code| {
            let CompiledOp::PureScalarCall { dst, .. } = &mut code.blocks[0].ops[0] else {
                unreachable!()
            };
            *dst = Some((1, ValueId::new(2).unwrap()));
        });
        reject(|code| {
            code.blocks[0].terminator = CompiledTerminator::FastReturnUnit {
                has_structural_locals: false,
            }
        });

        let code = compiled.compile_machine(&program, 0);
        let mut source = (**program.catalogs).clone();
        source.machines[0].blocks[0].operations[0].suspension_crossing =
            Some(semantic_vocabulary::SuspensionCrossingId::new(1).unwrap());
        assert!(control::CheckedMachine::check(&source, 0, code).is_none());
    }

    #[test]
    fn vm_caches_rejection_and_does_not_skip_return_cleanup() {
        let mut program = empty_program();
        let compiled = CompiledProgram::compile(&program);
        let code = compiled.compile_machine(&program, 0);
        let source = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        let Terminator::ReturnUnit {
            cleanup_actions, ..
        } = &mut source.machines[0].blocks[0].terminator
        else {
            unreachable!()
        };
        cleanup_actions.push(terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
            PlaceId::new(1).unwrap(),
        ));
        assert!(control::CheckedMachine::check(source, 0, code).is_none());
        source.machines[0].entry = BlockId::new(2).unwrap();
        assert!(compiled.machine(&program, 0).is_err());
        assert!(matches!(compiled.machines[0].get(), Some(None)));
        assert!(compiled.machine(&program, 0).is_err());
    }

    #[test]
    fn lazy_vm_compilation_compiles_only_visited_machines_and_handles_overflow_ids() {
        let mut program = empty_program();
        let module = std::sync::Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut();
        let overflow_id = MachineId::new(70_000).unwrap();
        let mut second: TerminalMachine = module.machines[0].clone();
        second.id = overflow_id;
        second.contract.result = TerminalMachineResult::Unit;
        second.blocks = vec![Block {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: Vec::new(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];
        module.machines.push(second);

        let compiled = CompiledProgram::compile(&program);
        assert!(compiled.machines.iter().all(|slot| slot.get().is_none()));
        assert_eq!(compiled.machine_index(MachineId::new(1).unwrap()), Some(0));
        assert_eq!(compiled.machine_index(overflow_id), Some(1));
        assert_eq!(compiled.machine_index(MachineId::new(2).unwrap()), None);
        assert_eq!(
            compiled.machine_index(MachineId::new(70_001).unwrap()),
            None
        );

        let visited = compiled.machine(&program, 1).unwrap();
        assert_eq!(visited.id, overflow_id);
        assert!(compiled.machines[0].get().is_none());
        assert!(compiled.machines[1].get().is_some());
    }

    #[test]
    fn fast_array_table_reuses_slots_across_version_turnover() {
        let mut table = FastArrayTable::default();
        let field_a = terminal_psi::TerminalIdentityIndex(1);
        let field_b = terminal_psi::TerminalIdentityIndex(2);
        let val_one = TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(11),
        };
        let val_two = TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(22),
        };
        table.set(1, 100, field_a, 0, 4, val_one.clone());
        table.set(1, 100, field_b, 2, 4, val_two.clone());
        assert_eq!(table.get(1, 100, field_a, 0), Some(&val_one));
        assert_eq!(table.get(1, 100, field_b, 2), Some(&val_two));
        assert_eq!(table.active_count, 2);
        assert_eq!(table.arrays.len(), 2);

        // Version turnover resets active_count while keeping backing Vec slots.
        table.set(2, 100, field_b, 1, 4, val_one.clone());
        assert_eq!(table.active_count, 1);
        assert_eq!(table.arrays.len(), 2);
        assert_eq!(table.get(2, 100, field_a, 0), None);
        assert_eq!(table.get(2, 100, field_b, 2), None);
        assert_eq!(table.get(2, 100, field_b, 1), Some(&val_one));
    }

    #[test]
    fn fast_edge_distinguishes_self_rebind_swap_from_direct_binding() {
        let mut module = (**empty_program().catalogs).clone();
        let a0 = val_decl(1);
        let b0 = val_decl(2);
        let loop_a = val_decl(3);
        let loop_b = val_decl(4);
        let done_sum = val_decl(5);
        let cmp_flag = val_decl(6);
        let zero = val_decl(7);
        let entry = BlockId::new(1).unwrap();
        let swap_block = BlockId::new(2).unwrap();
        let done_block = BlockId::new(3).unwrap();
        let machine = &mut module.machines[0];
        machine.contract.result = TerminalMachineResult::Scalar(done_sum);
        machine.blocks = vec![
            Block {
                id: entry,
                parameters: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(1).unwrap(),
                        OperationResult::Scalar(a0),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(10),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(2).unwrap(),
                        OperationResult::Scalar(b0),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(30),
                        },
                    ),
                ],
                terminator: Terminator::Jump {
                    edge: EdgeId::new(1).unwrap(),
                    target: swap_block,
                    arguments: vec![a0.id, b0.id],
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
                assembly_exit: None,
            },
            Block {
                id: swap_block,
                parameters: vec![loop_a, loop_b],
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(3).unwrap(),
                        OperationResult::Scalar(zero),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(20),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(4).unwrap(),
                        OperationResult::Scalar(ValueDeclaration {
                            id: cmp_flag.id,
                            scalar_type: ScalarType::Boolean,
                            qualifications: Default::default(),
                        }),
                        OperationKind::IntegerLessThan {
                            left: loop_a.id,
                            right: zero.id,
                        },
                    ),
                ],
                terminator: Terminator::Conditional {
                    condition: cmp_flag.id,
                    when_true: terminal_psi::SuccessorEdge {
                        edge: EdgeId::new(2).unwrap(),
                        target: swap_block,
                        arguments: vec![loop_b.id, loop_a.id],
                        erased_arguments: Vec::new(),
                        erased_proof_arguments: Vec::new(),
                        structural_arguments: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                    when_false: terminal_psi::SuccessorEdge {
                        edge: EdgeId::new(3).unwrap(),
                        target: done_block,
                        arguments: vec![loop_a.id, loop_b.id],
                        erased_arguments: Vec::new(),
                        erased_proof_arguments: Vec::new(),
                        structural_arguments: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                },
                assembly_exit: None,
            },
            Block {
                id: done_block,
                parameters: vec![
                    ValueDeclaration {
                        id: ValueId::new(8).unwrap(),
                        scalar_type: ScalarType::Integer(u64_ty()),
                        qualifications: Default::default(),
                    },
                    ValueDeclaration {
                        id: ValueId::new(9).unwrap(),
                        scalar_type: ScalarType::Integer(u64_ty()),
                        qualifications: Default::default(),
                    },
                ],
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![Operation::unsuspended(
                    OperationId::new(5).unwrap(),
                    OperationResult::Scalar(done_sum),
                    OperationKind::WrappingIntegerSubtract {
                        left: ValueId::new(8).unwrap(),
                        right: ValueId::new(9).unwrap(),
                    },
                )],
                terminator: Terminator::Return {
                    edge: EdgeId::new(4).unwrap(),
                    value: done_sum.id,
                    cleanup_actions: Vec::new(),
                },
                assembly_exit: None,
            },
        ];

        let program = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&module).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(
                module.clone(),
            )),
            None,
            None,
        ));
        let compiled = CompiledProgram::compile(&program);
        let compiled_machine = compiled.machine(&program, 0).unwrap();
        // Entry jump writes (3, 4) from (1, 2): disjoint, no self-rebind.
        match &compiled_machine.blocks[0].terminator {
            CompiledTerminator::FastJump(edge) => assert!(!edge.has_self_rebind),
            other @ CompiledTerminator::FastConditional { .. }
            | other @ CompiledTerminator::FastReturnScalar { .. }
            | other @ CompiledTerminator::FastReturnUnit { .. }
            | other @ CompiledTerminator::Generic => panic!("expected FastJump, got {other:?}"),
        }
        // Conditional true edge swaps (3, 4) <- (4, 3): requires self-rebind staging.
        // Conditional false edge writes (8, 9) <- (3, 4): disjoint, no self-rebind.
        match &compiled_machine.blocks[1].terminator {
            CompiledTerminator::FastConditional {
                when_true,
                when_false,
                ..
            } => {
                assert!(when_true.has_self_rebind);
                assert!(!when_false.has_self_rebind);
            }
            other @ CompiledTerminator::FastJump(_)
            | other @ CompiledTerminator::FastReturnScalar { .. }
            | other @ CompiledTerminator::FastReturnUnit { .. }
            | other @ CompiledTerminator::Generic => {
                panic!("expected FastConditional, got {other:?}")
            }
        }

        let reject = |edit: fn(&mut CompiledMachine)| {
            let mut code = compiled.compile_machine(&program, 0);
            edit(&mut code);
            assert!(control::CheckedMachine::check(&module, 0, code).is_none());
        };
        reject(|code| {
            let CompiledTerminator::FastJump(edge) = &mut code.blocks[0].terminator else {
                unreachable!()
            };
            edge.target_block_idx = 2;
        });
        reject(|code| {
            let CompiledTerminator::FastConditional {
                when_true,
                when_false,
                ..
            } = &mut code.blocks[1].terminator
            else {
                unreachable!()
            };
            std::mem::swap(when_true, when_false);
        });
        reject(|code| {
            let CompiledTerminator::FastConditional { cond_slot, .. } =
                &mut code.blocks[1].terminator
            else {
                unreachable!()
            };
            *cond_slot += 1;
        });
        let mut extra_cleanup = module.clone();
        let Terminator::Conditional { when_false, .. } =
            &mut extra_cleanup.machines[0].blocks[1].terminator
        else {
            unreachable!()
        };
        when_false
            .cleanup_actions
            .push(terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
                PlaceId::new(1).unwrap(),
            ));
        assert!(
            control::CheckedMachine::check(
                &extra_cleanup,
                0,
                compiled.compile_machine(&program, 0)
            )
            .is_none()
        );

        // After 1 swap, loop_a=30, loop_b=10 -> 30 - 10 = 20.
        assert_eq!(
            run_module(module),
            TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(20),
            })
        );
    }

    #[test]
    fn fast_return_rejects_mismatched_scalar_type_and_result_kind() {
        let mut module = (**empty_program().catalogs).clone();
        let callee_id = MachineId::new(2).unwrap();
        let mut callee = module.machines[0].clone();
        callee.id = callee_id;
        let bad_bool = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Boolean,
            qualifications: Default::default(),
        };
        callee.contract.parameters = Vec::new();
        callee.contract.result = TerminalMachineResult::Scalar(val_decl(2));
        callee.blocks = vec![Block {
            id: callee.entry,
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(bad_bool),
                OperationKind::BooleanConstant { value: true },
            )],
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: bad_bool.id,
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];

        let caller_result = val_decl(1);
        module.machines[0].contract.parameters = Vec::new();
        module.machines[0].contract.result = TerminalMachineResult::Scalar(caller_result);
        module.machines[0].blocks = vec![Block {
            id: module.machines[0].entry,
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(caller_result),
                OperationKind::Call {
                    callee: callee_id,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            )],
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: caller_result.id,
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];
        module.machines.push(callee);

        let program = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&module).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(
                module.clone(),
            )),
            None,
            None,
        ));
        let compiled = CompiledProgram::compile(&program);
        let mut tampered = compiled.compile_machine(&program, 1);
        match &mut tampered.blocks[0].terminator {
            CompiledTerminator::FastReturnScalar { expected_type, .. } => {
                assert_eq!(*expected_type, ScalarType::Integer(u64_ty()));
                *expected_type = ScalarType::Boolean;
            }
            other @ CompiledTerminator::FastJump(_)
            | other @ CompiledTerminator::FastConditional { .. }
            | other @ CompiledTerminator::FastReturnUnit { .. }
            | other @ CompiledTerminator::Generic => {
                panic!("expected FastReturnScalar, got {other:?}")
            }
        }
        assert!(control::CheckedMachine::check(&module, 1, tampered).is_none());

        let mut execution =
            TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
                .unwrap();
        let mut meter = WorkMeter::with_budget(1_000);
        let mut handler = RejectingHandler;
        assert!(matches!(
            execution.resume(&mut meter, &mut handler),
            Err(TerminalInterpretError::ExecutionSite { cause, .. })
                if matches!(
                    cause.as_ref(),
                    TerminalInterpretError::VerifiedOperationMalformed { .. }
                )
        ));

        // ReturnUnit in a scalar-returning machine and Return in a unit-returning
        // machine must stay on the generic terminator path.
        let mut mismatched_unit = module.clone();
        mismatched_unit.machines[1].blocks[0].terminator = Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new(),
        };
        mismatched_unit.machines[1].contract.result = TerminalMachineResult::Scalar(val_decl(2));
        let unit_prog = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&mismatched_unit).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(
                mismatched_unit,
            )),
            None,
            None,
        ));
        assert!(matches!(
            CompiledProgram::compile(&unit_prog)
                .machine(&unit_prog, 1)
                .unwrap()
                .blocks[0]
                .terminator,
            CompiledTerminator::Generic
        ));

        let mut mismatched_scalar = module;
        mismatched_scalar.machines[1].contract.result = TerminalMachineResult::Unit;
        let scalar_prog = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&mismatched_scalar).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(
                mismatched_scalar,
            )),
            None,
            None,
        ));
        assert!(matches!(
            CompiledProgram::compile(&scalar_prog)
                .machine(&scalar_prog, 1)
                .unwrap()
                .blocks[0]
                .terminator,
            CompiledTerminator::Generic
        ));
    }

    #[test]
    fn integer_constant_rejects_out_of_range_literal_on_fast_and_slow_paths() {
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let make_module = |raw: u128| {
            let mut module = (**empty_program().catalogs).clone();
            let result = ValueDeclaration {
                id: ValueId::new(1).unwrap(),
                scalar_type: ScalarType::Integer(u8_ty),
                qualifications: Default::default(),
            };
            module.machines[0].contract.parameters = Vec::new();
            module.machines[0].contract.result = TerminalMachineResult::Scalar(result);
            module.machines[0].blocks = vec![Block {
                id: module.machines[0].entry,
                parameters: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(result),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(raw),
                    },
                )],
                terminator: Terminator::Return {
                    edge: EdgeId::new(1).unwrap(),
                    value: result.id,
                    cleanup_actions: Vec::new(),
                },
                assembly_exit: None,
            }];
            module
        };

        let valid_module = make_module(255);
        assert_eq!(
            run_module(valid_module),
            TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: u8_ty,
                value: IntegerValue::Unsigned(255),
            })
        );

        let invalid_module = make_module(300);
        let program = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&invalid_module).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(
                invalid_module,
            )),
            None,
            None,
        ));
        let compiled = CompiledProgram::compile(&program);
        assert!(matches!(
            compiled.machine(&program, 0).unwrap().blocks[0].ops[0],
            CompiledOp::Generic
        ));
        let mut execution =
            TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
                .unwrap();
        let mut meter = WorkMeter::with_budget(1_000);
        let mut handler = RejectingHandler;
        assert!(matches!(
            execution.resume(&mut meter, &mut handler),
            Err(TerminalInterpretError::ExecutionSite { cause, .. })
                if matches!(
                    cause.as_ref(),
                    TerminalInterpretError::VerifiedOperationMalformed { .. }
                )
        ));
    }

    #[test]
    fn fast_record_paths_enforce_write_only_read_and_linear_store_custody() {
        let mut module = (**empty_program().catalogs).clone();
        let scalar_field_identity = terminal_psi::TerminalIdentityIndex(1);
        let array_field_identity = terminal_psi::TerminalIdentityIndex(2);
        let elem_type_id = StructuralTypeId::new(1).unwrap();
        let array_type_id = StructuralTypeId::new(2).unwrap();
        let record_type_id = StructuralTypeId::new(3).unwrap();
        let make_decl = |id, shape| terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id,
            identity: Default::default(),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        module.types.structural_types.extend([
            make_decl(
                elem_type_id,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u64_ty())),
            ),
            make_decl(
                array_type_id,
                StructuralTypeShape::FixedArray {
                    element: elem_type_id,
                    length: terminal_psi::ArrayExtent::Literal(2),
                },
            ),
            make_decl(
                record_type_id,
                StructuralTypeShape::Record {
                    fields: vec![
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: StructuralFieldId::new(1).unwrap(),
                            identity: scalar_field_identity,
                            relevance: terminal_psi::BindingRelevance::Relevant,
                            field_type: terminal_psi::StructuralFieldType::Scalar(
                                ScalarType::Integer(u64_ty()),
                            ),
                            storage: None,
                        },
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: StructuralFieldId::new(2).unwrap(),
                            identity: array_field_identity,
                            relevance: terminal_psi::BindingRelevance::Relevant,
                            field_type: terminal_psi::StructuralFieldType::Structural(
                                array_type_id,
                            ),
                            storage: None,
                        },
                    ],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
            ),
        ]);

        let param_place = PlaceId::new(1).unwrap();
        let idx_val = val_decl(1);
        let read_field = val_decl(2);
        let read_elem = val_decl(3);
        module.machines[0].contract.parameters = vec![idx_val];
        module.machines[0].contract.structural_parameters =
            vec![terminal_psi::StructuralParameterDeclaration {
                position: 0,
                place: param_place,
                structural_type: record_type_id,
                access: StructuralAccess::WriteOnlyBorrow,
                multiplicity: StructuralMultiplicity::Linear,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            }];
        module.machines[0].contract.result = TerminalMachineResult::Scalar(read_field);
        module.machines[0].blocks = vec![Block {
            id: module.machines[0].entry,
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(read_field),
                    OperationKind::PrimitiveScalarRead {
                        source: param_place,
                        path: vec![StructuralPathSegment::Field(scalar_field_identity)],
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(read_elem),
                    OperationKind::PrimitiveScalarRead {
                        source: param_place,
                        path: vec![
                            StructuralPathSegment::Field(array_field_identity),
                            StructuralPathSegment::RuntimeIndex {
                                index: idx_val.id,
                                obligation: ObligationId::new(1).unwrap(),
                            },
                        ],
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(3).unwrap(),
                    OperationResult::Unit,
                    OperationKind::WriteOnlyPrimitiveStore {
                        destination: param_place,
                        path: vec![
                            StructuralPathSegment::Field(array_field_identity),
                            StructuralPathSegment::RuntimeIndex {
                                index: idx_val.id,
                                obligation: ObligationId::new(2).unwrap(),
                            },
                        ],
                        value: idx_val.id,
                        range_obligation: None,
                    },
                ),
            ],
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: read_field.id,
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];

        let program = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&module).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
            None,
            None,
        ));
        let compiled = CompiledProgram::compile(&program);
        let ops = &compiled.machine(&program, 0).unwrap().blocks[0].ops;
        assert!(matches!(ops[0], CompiledOp::Generic));
        assert!(matches!(ops[1], CompiledOp::Generic));
        assert!(matches!(ops[2], CompiledOp::Generic));

        let arguments = [TerminalStructuralValue {
            opaque_identity: 1,
            structural_type: record_type_id,
            path: Vec::new(),
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        }];
        let scalar_fields = [crate::TerminalStructuralScalarFieldValue {
            argument_index: 0,
            path: Vec::new(),
            field: StructuralFieldId::new(1).unwrap(),
            value: TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(42),
            },
        }];
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(0),
            }],
            crate::TerminalStructuralInputs {
                arguments: &arguments,
                scalar_fields: &scalar_fields,
                ..Default::default()
            },
            None,
            None,
        )
        .unwrap();
        let mut meter = WorkMeter::with_budget(1_000);
        let mut handler = RejectingHandler;
        assert!(matches!(
            execution.resume(&mut meter, &mut handler),
            Err(TerminalInterpretError::ExecutionSite { cause, .. })
                if matches!(
                    cause.as_ref(),
                    TerminalInterpretError::VerifiedOperationMalformed { .. }
                )
        ));
    }
}
