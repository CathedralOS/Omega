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

mod compile;
mod control;
#[path = "vm/dispatch/dispatch.rs"]
mod dispatch;

#[cfg(test)]
mod tests;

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
    BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ObligationId, PlaceId,
    ScalarType, StructuralFieldId, StructuralTypeId, ValueId,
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

#[derive(Debug, Clone, Copy)]
pub(crate) enum FastStorePathStep {
    Field(terminal_psi::TerminalIdentityIndex),
    FixedIndex(u64),
    RuntimeIndex { index_slot: usize, array_len: u64 },
}

#[derive(Debug)]
pub(crate) struct PrecomputedZeroedPlan {
    pub(crate) scalar_fields: std::sync::Arc<
        [(
            std::sync::Arc<[StructuralPathSegment]>,
            crate::boundary::values::StructuralFieldNamespace,
            StructuralFieldId,
            TerminalScalarValue,
        )],
    >,
    pub(crate) cases: std::sync::Arc<
        [(
            std::sync::Arc<[StructuralPathSegment]>,
            StructuralTypeId,
            semantic_vocabulary::StructuralCaseId,
        )],
    >,
    pub(crate) arrays:
        std::sync::Arc<[(std::sync::Arc<[StructuralPathSegment]>, StructuralTypeId)]>,
}

#[derive(Debug)]
pub(crate) enum FastPlainFieldInit {
    Scalar {
        namespace: crate::boundary::values::StructuralFieldNamespace,
        field: StructuralFieldId,
        value_slot: usize,
        scalar_type: ScalarType,
    },
    Structural {
        path: std::sync::Arc<[StructuralPathSegment]>,
        source: PlaceId,
        expected_type: StructuralTypeId,
        source_is_affine: bool,
    },
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum PlainMoveTarget {
    Result(PlaceId),
    VacantLocal(PlaceId),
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
        args: VmPoolRange,
        dst: Option<(usize, ValueId)>,
    },
    /// Direct unit, scalar, or plain structural call to a machine taking
    /// only unrestricted borrowed structural parameters (or none) and dense
    /// scalar parameters.
    FastBorrowedCall {
        callee_idx: usize,
        scalar_args: VmPoolRange,
        structural_args: VmPoolRange,
        dst: FastCallDestination,
    },
    /// Direct construction of a plain scalar-only record with no structural
    /// fields, no consumed operands, and no claims.
    FastEstablishScalarRecord {
        place: PlaceId,
        structural_type: StructuralTypeId,
        is_affine: bool,
        fields: VmPoolRange,
    },
    /// Direct whole or single-field copy of a shared immutable byte-sequence
    /// or element-view descriptor.
    FastSharedDescriptorCopy {
        source: PlaceId,
        expected_source_type: StructuralTypeId,
        field: Option<terminal_psi::TerminalIdentityIndex>,
        result_place: PlaceId,
        result_type: StructuralTypeId,
        result_qualifications: VmPoolRange,
        is_affine: bool,
        kind: FastDescriptorKind,
    },
    /// Direct whole or single-field copy of a plain scalar-only record.
    FastCopyScalarRecord {
        source: PlaceId,
        expected_source_type: StructuralTypeId,
        parent_field: Option<terminal_psi::TerminalIdentityIndex>,
        result_place: PlaceId,
        result_type: StructuralTypeId,
        is_affine: bool,
        fields: VmPoolRange,
    },
    /// Direct whole or single-field store of a plain scalar-only record.
    FastStoreScalarRecord {
        destination: PlaceId,
        expected_destination_type: StructuralTypeId,
        parent_field: Option<terminal_psi::TerminalIdentityIndex>,
        source: PlaceId,
        expected_source_type: StructuralTypeId,
        is_vacant: bool,
        destination_is_affine: bool,
        source_is_affine: bool,
        fields: VmPoolRange,
    },
    /// Direct immutable shared byte-sequence subslice.
    FastByteSequenceSubslice {
        source: PlaceId,
        expected_source_type: StructuralTypeId,
        start_slot: usize,
        end_slot: usize,
        length_slot: usize,
        result_place: PlaceId,
        result_type: StructuralTypeId,
        is_affine: bool,
    },
    /// Direct establishment of an unqualified unrestricted/affine vacant
    /// structural local.
    FastEstablishStructuralLocal {
        place: PlaceId,
        structural_type: StructuralTypeId,
        is_affine: bool,
    },
    /// Direct empty-path release of a shared byte-sequence or element-view
    /// descriptor.
    FastReleaseDescriptor {
        source: PlaceId,
        expected_type: StructuralTypeId,
        kind: FastDescriptorKind,
        owns_unrestricted: bool,
        records_retired_home: bool,
    },
    /// Direct length read of a whole byte-sequence descriptor.
    FastByteSequenceLength {
        dst: usize,
        source: PlaceId,
        expected_type: StructuralTypeId,
    },
    /// Direct little-endian 1/4/8-byte read from an immutable byte-sequence descriptor.
    FastByteSequenceRead {
        dst: usize,
        source: PlaceId,
        expected_type: StructuralTypeId,
        index_slot: usize,
        length_slot: usize,
        result_int_type: IntegerType,
        width: u8,
    },
    /// Direct length read of a whole element-view descriptor.
    FastElementViewLength {
        dst: usize,
        source: PlaceId,
        expected_type: StructuralTypeId,
    },
    /// Direct read of a single non-atomic scalar field of a record place.
    FastRecordFieldRead {
        dst: usize,
        source: PlaceId,
        expected_type: StructuralTypeId,
        field: StructuralFieldId,
        scalar_type: ScalarType,
    },
    /// Pre-validated write of a scalar field on a mutable/owned record place
    /// along an optional static field-only path.
    FastRecordFieldStore {
        destination: PlaceId,
        expected_type: StructuralTypeId,
        path: std::sync::Arc<[StructuralPathSegment]>,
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
    /// Pre-validated establishment of a plain non-linear scalar sum case.
    FastEstablishScalarCase {
        place: PlaceId,
        structural_type: StructuralTypeId,
        result_case: semantic_vocabulary::StructuralCaseId,
        is_affine: bool,
        fields: std::sync::Arc<
            [(
                crate::boundary::values::StructuralFieldNamespace,
                StructuralFieldId,
                usize,
                ScalarType,
            )],
        >,
    },
    /// Pre-validated store of a plain inline record/sum into an inline field/array path.
    FastStorePlainInline {
        destination: PlaceId,
        expected_destination_type: StructuralTypeId,
        steps: std::sync::Arc<[FastStorePathStep]>,
        source: PlaceId,
        expected_source_type: StructuralTypeId,
        is_vacant: bool,
        source_is_affine: bool,
    },
    /// Pre-computed zeroed initialization plan for a plain non-linear value with no overlays.
    FastEstablishZeroed {
        place: PlaceId,
        structural_type: StructuralTypeId,
        is_affine: bool,
        plan: std::sync::Arc<PrecomputedZeroedPlan>,
    },
    /// Pre-validated establishment of a plain non-linear sum case with scalar and/or owned plain inline fields.
    FastEstablishPlainCase {
        place: PlaceId,
        structural_type: StructuralTypeId,
        result_case: semantic_vocabulary::StructuralCaseId,
        is_affine: bool,
        fields: std::sync::Arc<[FastPlainFieldInit]>,
    },
    /// Pre-validated establishment of a plain non-linear record with scalar and/or owned plain inline fields.
    FastEstablishPlainRecord {
        place: PlaceId,
        structural_type: StructuralTypeId,
        is_affine: bool,
        fields: std::sync::Arc<[FastPlainFieldInit]>,
    },
    /// Transfer a complete affine value without copying its backing rows.
    FastMovePlainValue {
        source: PlaceId,
        target: PlainMoveTarget,
        structural_type: StructuralTypeId,
    },
    /// Pre-validated whole or single-field copy of an unrestricted plain inline value.
    FastCopyPlainInline {
        source: PlaceId,
        expected_source_type: StructuralTypeId,
        parent_field: Option<terminal_psi::TerminalIdentityIndex>,
        result_place: PlaceId,
        result_type: StructuralTypeId,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BorrowedParamKind {
    Plain,
    MutablePlain,
    SharedByteSequence,
    SharedElementView,
    OwnedPlain { is_affine: bool },
    OwnedByteSequence { is_affine: bool },
    OwnedElementView { is_affine: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) struct VmPoolRange {
    pub(crate) start: u32,
    pub(crate) len: u32,
}

impl VmPoolRange {
    pub(crate) const EMPTY: Self = Self { start: 0, len: 0 };

    #[inline]
    pub(crate) fn slice<T>(self, pool: &[T]) -> &[T] {
        let start = self.start as usize;
        let end = start + self.len as usize;
        &pool[start..end]
    }
}

#[derive(Debug, Default)]
pub(crate) struct CompiledMachinePools {
    pub(crate) ops: std::sync::Arc<[CompiledOp]>,
    pub(crate) slot_indices: std::sync::Arc<[usize]>,
    pub(crate) param_slots: std::sync::Arc<[(usize, ScalarType)]>,
    pub(crate) structural_args: std::sync::Arc<[FastStructuralArg]>,
    pub(crate) record_fields: std::sync::Arc<[(StructuralFieldId, usize, ScalarType)]>,
    pub(crate) field_ids: std::sync::Arc<[StructuralFieldId]>,
    pub(crate) domains: std::sync::Arc<[semantic_vocabulary::StructuralDomainId]>,
    pub(crate) edge_rebinds: std::sync::Arc<[FastEdgeRebind]>,
    pub(crate) places: std::sync::Arc<[PlaceId]>,
    pub(crate) cleanups: std::sync::Arc<[FastCleanupAction]>,
    pub(crate) structural_results: std::sync::Arc<[terminal_psi::StructuralOperationResult]>,
}

#[derive(Debug)]
pub(crate) struct FastStructuralArg {
    pub(crate) place: PlaceId,
    pub(crate) expected_type: StructuralTypeId,
    pub(crate) required_qualifications: VmPoolRange,
    pub(crate) kind: BorrowedParamKind,
}

#[derive(Debug)]
pub(crate) struct FastEdgeRebind {
    pub(crate) arg_place: PlaceId,
    pub(crate) param_place: PlaceId,
    pub(crate) expected_type: StructuralTypeId,
    pub(crate) required_qualifications: VmPoolRange,
    pub(crate) kind: BorrowedParamKind,
}

impl BorrowedParamKind {
    #[inline]
    pub(crate) fn is_owned(self) -> bool {
        matches!(
            self,
            Self::OwnedPlain { .. }
                | Self::OwnedByteSequence { .. }
                | Self::OwnedElementView { .. }
        )
    }

    #[inline]
    pub(crate) fn is_affine_owned(self) -> bool {
        matches!(
            self,
            Self::OwnedPlain { is_affine: true }
                | Self::OwnedByteSequence { is_affine: true }
                | Self::OwnedElementView { is_affine: true }
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FastDescriptorKind {
    ByteSequence,
    ElementView,
}

#[derive(Debug)]
pub(crate) enum FastCallDestination {
    Unit,
    Scalar { slot: usize, id: ValueId },
    Structural(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FastCleanupAction {
    DiscardRoot(PlaceId),
    RetireHome(PlaceId),
}

#[derive(Debug)]
pub(crate) struct FastEdge {
    pub(crate) edge: EdgeId,
    pub(crate) target_id: BlockId,
    pub(crate) target_block_idx: usize,
    pub(crate) arg_slots: VmPoolRange,
    pub(crate) param_slots: VmPoolRange,
    /// True when writing `param_slots[i]` before reading a later `arg_slots[j]`
    /// (`j > i`) could clobber that source slot, requiring simultaneous staging.
    pub(crate) has_self_rebind: bool,
    /// Borrowed structural block parameters that rebind directly from a live
    /// borrowed structural place.
    pub(crate) rebind_places: VmPoolRange,
    /// Sorted structural places defined in `target_id` or in non-dominating
    /// blocks that must be retired if live when entering `target_id`.
    pub(crate) retire_places: VmPoolRange,
    /// True if any entry in `retire_places` is produced by `EstablishPrimitiveLocal`.
    pub(crate) retire_has_primitive_locals: bool,
    /// Trivial whole-place cleanup actions (`DiscardRoot` / `RetireHome`) to
    /// run before installing the successor's bindings.
    pub(crate) cleanup_actions: VmPoolRange,
    /// True when the enclosing machine returns a structural value and
    /// `DiscardRoot` / `RetireHome` must record retired producer homes.
    pub(crate) records_retired_homes: bool,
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
        has_primitive_locals: bool,
        cleanup_actions: VmPoolRange,
    },
    FastReturnUnit {
        has_primitive_locals: bool,
        cleanup_actions: VmPoolRange,
    },
    FastReturnStructural {
        source: PlaceId,
        expected_type: StructuralTypeId,
        expected_qualifications: VmPoolRange,
        multiplicity: StructuralMultiplicity,
        has_primitive_locals: bool,
        cleanup_actions: VmPoolRange,
    },
    Generic,
}

#[derive(Debug)]
pub(crate) struct CompiledBlock {
    pub(crate) ops: VmPoolRange,
    pub(crate) terminator: CompiledTerminator,
}

#[derive(Debug)]
pub(crate) struct CompiledMachine {
    pub(crate) id: MachineId, // Source machine identity; verified against `module.machines[idx]`.
    pub(crate) entry_block_id: BlockId, // Entry block ID entered on fast call dispatch.
    pub(crate) blocks: std::sync::Arc<[CompiledBlock]>, // Indexed 1:1 with `TerminalMachine::blocks`.
    pub(crate) scalar_params: VmPoolRange, // Dense `(slot, type)` pairs for entry scalar parameters in `pools.param_slots`.
    pub(crate) structural_params: std::sync::Arc<[(PlaceId, StructuralTypeId, BorrowedParamKind)]>, // Entry borrowed structural parameters for `FastBorrowedCall`.
    pub(crate) pools: CompiledMachinePools, // Flat per-machine bytecode and operand side-pools.
}

impl CompiledMachine {
    #[inline]
    pub(crate) fn block_index(
        &self,
        machine: &terminal_psi::TerminalMachine,
        id: BlockId,
    ) -> Option<usize> {
        let block_position = usize::try_from(id.get().checked_sub(1)?).ok()?;
        if machine
            .blocks
            .get(block_position)
            .is_some_and(|block| block.id == id)
        {
            return Some(block_position);
        }
        machine.blocks.iter().position(|block| block.id == id)
    }
}

#[derive(Debug)]
pub(crate) struct CompiledProgram {
    /// Lazily compiled per-machine bytecode, indexed in `module.machines` order.
    machines: std::sync::Arc<[std::sync::OnceLock<Option<control::CheckedMachine>>]>,
    /// Dense lookup from `MachineId::get() - 1` -> index in `machines` (u32::MAX if absent).
    dense_machine_map: std::sync::Arc<[u32]>,
    /// Sorted fallback map for machine IDs above the dense table cap.
    overflow_machine_map: std::sync::Arc<[(MachineId, usize)]>,
    /// Lazily classified pure-scalar eligibility per machine (0=unclassified, 1=false, 2=true).
    pure_scalar_states: std::sync::Arc<[std::sync::atomic::AtomicU8]>,
    /// Lazily classified fast-structural call eligibility per machine (0=unclassified, 1=false, 2=true).
    borrowed_callable_states: std::sync::Arc<[std::sync::atomic::AtomicU8]>,
}
