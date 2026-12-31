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
// cache one version-tagged object at a time. Sparse field identities and
// element offsets index only the slots touched in the current version.

mod compile;
mod control;
#[path = "vm/dispatch/dispatch.rs"]
mod dispatch;
pub(crate) use dispatch::DispatchScratch;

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
    RestrictedScalar {
        namespace: crate::boundary::values::StructuralFieldNamespace,
        field: StructuralFieldId,
        value_slot: usize,
        scalar_type: ScalarType,
        restriction: terminal_psi::StructuralFieldType,
    },
    Structural {
        path: std::sync::Arc<[StructuralPathSegment]>,
        source: PlaceId,
        expected_type: StructuralTypeId,
        source_is_affine: bool,
    },
    ByteArray {
        path: std::sync::Arc<[StructuralPathSegment]>,
        source: PlaceId,
        expected_type: StructuralTypeId,
        length: usize,
        source_is_affine: bool,
    },
    ImmutableByteField {
        namespace: crate::boundary::values::StructuralFieldNamespace,
        field: StructuralFieldId,
        source: PlaceId,
        expected_type: StructuralTypeId,
        field_type: terminal_psi::StructuralFieldType,
        source_is_affine: bool,
    },
    ImmutableByteDescriptor {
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
    /// Direct establishment of an unrestricted, unqualified, claim-free primitive local.
    FastEstablishPrimitiveLocal {
        place: PlaceId,
        structural_type: StructuralTypeId,
        value_slot: usize,
        scalar_type: ScalarType,
    },
    /// Direct establishment of an unrestricted, unqualified, claim-free scalar array.
    FastEstablishScalarArray {
        place: PlaceId,
        structural_type: StructuralTypeId,
        scalar_type: ScalarType,
        element_slots: VmPoolRange,
    },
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
    /// scalar array, either a whole place or a record field.
    FastFixedArrayRead {
        dst: usize,
        source: PlaceId,
        expected_type: StructuralTypeId,
        field_identity: Option<terminal_psi::TerminalIdentityIndex>,
        index_slot: usize,
        array_len: u64,
        scalar_type: ScalarType,
    },
    /// Pre-validated write of a runtime-indexed element of a fixed-size
    /// primitive scalar array or array field on a writable parameter.
    FastFixedArrayStore {
        destination: PlaceId,
        expected_type: StructuralTypeId,
        field_identity: Option<terminal_psi::TerminalIdentityIndex>,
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
    Cold,
}

impl CompiledOp {
    #[inline]
    pub(crate) const fn is_hot_straight_line(&self) -> bool {
        match self {
            Self::IntegerConstant { .. }
            | Self::BooleanConstant { .. }
            | Self::BoolNot { .. }
            | Self::BoolEq { .. }
            | Self::IntCmp { .. }
            | Self::IntBinOp { .. }
            | Self::IntCast { .. }
            | Self::FastRecordFieldRead { .. }
            | Self::FastRecordFieldStore { .. }
            | Self::FastFixedArrayRead { .. }
            | Self::FastFixedArrayStore { .. } => true,
            Self::IntBitNot { .. }
            | Self::FastEstablishPrimitiveLocal { .. }
            | Self::FastEstablishScalarArray { .. }
            | Self::PureScalarCall { .. }
            | Self::FastBorrowedCall { .. }
            | Self::FastEstablishScalarRecord { .. }
            | Self::FastSharedDescriptorCopy { .. }
            | Self::FastCopyScalarRecord { .. }
            | Self::FastStoreScalarRecord { .. }
            | Self::FastByteSequenceSubslice { .. }
            | Self::FastEstablishStructuralLocal { .. }
            | Self::FastReleaseDescriptor { .. }
            | Self::FastByteSequenceLength { .. }
            | Self::FastByteSequenceRead { .. }
            | Self::FastElementViewLength { .. }
            | Self::FastEstablishScalarCase { .. }
            | Self::FastStorePlainInline { .. }
            | Self::FastEstablishZeroed { .. }
            | Self::FastEstablishPlainCase { .. }
            | Self::FastEstablishPlainRecord { .. }
            | Self::FastMovePlainValue { .. }
            | Self::FastCopyPlainInline { .. }
            | Self::Cold => false,
        }
    }
}

const DENSE_POSITION_LIMIT: usize = 4096;

/// Epoch-tagged direct `(chunk_index, entry_index)` index into
/// `structural_scalar_fields` for a single `(version, identity)` owner.
/// Valid for both reads and in-place local writes while `version` is unchanged.
#[derive(Debug, Default)]
pub(crate) struct FlatFieldPositions {
    owner: Option<(u64, u64)>,
    epoch: u64,
    dense: arena::IdTable<StructuralFieldId, (u64, u32, u32)>,
    overflow: arena::DirectProbeTable<u64, (u32, u32)>,
}

impl FlatFieldPositions {
    #[inline]
    fn reset_owner(&mut self, version: u64, identity: u64) {
        self.owner = Some((version, identity));
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            for entry in self.dense.values_mut() {
                entry.0 = 0;
            }
        }
        self.overflow.clear();
    }

    #[inline(always)]
    pub(crate) fn get(&self, version: u64, identity: u64, field_id: u64) -> Option<(u32, u32)> {
        if self.owner != Some((version, identity)) {
            return None;
        }
        if field_id > 0 && field_id <= DENSE_POSITION_LIMIT as u64 {
            let &(entry_epoch, chunk_index, entry_index) =
                self.dense.as_slice().get((field_id - 1) as usize)?;
            (entry_epoch == self.epoch).then_some((chunk_index, entry_index))
        } else {
            self.get_overflow_cold(field_id)
        }
    }

    #[cold]
    #[inline(never)]
    fn get_overflow_cold(&self, field_id: u64) -> Option<(u32, u32)> {
        self.overflow.get(field_id)
    }

    #[inline]
    pub(crate) fn set(&mut self, version: u64, identity: u64, field_id: u64, position: (u32, u32)) {
        if self.owner != Some((version, identity)) {
            self.reset_owner(version, identity);
        }
        if field_id > 0 && field_id <= DENSE_POSITION_LIMIT as u64 {
            let slot_index = (field_id - 1) as usize;
            while self.dense.len() <= slot_index {
                let _ = self.dense.push((0, 0, 0));
            }
            self.dense.values_mut()[slot_index] = (self.epoch, position.0, position.1);
        } else {
            self.overflow.insert(field_id, position);
        }
    }
}

/// Epoch-tagged direct `(chunk_index, entry_index)` index into
/// `structural_primitive_storage` for fixed-array elements of a single
/// `(version, identity)` owner. Reuses flat slot spans across version turnover.
#[derive(Debug, Default)]
pub(crate) struct FlatArrayPositions {
    owner: Option<(u64, u64, bool)>,
    epoch: u64,
    fields: arena::IdTable<StructuralFieldId, (u64, u32, u32)>, // (epoch, base_offset, span_len)
    slots: arena::IdTable<ValueId, (u64, u32, u32)>,            // (epoch, chunk_index, entry_index)
    slots_used: usize,
    overflow: arena::DirectProbeTable<(u32, u64), (u32, u32)>,
}

impl FlatArrayPositions {
    #[inline]
    fn reset_owner(&mut self, version: u64, identity: u64, root: bool) {
        self.owner = Some((version, identity, root));
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            for entry in self.fields.values_mut() {
                entry.0 = 0;
            }
            for entry in self.slots.values_mut() {
                entry.0 = 0;
            }
        }
        self.slots_used = 0;
        self.overflow.clear();
    }

    #[inline(always)]
    pub(crate) fn get(
        &self,
        version: u64,
        identity: u64,
        field_identity: Option<u32>,
        element_index: u64,
    ) -> Option<(u32, u32)> {
        if self.owner != Some((version, identity, field_identity.is_none())) {
            return None;
        }
        let field_identity = field_identity.unwrap_or(0);
        if (field_identity as usize) < DENSE_POSITION_LIMIT
            && let Some(&(field_epoch, base, span_len)) =
                self.fields.as_slice().get(field_identity as usize)
            && field_epoch == self.epoch
            && element_index < u64::from(span_len)
        {
            let &(slot_epoch, chunk_index, entry_index) = self
                .slots
                .as_slice()
                .get(base as usize + element_index as usize)?;
            return (slot_epoch == self.epoch).then_some((chunk_index, entry_index));
        }
        self.get_overflow_cold(field_identity, element_index)
    }

    #[cold]
    #[inline(never)]
    fn get_overflow_cold(&self, field_identity: u32, element_index: u64) -> Option<(u32, u32)> {
        self.overflow.get((field_identity, element_index))
    }

    #[inline]
    pub(crate) fn set(
        &mut self,
        version: u64,
        identity: u64,
        field_identity: Option<u32>,
        array_len: u64,
        element_index: u64,
        position: (u32, u32),
    ) {
        if self.owner != Some((version, identity, field_identity.is_none())) {
            self.reset_owner(version, identity, field_identity.is_none());
        }
        let field_identity = field_identity.unwrap_or(0);
        if (field_identity as usize) < DENSE_POSITION_LIMIT
            && array_len <= DENSE_POSITION_LIMIT as u64
            && element_index < array_len
        {
            let field_slot = field_identity as usize;
            while self.fields.len() <= field_slot {
                let _ = self.fields.push((0, 0, 0));
            }
            let (field_epoch, base, span_len) = self.fields.as_slice()[field_slot];
            let base_offset = if field_epoch == self.epoch && u64::from(span_len) >= array_len {
                base as usize
            } else {
                let len_usize = array_len as usize;
                let allocated_base = self.slots_used;
                if let Some(next_used) = allocated_base.checked_add(len_usize)
                    && u32::try_from(allocated_base).is_ok()
                {
                    while self.slots.len() < next_used {
                        let _ = self.slots.push((0, 0, 0));
                    }
                    self.slots_used = next_used;
                    self.fields.values_mut()[field_slot] =
                        (self.epoch, allocated_base as u32, len_usize as u32);
                    allocated_base
                } else {
                    self.overflow
                        .insert((field_identity, element_index), position);
                    return;
                }
            };
            self.slots.values_mut()[base_offset + element_index as usize] =
                (self.epoch, position.0, position.1);
        } else {
            self.overflow
                .insert((field_identity, element_index), position);
        }
    }
}

pub(crate) type FastFieldTable = FlatFieldPositions;
pub(crate) type FastArrayTable = FlatArrayPositions;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BorrowedParamKind {
    Plain,
    MutablePlain,
    SharedByteSequence,
    SharedElementView,
    PrimitiveLoan { access: StructuralAccess },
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

    #[inline(always)]
    pub(crate) fn slice<T>(self, pool: &[T]) -> &[T] {
        if self.len == 0 {
            return &[];
        }
        let start = self.start as usize;
        let end = start + self.len as usize;
        &pool[start..end]
    }
}

#[derive(Debug, Default)]
pub(crate) struct CompiledMachinePools {
    pub(crate) ops: std::sync::Arc<[CompiledOp]>,
    pub(crate) op_charge_sites: std::sync::Arc<[(semantic_vocabulary::OperationId, u64)]>,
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

#[inline]
pub(crate) fn compute_retire_dense_mask(places: &[PlaceId]) -> Option<[u64; 4]> {
    let mut mask = [0u64; 4];
    for &place in places {
        let index = place.get() - 1;
        if index >= 256 {
            return None;
        }
        let slot = index as usize;
        mask[slot >> 6] |= 1u64 << (slot & 63);
    }
    Some(mask)
}

#[derive(Debug)]
pub(crate) struct FastEdge {
    pub(crate) edge: EdgeId,
    pub(crate) edge_units: u64,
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
    /// Bitmask over `PlaceId` `1..=256` when every entry in `retire_places`
    /// lies within `1..=256`, allowing O(1) live-retire intersection.
    pub(crate) retire_dense_mask: Option<[u64; 4]>,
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
        edge: EdgeId,
        edge_units: u64,
        value_slot: usize,
        expected_type: ScalarType,
        has_primitive_locals: bool,
        cleanup_actions: VmPoolRange,
    },
    FastReturnUnit {
        edge: EdgeId,
        edge_units: u64,
        has_primitive_locals: bool,
        cleanup_actions: VmPoolRange,
    },
    FastReturnStructural {
        edge: EdgeId,
        edge_units: u64,
        source: PlaceId,
        expected_type: StructuralTypeId,
        expected_qualifications: VmPoolRange,
        multiplicity: StructuralMultiplicity,
        has_primitive_locals: bool,
        cleanup_actions: VmPoolRange,
    },
    Cold,
}

#[derive(Debug)]
pub(crate) struct CompiledBlock {
    pub(crate) ops: VmPoolRange,
    /// Sum of work units for all ops in this block when every op is a pure hot
    /// straight-line op with `units >= 1`, enabling block-level deferred metering.
    pub(crate) straight_line_op_units: Option<u64>,
    pub(crate) terminator: CompiledTerminator,
    pub(crate) retire_places: VmPoolRange,
    pub(crate) retire_has_primitive_locals: bool,
}

#[derive(Debug)]
pub(crate) struct CompiledMachine {
    block_slots: BlockSlots,
    pub(crate) id: MachineId, // Source machine identity; verified against `module.machines[idx]`.
    pub(crate) entry_block_id: BlockId, // Entry block ID entered on fast call dispatch.
    pub(crate) entry_block_idx: usize, // Verified index of `entry_block_id` in `blocks`.
    pub(crate) blocks: std::sync::Arc<[CompiledBlock]>, // Indexed 1:1 with `TerminalMachine::blocks`.
    pub(crate) scalar_params: VmPoolRange, // Dense `(slot, type)` pairs for entry scalar parameters in `pools.param_slots`.
    pub(crate) structural_params: std::sync::Arc<[(PlaceId, StructuralTypeId, BorrowedParamKind)]>, // Entry borrowed structural parameters for `FastBorrowedCall`.
    pub(crate) primitive_local_places: VmPoolRange, // Places produced by `EstablishPrimitiveLocal` in this machine.
    pub(crate) loan_completion_ops: std::sync::Arc<[semantic_vocabulary::OperationId]>, // Sorted unique operation IDs with loan completions.
    pub(crate) pools: CompiledMachinePools, // Flat per-machine bytecode and operand side-pools.
}

impl CompiledMachine {
    #[inline]
    pub(crate) fn has_loan_completion(&self, operation: semantic_vocabulary::OperationId) -> bool {
        self.loan_completion_ops.binary_search(&operation).is_ok()
    }

    #[inline]
    pub(crate) fn block_index(
        &self,
        body: crate::embedding::program::body_view::MachineBodyView<'_>,
        id: BlockId,
    ) -> Option<usize> {
        self.block_slots
            .lookup(id)
            .filter(|&slot| body.block_id_at(slot) == Some(id))
    }
}

#[derive(Debug)]
enum BlockSlots {
    Dense(usize),
    Sparse(arena::FlatFnvMap<u64, usize>),
}

impl BlockSlots {
    fn new(body: crate::embedding::program::body_view::MachineBodyView<'_>) -> Self {
        let block_count = body.block_count();
        if (0..block_count).all(|slot| {
            body.block_id_at(slot)
                .is_some_and(|id| id.get() == slot as u64 + 1)
        }) {
            return Self::Dense(block_count);
        }
        let mut slots = arena::FlatFnvMap::with_capacity(block_count);
        for slot in 0..block_count {
            if let Some(id) = body.block_id_at(slot) {
                slots.insert(id.get(), slot);
            }
        }
        Self::Sparse(slots)
    }

    fn lookup(&self, id: BlockId) -> Option<usize> {
        match self {
            Self::Dense(count) => usize::try_from(id.get().checked_sub(1)?)
                .ok()
                .filter(|slot| slot < count),
            Self::Sparse(slots) => slots.get(id.get()).copied(),
        }
    }
}

pub(crate) use compile::structural_type_is_claim_free;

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
    /// Lazily cached claim-free status per `StructuralTypeId::get() - 1` (0=unclassified, 1=false, 2=true).
    claim_free_type_states: std::sync::Arc<[std::sync::atomic::AtomicU8]>,
    /// Lazily cached plain inline value status per `StructuralTypeId::get() - 1` (0=unclassified, 1=false, 2=true).
    plain_inline_type_states: std::sync::Arc<[std::sync::atomic::AtomicU8]>,
    /// Lazily cached boundary check flags per `BoundaryMachineId::get() - 1`
    /// (bit 0b001=computed, 0b010=requires_checked_non_observation, 0b100=requires_checked_result,
    /// 0b01000=has_owned_non_unrestricted_param).
    boundary_check_states: std::sync::Arc<[std::sync::atomic::AtomicU8]>,
    /// Lazily cached `ZeroedStructuralStorage` plans per `StructuralTypeId::get() - 1`
    /// when `established_fields` is empty.
    zeroed_storage_cache: std::sync::Arc<
        [std::sync::OnceLock<
            Option<std::sync::Arc<terminal_semantics::ZeroedStructuralStorage>>,
        >],
    >,
}
