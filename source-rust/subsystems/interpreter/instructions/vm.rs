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
    /// Direct unit, scalar, or plain structural call to a machine taking
    /// only unrestricted borrowed structural parameters (or none) and dense
    /// scalar parameters.
    FastBorrowedCall {
        callee_idx: usize,
        scalar_args: Box<[usize]>,
        structural_args: Box<[FastStructuralArg]>,
        dst: FastCallDestination,
    },
    /// Direct construction of a plain scalar-only record with no structural
    /// fields, no consumed operands, and no claims.
    FastEstablishScalarRecord {
        place: PlaceId,
        structural_type: StructuralTypeId,
        is_affine: bool,
        fields: Box<[(StructuralFieldId, usize, ScalarType)]>,
    },
    /// Direct whole or single-field copy of a shared immutable byte-sequence
    /// or element-view descriptor.
    FastSharedDescriptorCopy {
        source: PlaceId,
        expected_source_type: StructuralTypeId,
        field: Option<terminal_psi::TerminalIdentityIndex>,
        result_place: PlaceId,
        result_type: StructuralTypeId,
        result_qualifications: Box<[semantic_vocabulary::StructuralDomainId]>,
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
        fields: Box<[StructuralFieldId]>,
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
        fields: Box<[StructuralFieldId]>,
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

#[derive(Debug)]
pub(crate) struct FastStructuralArg {
    pub(crate) place: PlaceId,
    pub(crate) expected_type: StructuralTypeId,
    pub(crate) required_qualifications: Box<[semantic_vocabulary::StructuralDomainId]>,
    pub(crate) kind: BorrowedParamKind,
}

#[derive(Debug)]
pub(crate) struct FastEdgeRebind {
    pub(crate) arg_place: PlaceId,
    pub(crate) param_place: PlaceId,
    pub(crate) expected_type: StructuralTypeId,
    pub(crate) required_qualifications: Box<[semantic_vocabulary::StructuralDomainId]>,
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
    Structural(Box<terminal_psi::StructuralOperationResult>),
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
    pub(crate) arg_slots: Box<[usize]>,
    pub(crate) param_slots: Box<[(usize, ScalarType)]>,
    /// True when writing `param_slots[i]` before reading a later `arg_slots[j]`
    /// (`j > i`) could clobber that source slot, requiring simultaneous staging.
    pub(crate) has_self_rebind: bool,
    /// Borrowed structural block parameters that rebind directly from a live
    /// borrowed structural place.
    pub(crate) rebind_places: Box<[FastEdgeRebind]>,
    /// Sorted structural places defined in `target_id` or in non-dominating
    /// blocks that must be retired if live when entering `target_id`.
    pub(crate) retire_places: Box<[PlaceId]>,
    /// True if any entry in `retire_places` is produced by `EstablishPrimitiveLocal`.
    pub(crate) retire_has_primitive_locals: bool,
    /// Trivial whole-place cleanup actions (`DiscardRoot` / `RetireHome`) to
    /// run before installing the successor's bindings.
    pub(crate) cleanup_actions: Box<[FastCleanupAction]>,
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
        cleanup_actions: Box<[FastCleanupAction]>,
    },
    FastReturnUnit {
        has_primitive_locals: bool,
        cleanup_actions: Box<[FastCleanupAction]>,
    },
    FastReturnStructural {
        source: PlaceId,
        expected_type: StructuralTypeId,
        expected_qualifications: Box<[semantic_vocabulary::StructuralDomainId]>,
        multiplicity: StructuralMultiplicity,
        has_primitive_locals: bool,
        cleanup_actions: Box<[FastCleanupAction]>,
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
    pub(crate) structural_params: Box<[(PlaceId, StructuralTypeId, BorrowedParamKind)]>, // Entry borrowed structural parameters for `FastBorrowedCall`.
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
    /// Lazily classified pure-scalar eligibility per machine (0=unclassified, 1=false, 2=true).
    pure_scalar_states: Box<[std::sync::atomic::AtomicU8]>,
    /// Lazily classified fast-structural call eligibility per machine (0=unclassified, 1=false, 2=true).
    borrowed_callable_states: Box<[std::sync::atomic::AtomicU8]>,
}

// Fast calls and edges copy plain record/sum descriptors and immutable
// shared byte-sequence or element-view descriptors (both borrowed and
// claim-free owned). Primitive borrows, scalar arrays, linear values,
// and mutable byte/view loans keep the full loan-binding path.
fn classify_fast_parameter(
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
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                Some(BorrowedParamKind::OwnedPlain { is_affine })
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

fn program_structural_type_is_claim_free(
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

fn can_fast_borrow_descriptor(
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
            .collect();
        let borrowed_callable_states = (0..machine_count)
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect();

        Self {
            machines,
            dense_machine_map,
            overflow_machine_map,
            pure_scalar_states,
            borrowed_callable_states,
        }
    }

    fn is_pure_scalar_callee(&self, program: &AdmittedTerminalProgram<'_>, idx: usize) -> bool {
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

    fn is_fast_structural_callee(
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
                    OperationKind::PrimitiveScalarRead { path, .. } if matches!(path.len(), 1 | 2)
                ) || matches!(&op.kind, OperationKind::EstablishRecord { .. })
                    || matches!(
                        &op.kind,
                        OperationKind::StructuralLeafCopy { path, .. } if path.len() <= 1
                    )
                    || matches!(
                        &op.kind,
                        OperationKind::StoreStructuralField { path, .. } if path.len() <= 1
                    )
            })
        });
        let package_sites = if needs_package_sites {
            program.package_sites().ok()
        } else {
            None
        };
        let lookup_machine = |id: MachineId| -> Option<usize> { self.machine_index(id) };

        let mut has_primitive_locals = false;
        let mut block_scalar_params: Vec<Box<[(usize, ScalarType)]>> =
            Vec::with_capacity(machine.blocks.len());
        let mut block_scalar_params_dense = Vec::with_capacity(machine.blocks.len());
        let mut block_op_places: Vec<Vec<PlaceId>> = Vec::with_capacity(machine.blocks.len());
        let mut block_has_primitive_local: Vec<bool> = Vec::with_capacity(machine.blocks.len());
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

        let block_retire_places: Vec<(Box<[PlaceId]>, bool)> = if structural_blocks.is_empty() {
            (0..machine.blocks.len())
                .map(|_| (Box::from([]), false))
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
                    (retire.into_boxed_slice(), retire_primitive_local)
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
                        self,
                        &lookup_machine,
                    )
                })
                .collect();

            let return_type_is_claim_free = match &machine.result {
                TerminalMachineResult::Structural(signature) => {
                    program_structural_type_is_claim_free(
                        program,
                        &types,
                        signature.structural_type,
                    )
                }
                TerminalMachineResult::Unit | TerminalMachineResult::Scalar(_) => false,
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
            .filter_map(|param| {
                Some((
                    param.place,
                    param.structural_type,
                    classify_fast_parameter(param, &types, program)?,
                ))
            })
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
    compiled_program: &CompiledProgram,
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
                operation,
                machine,
                module,
                types,
                *callee,
                arguments,
                structural_arguments,
                claim_transfers,
                crash_continuations,
                program,
                compiled_program,
                lookup_machine,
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
                operation,
                machine,
                module,
                types,
                *callee,
                &[],
                structural_arguments,
                claim_transfers,
                crash_continuations,
                program,
                compiled_program,
                lookup_machine,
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
                            fields: compiled_fields.into_boxed_slice(),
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
                            result_qualifications: result.qualifications.clone().into_boxed_slice(),
                            is_affine: result.multiplicity == StructuralMultiplicity::Affine,
                            kind,
                        };
                    }
                    if result.qualifications.is_empty()
                        && let Some(fields) =
                            plain_scalar_record_fields(types, result.structural_type)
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
                && let Some(fields) = plain_scalar_record_fields(types, expected_source_type)
            {
                let parent_field = match (path.as_slice(), field) {
                    ([], None) if expected_destination_type == expected_source_type => Some(None),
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
                let source_multiplicity = machine
                    .structural_parameter(value.place)
                    .map(|parameter| parameter.multiplicity)
                    .or_else(|| {
                        machine
                            .producing_operation(value.place)
                            .and_then(|(producer, _)| {
                                producer
                                    .result
                                    .structural()
                                    .map(|result| result.multiplicity)
                            })
                    });
                let dest_info = machine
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
                    });
                if let Some(parent_field) = parent_field
                    && let Some(source_mult) = source_multiplicity
                    && source_mult != StructuralMultiplicity::Linear
                    && let Some((destination_is_affine, _is_local)) = dest_info
                    && package_sites.is_some_and(|sites| {
                        sites.projected_field(machine.id, operation.id).is_none()
                    })
                {
                    return CompiledOp::FastStoreScalarRecord {
                        destination: *destination,
                        expected_destination_type,
                        parent_field,
                        source: value.place,
                        expected_source_type,
                        is_vacant: *disposition == terminal_psi::StructuralStoreDisposition::Vacant,
                        destination_is_affine,
                        source_is_affine: source_mult == StructuralMultiplicity::Affine,
                        fields,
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
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::MoveStructuralValue { .. }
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

#[allow(clippy::too_many_arguments)]
fn compile_fast_borrowed_call(
    operation: &Operation,
    machine: &terminal_psi::TerminalMachine,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    callee: MachineId,
    arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    claim_transfers: &[terminal_psi::ClaimTransfer],
    crash_continuations: &[terminal_psi::CrashRouteBucket],
    program: &AdmittedTerminalProgram<'_>,
    compiled_program: &CompiledProgram,
    lookup_machine: &impl Fn(MachineId) -> Option<usize>,
) -> Option<CompiledOp> {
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
            FastCallDestination::Structural(Box::new((**res).clone()))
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
            required_qualifications: param.qualifications.clone().into_boxed_slice(),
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
        scalar_args: scalar_args.into_boxed_slice(),
        structural_args: structural_args.into_boxed_slice(),
        dst,
    })
}

fn compile_fast_cleanup_actions(
    actions: &[terminal_psi::TerminalAffineCleanupAction],
) -> Option<Box<[FastCleanupAction]>> {
    if actions.is_empty() {
        return Some(Box::from([]));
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
    Some(compiled.into_boxed_slice())
}

fn record_field_structural_type(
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

fn record_field_identity_and_structural_type(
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

fn plain_scalar_record_fields(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    record_type: StructuralTypeId,
) -> Option<Box<[StructuralFieldId]>> {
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
    Some(result.into_boxed_slice())
}

fn structural_type_is_claim_free(
    claim_types: Option<&terminal_semantics::owned_structure::ClaimTypes<'_>>,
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
    program: &AdmittedTerminalProgram<'_>,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    block_scalar_params: &[Box<[(usize, ScalarType)]>],
    block_scalar_params_dense: &[bool],
    block_retire_places: &[(Box<[PlaceId]>, bool)],
) -> Option<FastEdge> {
    if !machine.block_entry_claims.is_empty() {
        return None;
    }
    let fast_cleanups = compile_fast_cleanup_actions(cleanup_actions)?;
    let target_block = find_block_idx(target)?;
    let (retire_places, retire_has_primitive_locals) = &block_retire_places[target_block];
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
            required_qualifications: param.qualifications.clone().into_boxed_slice(),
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
        retire_has_primitive_locals: *retire_has_primitive_locals,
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
    program: &AdmittedTerminalProgram<'_>,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    block_scalar_params: &[Box<[(usize, ScalarType)]>],
    block_scalar_params_dense: &[bool],
    block_retire_places: &[(Box<[PlaceId]>, bool)],
    has_primitive_locals: bool,
    return_type_is_claim_free: bool,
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
            if let Some(fast_cleanups) = compile_fast_cleanup_actions(cleanup_actions)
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
                && let Some(fast_cleanups) = compile_fast_cleanup_actions(cleanup_actions)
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
                && let Some(fast_cleanups) = compile_fast_cleanup_actions(cleanup_actions)
                && !fast_cleanups.iter().any(|action| match action {
                    FastCleanupAction::DiscardRoot(place)
                    | FastCleanupAction::RetireHome(place) => *place == *source,
                })
            {
                return CompiledTerminator::FastReturnStructural {
                    source: *source,
                    expected_type: signature.structural_type,
                    expected_qualifications: signature.qualifications.clone().into_boxed_slice(),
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

enum FastBorrowedValue {
    Plain(TerminalStructuralValue),
    SharedByteSequence(
        TerminalStructuralValue,
        crate::storage::byte_sequences::binding::ByteSequenceBinding,
    ),
    SharedElementView(
        TerminalStructuralValue,
        crate::storage::element_views::ElementView,
    ),
}

impl FastBorrowedValue {
    #[inline]
    fn cell_count(&self) -> usize {
        match self {
            Self::Plain(_) => 1,
            Self::SharedByteSequence(_, _) | Self::SharedElementView(_, _) => 2,
        }
    }
}

impl TerminalExecution<'_> {
    #[inline]
    pub(crate) fn reserve_cell_budget(
        &self,
        cells: usize,
    ) -> Result<Option<build_model::accounting::EvaluationStorageLease>, TerminalInterpretError>
    {
        if cells == 0 {
            return Ok(None);
        }
        let Some(account) = self.account.as_ref() else {
            return Ok(None);
        };
        let count = u64::try_from(cells).map_err(|_| malformed())?;
        account
            .reserve_storage(count, 0)
            .map(Some)
            .map_err(TerminalInterpretError::Storage)
    }

    #[inline]
    fn is_borrowed_entry_identity(&self, identity: u64) -> bool {
        self.borrowed_entry_storage
            .iter()
            .any(|(_, _, value)| value.opaque_identity == identity)
    }
    /// Fast calls and edges copy only a structural value. A fixed array may
    /// have packed backing or carry an element view from an earlier borrow.
    /// Let ordinary binding capture that storage and its loan coordinates.
    #[inline]
    fn fast_borrowed_binding(
        &self,
        place: PlaceId,
        expected_type: StructuralTypeId,
        required_qualifications: &[semantic_vocabulary::StructuralDomainId],
        kind: BorrowedParamKind,
    ) -> Option<FastBorrowedValue> {
        let value = self.structural_values.get(&place)?;
        if value.structural_type != expected_type
            || !value.projected_qualifications.is_empty()
            || self.aggregate_argument_backings.contains_key(&place)
            || self.scalar_array_values.backing(&place).is_some()
        {
            return None;
        }
        if kind == BorrowedParamKind::MutablePlain {
            if !value.qualifications.is_empty() {
                return None;
            }
        } else if value
            .qualifications
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
            || required_qualifications
                .iter()
                .any(|domain| !value.qualifications.contains(domain))
        {
            return None;
        }
        if kind.is_owned() {
            if !value.path.is_empty()
                || crate::engine::custody::place_is_claimed(&self.live_claims, place)
            {
                return None;
            }
            let range =
                crate::engine::custody::frontier_place_range(&self.live_affine_frontier, place);
            if kind.is_affine_owned() {
                if range.len() != 1 {
                    return None;
                }
                let entry = &self.live_affine_frontier.as_slice()[range.start];
                if !entry.path.is_empty() || entry.structural_type != expected_type {
                    return None;
                }
            } else if !range.is_empty() {
                return None;
            }
        }
        match kind {
            BorrowedParamKind::Plain
            | BorrowedParamKind::MutablePlain
            | BorrowedParamKind::OwnedPlain { .. } => {
                if self.element_view_values.contains_key(&place)
                    || self.byte_sequence_values.contains_key(&place)
                {
                    return None;
                }
                Some(FastBorrowedValue::Plain(value.clone()))
            }
            BorrowedParamKind::SharedByteSequence | BorrowedParamKind::OwnedByteSequence { .. } => {
                if self.element_view_values.contains_key(&place) {
                    return None;
                }
                let crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(bytes) =
                    self.byte_sequence_values.get(&place)?
                else {
                    return None;
                };
                if !bytes.matches_descriptor_home(value) {
                    return None;
                }
                Some(FastBorrowedValue::SharedByteSequence(
                    value.clone(),
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                        bytes.clone(),
                    ),
                ))
            }
            BorrowedParamKind::SharedElementView | BorrowedParamKind::OwnedElementView { .. } => {
                if self.byte_sequence_values.contains_key(&place) {
                    return None;
                }
                let view = self.element_view_values.get(&place)?;
                if view.access() != StructuralAccess::SharedBorrow
                    || !view.matches_descriptor_home(value)
                {
                    return None;
                }
                if let BorrowedParamKind::OwnedElementView { is_affine } = kind {
                    let expected_mult = if is_affine {
                        StructuralMultiplicity::Affine
                    } else {
                        StructuralMultiplicity::Unrestricted
                    };
                    let decl = self.structural_types().get(&expected_type)?;
                    if view.owned_multiplicity(decl) != Some(expected_mult) {
                        return None;
                    }
                }
                Some(FastBorrowedValue::SharedElementView(
                    value.clone(),
                    view.clone(),
                ))
            }
        }
    }

    #[inline]
    fn install_fast_borrowed_funded(
        &mut self,
        param_place: PlaceId,
        binding: FastBorrowedValue,
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
    ) -> Result<(), TerminalInterpretError> {
        match binding {
            FastBorrowedValue::Plain(value) => {
                self.structural_values
                    .insert_funded(param_place, value, budget)?;
            }
            FastBorrowedValue::SharedByteSequence(value, bytes) => {
                self.structural_values
                    .insert_funded(param_place, value, budget)?;
                self.byte_sequence_values
                    .insert_funded(param_place, bytes, budget)?;
            }
            FastBorrowedValue::SharedElementView(value, view) => {
                self.structural_values
                    .insert_funded(param_place, value, budget)?;
                self.element_view_values
                    .insert_funded(param_place, view, budget)?;
            }
        }
        Ok(())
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
                if self.call_observations.is_some()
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
                if self.next_operation.checked_add(1).is_none() {
                    return Err(malformed());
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
                    let mut budget = self.reserve_cell_budget(1 + args.len())?;
                    self.suspend_with_funded(result, Vec::new(), &mut budget)?;
                    for ((param_slot, _), slot_in) in callee
                        .scalar_params
                        .iter()
                        .zip(inline[..args.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.values
                                .set_dense_funded(*param_slot, val, &mut budget)?;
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
                    let mut budget = self.reserve_cell_budget(1 + args.len())?;
                    self.suspend_with_funded(result, Vec::new(), &mut budget)?;
                    for ((param_slot, _), val) in callee.scalar_params.iter().zip(arg_vals) {
                        self.values
                            .set_dense_funded(*param_slot, val, &mut budget)?;
                    }
                }
                self.current_machine = callee.id;
                self.current = callee.entry_block_id;
                self.next_operation = 0;
                Ok(Some(OperationFlow::Redispatch))
            }
            CompiledOp::FastBorrowedCall {
                callee_idx,
                scalar_args,
                structural_args,
                dst,
            } => {
                if self.call_observations.is_some()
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
                if self.next_operation.checked_add(1).is_none() {
                    return Err(malformed());
                }
                let mut inline_structural: [Option<FastBorrowedValue>; 4] = [const { None }; 4];
                let mut overflow_structural = Vec::new();
                let mut structural_cells = 0usize;
                if structural_args.len() <= 4 {
                    for (slot_out, arg) in inline_structural[..structural_args.len()]
                        .iter_mut()
                        .zip(structural_args.iter())
                    {
                        let Some(binding) = self.fast_borrowed_binding(
                            arg.place,
                            arg.expected_type,
                            &arg.required_qualifications,
                            arg.kind,
                        ) else {
                            return Ok(None);
                        };
                        structural_cells += binding.cell_count();
                        *slot_out = Some(binding);
                    }
                } else {
                    overflow_structural.reserve(structural_args.len());
                    for arg in structural_args.iter() {
                        let Some(binding) = self.fast_borrowed_binding(
                            arg.place,
                            arg.expected_type,
                            &arg.required_qualifications,
                            arg.kind,
                        ) else {
                            return Ok(None);
                        };
                        structural_cells += binding.cell_count();
                        overflow_structural.push(binding);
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
                        };
                        overflow_scalars.push(val.clone());
                    }
                }
                let call_result = match dst {
                    FastCallDestination::Unit => SuspendedCallResult::Unit,
                    FastCallDestination::Scalar { id, .. } => SuspendedCallResult::Scalar(*id),
                    FastCallDestination::Structural(result) => {
                        if self.structural_values.contains_key(&result.place)
                            || self.scalar_array_values.contains_key(&result.place)
                            || self.byte_sequence_values.contains_key(&result.place)
                            || self.element_view_values.contains_key(&result.place)
                            || !crate::engine::custody::frontier_place_range(
                                &self.live_affine_frontier,
                                result.place,
                            )
                            .is_empty()
                        {
                            return Ok(None);
                        }
                        SuspendedCallResult::Structural {
                            result: (**result).clone(),
                            opened_owner: None,
                            claim_origin: crate::engine::execution::ResultClaimOrigin::CalleeReturn,
                            expected_reference_backings: Default::default(),
                            preserved_projected_qualifications: Vec::new(),
                            profile_completion: None,
                        }
                    }
                };
                if self.may_have_descriptor_cells()
                    && structural_args.iter().any(|arg| {
                        arg.kind.is_affine_owned()
                            && self
                                .structural_values
                                .get(&arg.place)
                                .is_some_and(|val| self.needs_descriptor_retirement(val))
                    })
                {
                    return Ok(None);
                }
                // Reserve every callee frame, scalar, and structural cell upfront so
                // budget exhaustion fails before retiring caller affine sources.
                let mut budget =
                    self.reserve_cell_budget(1 + scalar_args.len() + structural_cells)?;
                // Retire affine owned sources from the caller before suspending.
                for arg in structural_args.iter() {
                    if arg.kind.is_affine_owned() {
                        self.structural_values.remove(&arg.place);
                        let range = crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            arg.place,
                        );
                        if range.len() == 1 {
                            self.live_affine_frontier.remove_range(range);
                        }
                        match arg.kind {
                            BorrowedParamKind::OwnedByteSequence { .. } => {
                                self.byte_sequence_values.remove(&arg.place);
                            }
                            BorrowedParamKind::OwnedElementView { .. } => {
                                self.element_view_values.remove(&arg.place);
                            }
                            BorrowedParamKind::Plain
                            | BorrowedParamKind::MutablePlain
                            | BorrowedParamKind::SharedByteSequence
                            | BorrowedParamKind::SharedElementView
                            | BorrowedParamKind::OwnedPlain { .. } => {}
                        }
                    }
                }
                self.suspend_with_funded(call_result, Vec::new(), &mut budget)?;
                if structural_args.len() <= 4 {
                    for (&(param_place, param_ty, kind), slot_in) in callee
                        .structural_params
                        .iter()
                        .zip(inline_structural[..structural_args.len()].iter_mut())
                    {
                        if let Some(binding) = slot_in.take() {
                            self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
                            if kind.is_affine_owned() {
                                self.live_affine_frontier.insert(
                                    terminal_psi::StructuralAffineDiscard {
                                        place: param_place,
                                        path: Vec::new(),
                                        structural_type: param_ty,
                                    },
                                );
                            }
                        }
                    }
                } else {
                    for (&(param_place, param_ty, kind), binding) in
                        callee.structural_params.iter().zip(overflow_structural)
                    {
                        self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
                        if kind.is_affine_owned() {
                            self.live_affine_frontier.insert(
                                terminal_psi::StructuralAffineDiscard {
                                    place: param_place,
                                    path: Vec::new(),
                                    structural_type: param_ty,
                                },
                            );
                        }
                    }
                }
                if scalar_args.len() <= 8 {
                    for ((param_slot, _), slot_in) in callee
                        .scalar_params
                        .iter()
                        .zip(staged_scalars[..scalar_args.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.values
                                .set_dense_funded(*param_slot, val, &mut budget)?;
                        }
                    }
                } else {
                    for ((param_slot, _), val) in callee.scalar_params.iter().zip(overflow_scalars)
                    {
                        self.values
                            .set_dense_funded(*param_slot, val, &mut budget)?;
                    }
                }
                self.current_machine = callee.id;
                self.current = callee.entry_block_id;
                self.next_operation = 0;
                Ok(Some(OperationFlow::Redispatch))
            }
            CompiledOp::FastEstablishScalarRecord {
                place,
                structural_type,
                is_affine,
                fields,
            } => {
                if self.structural_values.contains_key(place)
                    || self.scalar_array_values.contains_key(place)
                    || (*is_affine
                        && !crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            *place,
                        )
                        .is_empty())
                {
                    return Ok(None);
                }
                let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                let mut overflow_vals = Vec::new();
                if fields.len() <= 8 {
                    for (slot_out, &(_, value_slot, expected_ty)) in
                        inline_vals[..fields.len()].iter_mut().zip(fields.iter())
                    {
                        let Some(val) = self.values.get_dense(value_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty || !terminal_scalar_belongs_to_type(val)
                        {
                            return Ok(None);
                        }
                        *slot_out = Some(val.clone());
                    }
                } else {
                    overflow_vals.reserve(fields.len());
                    for &(_, value_slot, expected_ty) in fields.iter() {
                        let Some(val) = self.values.get_dense(value_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty || !terminal_scalar_belongs_to_type(val)
                        {
                            return Ok(None);
                        };
                        overflow_vals.push(val.clone());
                    }
                }
                let mut budget = self.reserve_cell_budget(1 + fields.len())?;
                let identity = self.local_structural_identities.allocate()?;
                let value = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
                let root = StructuralRuntimePlace::from(&value);
                if fields.len() <= 8 {
                    for (&(field_id, _, _), slot_in) in
                        fields.iter().zip(inline_vals[..fields.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.structural_scalar_fields.insert_funded(
                                StructuralScalarRuntimeField::member(root.clone(), field_id),
                                val,
                                &mut budget,
                            )?;
                        }
                    }
                } else {
                    for (&(field_id, _, _), val) in fields.iter().zip(overflow_vals) {
                        self.structural_scalar_fields.insert_funded(
                            StructuralScalarRuntimeField::member(root.clone(), field_id),
                            val,
                            &mut budget,
                        )?;
                    }
                }
                self.structural_values
                    .insert_funded(*place, value, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *place,
                            path: Vec::new(),
                            structural_type: *structural_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastSharedDescriptorCopy {
                source,
                expected_source_type,
                field,
                result_place,
                result_type,
                result_qualifications,
                is_affine,
                kind,
            } => {
                if self.structural_values.contains_key(result_place)
                    || !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *result_place,
                    )
                    .is_empty()
                {
                    return Ok(None);
                }
                let Some(source_val) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                let qualifications_match = if field.is_none() {
                    source_val.qualifications.as_slice() == result_qualifications.as_ref()
                } else {
                    source_val.qualifications.is_empty() && result_qualifications.is_empty()
                };
                if source_val.structural_type != *expected_source_type
                    || !qualifications_match
                    || !source_val.projected_qualifications.is_empty()
                    || !source_val.path.is_empty()
                {
                    return Ok(None);
                }
                match kind {
                    FastDescriptorKind::ByteSequence => {
                        if self.byte_sequence_values.contains_key(result_place) {
                            return Ok(None);
                        }
                        let copied_bytes = if let Some(field_id) = field {
                            let field_segment = [StructuralPathSegment::Field(*field_id)];
                            let Some(
                                crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                    bytes,
                                ),
                            ) = self.structural_byte_descriptors.get_by(|existing| {
                                crate::storage::flat_ordered_map::cmp_runtime_place(
                                    existing,
                                    source_val.opaque_identity,
                                    &field_segment,
                                )
                            })
                            else {
                                return Ok(None);
                            };
                            bytes.clone()
                        } else {
                            let Some(
                                crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                    bytes,
                                ),
                            ) = self.byte_sequence_values.get(source)
                            else {
                                return Ok(None);
                            };
                            if !bytes.matches_descriptor_home(source_val) {
                                return Ok(None);
                            }
                            bytes.clone()
                        };
                        let mut budget = self.reserve_cell_budget(2)?;
                        let identity = self.local_structural_identities.allocate()?;
                        let copied = TerminalStructuralValue::minted(
                            identity,
                            *result_type,
                            result_qualifications.to_vec(),
                        );
                        self.byte_sequence_values.insert_funded(
                            *result_place,
                            crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                copied_bytes.with_descriptor_home(copied.clone()),
                            ),
                            &mut budget,
                        )?;
                        self.structural_values
                            .insert_funded(*result_place, copied, &mut budget)?;
                    }
                    FastDescriptorKind::ElementView => {
                        if self.element_view_values.contains_key(result_place) {
                            return Ok(None);
                        }
                        let copied_view = if let Some(field_id) = field {
                            let field_segment = [StructuralPathSegment::Field(*field_id)];
                            let Some(view) =
                                self.structural_element_view_fields.get_by(|existing| {
                                    crate::storage::flat_ordered_map::cmp_runtime_place(
                                        existing,
                                        source_val.opaque_identity,
                                        &field_segment,
                                    )
                                })
                            else {
                                return Ok(None);
                            };
                            if view.access() != StructuralAccess::SharedBorrow {
                                return Ok(None);
                            }
                            view.clone()
                        } else {
                            let Some(view) = self.element_view_values.get(source) else {
                                return Ok(None);
                            };
                            if view.access() != StructuralAccess::SharedBorrow
                                || !view.matches_descriptor_home(source_val)
                            {
                                return Ok(None);
                            }
                            view.clone()
                        };
                        let mut budget = self.reserve_cell_budget(2)?;
                        let identity = self.local_structural_identities.allocate()?;
                        let copied = TerminalStructuralValue::minted(
                            identity,
                            *result_type,
                            result_qualifications.to_vec(),
                        );
                        self.element_view_values.insert_funded(
                            *result_place,
                            copied_view.with_descriptor_home(copied.clone()),
                            &mut budget,
                        )?;
                        self.structural_values
                            .insert_funded(*result_place, copied, &mut budget)?;
                    }
                }
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *result_place,
                            path: Vec::new(),
                            structural_type: *result_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastCopyScalarRecord {
                source,
                expected_source_type,
                parent_field,
                result_place,
                result_type,
                is_affine,
                fields,
            } => {
                if self.may_have_descriptor_cells()
                    || !self.original_storage_roots.is_empty()
                    || !self.structural_primitive_entry_places.is_empty()
                    || !self.provider_storage.descriptors.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.component_byte_arrays.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.access_view_occurrences.is_empty()
                    || !self.aggregate_argument_backings.is_empty()
                    || !self.structural_byte_descriptors.is_empty()
                    || self.structural_values.contains_key(result_place)
                    || self.scalar_array_values.contains_key(result_place)
                    || !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *result_place,
                    )
                    .is_empty()
                {
                    return Ok(None);
                }
                let Some(source_val) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if source_val.structural_type != *expected_source_type
                    || !source_val.qualifications.is_empty()
                    || !source_val.projected_qualifications.is_empty()
                    || !source_val.path.is_empty()
                    || self.is_borrowed_entry_identity(source_val.opaque_identity)
                {
                    return Ok(None);
                }
                let parent_segment;
                let source_path: &[StructuralPathSegment] = match parent_field {
                    None => source_val.path.as_slice(),
                    Some(field_id) => {
                        parent_segment = [StructuralPathSegment::Field(*field_id)];
                        &parent_segment
                    }
                };
                let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                let mut overflow_vals = Vec::new();
                if fields.len() <= 8 {
                    for (slot_out, &field_id) in
                        inline_vals[..fields.len()].iter_mut().zip(fields.iter())
                    {
                        let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) =
                            self.structural_scalar_fields.get_by_scalar_field(
                                source_val.opaque_identity,
                                source_path,
                                crate::boundary::values::StructuralFieldNamespace::Member,
                                field_id,
                            )
                        else {
                            return Ok(None);
                        };
                        *slot_out = Some(val.clone());
                    }
                } else {
                    overflow_vals.reserve(fields.len());
                    for &field_id in fields.iter() {
                        let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) =
                            self.structural_scalar_fields.get_by_scalar_field(
                                source_val.opaque_identity,
                                source_path,
                                crate::boundary::values::StructuralFieldNamespace::Member,
                                field_id,
                            )
                        else {
                            return Ok(None);
                        };
                        overflow_vals.push(val.clone());
                    }
                }
                let mut budget = self.reserve_cell_budget(1 + fields.len())?;
                let identity = self.local_structural_identities.allocate()?;
                let copied = TerminalStructuralValue::minted(identity, *result_type, Vec::new());
                let dest_root = StructuralRuntimePlace::from(&copied);
                if fields.len() <= 8 {
                    for (&field_id, slot_in) in
                        fields.iter().zip(inline_vals[..fields.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.structural_scalar_fields.insert_funded(
                                StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                                val,
                                &mut budget,
                            )?;
                        }
                    }
                } else {
                    for (&field_id, val) in fields.iter().zip(overflow_vals) {
                        self.structural_scalar_fields.insert_funded(
                            StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                            val,
                            &mut budget,
                        )?;
                    }
                }
                self.structural_values
                    .insert_funded(*result_place, copied, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *result_place,
                            path: Vec::new(),
                            structural_type: *result_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastStoreScalarRecord {
                destination,
                expected_destination_type,
                parent_field,
                source,
                expected_source_type,
                is_vacant,
                destination_is_affine,
                source_is_affine,
                fields,
            } => {
                if !self.live_claims.is_empty()
                    || !self.linear_homes.is_empty()
                    || self.may_have_descriptor_cells()
                    || !self.original_storage_roots.is_empty()
                    || !self.structural_primitive_entry_places.is_empty()
                    || !self.provider_storage.descriptors.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.component_byte_arrays.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.access_view_occurrences.is_empty()
                    || !self.aggregate_argument_backings.is_empty()
                    || !self.structural_byte_descriptors.is_empty()
                    || self.scalar_array_values.contains_key(destination)
                    || self.scalar_array_values.contains_key(source)
                    || self.byte_sequence_values.contains_key(destination)
                    || self.byte_sequence_values.contains_key(source)
                    || self.element_view_values.contains_key(destination)
                    || self.element_view_values.contains_key(source)
                {
                    return Ok(None);
                }
                let Some(source_val) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if source_val.structural_type != *expected_source_type
                    || !source_val.qualifications.is_empty()
                    || !source_val.projected_qualifications.is_empty()
                    || !source_val.path.is_empty()
                    || self.is_borrowed_entry_identity(source_val.opaque_identity)
                {
                    return Ok(None);
                }
                let source_frontier_idx = if *source_is_affine {
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *source,
                    );
                    if range.len() != 1 {
                        return Ok(None);
                    }
                    let entry = &self.live_affine_frontier.as_slice()[range.start];
                    if !entry.path.is_empty() || entry.structural_type != *expected_source_type {
                        return Ok(None);
                    }
                    Some(range.start)
                } else {
                    None
                };
                let existing_dest = self.structural_values.get(destination);
                let existing_dest_identity = match (existing_dest, *is_vacant, parent_field) {
                    (Some(dest_val), _, _) => {
                        if dest_val.structural_type != *expected_destination_type
                            || !dest_val.qualifications.is_empty()
                            || !dest_val.projected_qualifications.is_empty()
                            || !dest_val.path.is_empty()
                            || self.is_borrowed_entry_identity(dest_val.opaque_identity)
                        {
                            return Ok(None);
                        }
                        if *is_vacant {
                            // Vacant store into a live home must not already have a live
                            // frontier entry for the destination's target path.
                            let range = crate::engine::custody::frontier_place_range(
                                &self.live_affine_frontier,
                                *destination,
                            );
                            if !range.is_empty() {
                                return Ok(None);
                            }
                        }
                        Some(dest_val.opaque_identity)
                    }
                    (None, true, None) => {
                        if !crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            *destination,
                        )
                        .is_empty()
                        {
                            return Ok(None);
                        }
                        None
                    }
                    (None, false, _) | (None, true, Some(_)) => return Ok(None),
                };
                let source_root = StructuralRuntimePlace::from(source_val);
                let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                let mut overflow_vals = Vec::new();
                if fields.len() <= 8 {
                    for (slot_out, &field_id) in
                        inline_vals[..fields.len()].iter_mut().zip(fields.iter())
                    {
                        let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) = self
                            .structural_scalar_fields
                            .get(&StructuralScalarRuntimeField::member(
                                source_root.clone(),
                                field_id,
                            ))
                        else {
                            return Ok(None);
                        };
                        *slot_out = Some(val.clone());
                    }
                } else {
                    overflow_vals.reserve(fields.len());
                    for &field_id in fields.iter() {
                        let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) = self
                            .structural_scalar_fields
                            .get(&StructuralScalarRuntimeField::member(
                                source_root.clone(),
                                field_id,
                            ))
                        else {
                            return Ok(None);
                        };
                        overflow_vals.push(val.clone());
                    }
                }
                let needed_cells = if self.account.is_some() {
                    match existing_dest_identity {
                        None => 1 + fields.len(),
                        Some(dest_identity) => {
                            let probe_segment;
                            let probe_path: &[StructuralPathSegment] = match parent_field {
                                None => &[],
                                Some(field_id) => {
                                    probe_segment = [StructuralPathSegment::Field(*field_id)];
                                    &probe_segment
                                }
                            };
                            fields
                                .iter()
                                .filter(|&&field_id| {
                                    !self.structural_scalar_fields.contains_key_by_scalar_field(
                                        dest_identity,
                                        probe_path,
                                        crate::boundary::values::StructuralFieldNamespace::Member,
                                        field_id,
                                    )
                                })
                                .count()
                        }
                    }
                } else {
                    0
                };
                let mut budget = self.reserve_cell_budget(needed_cells)?;
                let dest_identity = match existing_dest_identity {
                    None => {
                        let id = self.local_structural_identities.allocate()?;
                        let minted = TerminalStructuralValue::minted(
                            id,
                            *expected_destination_type,
                            Vec::new(),
                        );
                        self.structural_values
                            .insert_funded(*destination, minted, &mut budget)?;
                        if *destination_is_affine {
                            self.live_affine_frontier.insert(
                                terminal_psi::StructuralAffineDiscard {
                                    place: *destination,
                                    path: Vec::new(),
                                    structural_type: *expected_destination_type,
                                },
                            );
                        }
                        id
                    }
                    Some(id) => id,
                };
                let dest_root = match parent_field {
                    None => StructuralRuntimePlace {
                        opaque_identity: dest_identity,
                        path: Vec::new(),
                    },
                    Some(field_id) => StructuralRuntimePlace {
                        opaque_identity: dest_identity,
                        path: vec![StructuralPathSegment::Field(*field_id)],
                    },
                };
                if fields.len() <= 8 {
                    for (&field_id, slot_in) in
                        fields.iter().zip(inline_vals[..fields.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.structural_scalar_fields.insert_funded(
                                StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                                val,
                                &mut budget,
                            )?;
                        }
                    }
                } else {
                    for (&field_id, val) in fields.iter().zip(overflow_vals) {
                        self.structural_scalar_fields.insert_funded(
                            StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                            val,
                            &mut budget,
                        )?;
                    }
                }
                if let Some(index) = source_frontier_idx {
                    self.live_affine_frontier.remove_range(index..index + 1);
                    self.structural_values.remove(source);
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastByteSequenceSubslice {
                source,
                expected_source_type,
                start_slot,
                end_slot,
                length_slot,
                result_place,
                result_type,
                is_affine,
            } => {
                if crate::engine::custody::place_is_claimed(&self.live_claims, *source)
                    || crate::engine::custody::place_is_claimed(&self.live_claims, *result_place)
                    || !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *result_place,
                    )
                    .is_empty()
                    || self.structural_values.contains_key(result_place)
                    || self.byte_sequence_values.contains_key(result_place)
                {
                    return Ok(None);
                }
                let Some(TerminalScalarValue::Integer {
                    scalar_type: start_ty,
                    value: IntegerValue::Unsigned(start_u128),
                }) = self.values.get_dense(*start_slot)
                else {
                    return Ok(None);
                };
                let Some(TerminalScalarValue::Integer {
                    scalar_type: end_ty,
                    value: IntegerValue::Unsigned(end_u128),
                }) = self.values.get_dense(*end_slot)
                else {
                    return Ok(None);
                };
                let Some(TerminalScalarValue::Integer {
                    scalar_type: len_ty,
                    value: IntegerValue::Unsigned(len_u128),
                }) = self.values.get_dense(*length_slot)
                else {
                    return Ok(None);
                };
                if start_ty.bits() != Some(64)
                    || end_ty.bits() != Some(64)
                    || len_ty.bits() != Some(64)
                    || start_ty.sign() != IntegerSign::Unsigned
                    || end_ty.sign() != IntegerSign::Unsigned
                    || len_ty.sign() != IntegerSign::Unsigned
                {
                    return Ok(None);
                }
                let (Ok(start), Ok(end), Ok(length)) = (
                    usize::try_from(*start_u128),
                    usize::try_from(*end_u128),
                    usize::try_from(*len_u128),
                ) else {
                    return Ok(None);
                };
                let Some(source_val) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if source_val.structural_type != *expected_source_type
                    || !source_val.path.is_empty()
                {
                    return Ok(None);
                }
                let Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                    bytes,
                )) = self.byte_sequence_values.get(source)
                else {
                    return Ok(None);
                };
                if !bytes.matches_descriptor_home(source_val)
                    || bytes.len() != length
                    || start > end
                    || end > length
                {
                    return Ok(None);
                }
                let Some(narrowed) = bytes.subslice(start, end) else {
                    return Ok(None);
                };
                let mut budget = self.reserve_cell_budget(2)?;
                let identity = self.local_structural_identities.allocate()?;
                let destination =
                    TerminalStructuralValue::minted(identity, *result_type, Vec::new());
                self.byte_sequence_values.insert_funded(
                    *result_place,
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                        narrowed.with_descriptor_home(destination.clone()),
                    ),
                    &mut budget,
                )?;
                self.structural_values
                    .insert_funded(*result_place, destination, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *result_place,
                            path: Vec::new(),
                            structural_type: *result_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastEstablishStructuralLocal {
                place,
                structural_type,
                is_affine,
            } => {
                if self.result_place_in_use(*place) {
                    return Ok(None);
                }
                let mut budget = self.reserve_cell_budget(1)?;
                let identity = self.local_structural_identities.allocate()?;
                let home = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
                self.structural_values
                    .insert_funded(*place, home, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *place,
                            path: Vec::new(),
                            structural_type: *structural_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastReleaseDescriptor {
                source,
                expected_type,
                kind,
                owns_unrestricted,
                records_retired_home,
            } => {
                if *records_retired_home {
                    return Ok(None);
                }
                let Some(owner) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if owner.structural_type != *expected_type
                    || !owner.path.is_empty()
                    || self.needs_descriptor_retirement(owner)
                {
                    return Ok(None);
                }
                match kind {
                    FastDescriptorKind::ByteSequence => {
                        let Some(
                            crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                bytes,
                            ),
                        ) = self.byte_sequence_values.get(source)
                        else {
                            return Ok(None);
                        };
                        if !bytes.matches_descriptor_home(owner) {
                            return Ok(None);
                        }
                    }
                    FastDescriptorKind::ElementView => {
                        let Some(view) = self.element_view_values.get(source) else {
                            return Ok(None);
                        };
                        if !view.matches_descriptor_home(owner) {
                            return Ok(None);
                        }
                    }
                }
                let range = crate::engine::custody::frontier_place_range(
                    &self.live_affine_frontier,
                    *source,
                );
                let remove_frontier_index = match range.len() {
                    0 => {
                        if !*owns_unrestricted {
                            return Ok(None);
                        }
                        None
                    }
                    1 => {
                        let entry = &self.live_affine_frontier.as_slice()[range.start];
                        if !entry.path.is_empty() || entry.structural_type != *expected_type {
                            return Ok(None);
                        }
                        Some(range.start)
                    }
                    2.. => return Ok(None),
                };
                if let Some(index) = remove_frontier_index {
                    self.live_affine_frontier.remove_range(index..index + 1);
                }
                let mut removed = self.structural_values.remove(source).is_some();
                match kind {
                    FastDescriptorKind::ByteSequence => {
                        removed |= self.byte_sequence_values.remove(source).is_some();
                    }
                    FastDescriptorKind::ElementView => {
                        removed |= self.element_view_values.remove(source).is_some();
                    }
                }
                removed |= self.aggregate_argument_backings.remove(source).is_some();
                removed |= self.primitive_loan_values.remove(source).is_some();
                if removed {
                    self.mark_retired_storage_dirty_if_needed();
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastByteSequenceLength {
                dst,
                source,
                expected_type,
            } => {
                let Some(selected) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if selected.structural_type != *expected_type {
                    return Ok(None);
                }
                let length = match self.byte_sequence_values.get(source) {
                    Some(
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            bytes,
                        ),
                    ) if bytes.matches_descriptor_home(selected) => bytes.len(),
                    Some(
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(
                            view,
                        ),
                    ) if view.matches_descriptor_home(selected) => view.len(),
                    None
                    | Some(
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(_)
                        | crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(_)
                        | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableArray { .. }
                        | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableField { .. }
                        | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableOwner { .. },
                    ) => return Ok(None),
                };
                let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: u64_type,
                        value: IntegerValue::Unsigned(length as u128),
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastByteSequenceRead {
                dst,
                source,
                expected_type,
                index_slot,
                length_slot,
                result_int_type,
                width,
            } => {
                let Some(selected) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if selected.structural_type != *expected_type {
                    return Ok(None);
                }
                let Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                    bytes,
                )) = self.byte_sequence_values.get(source)
                else {
                    return Ok(None);
                };
                if !bytes.matches_descriptor_home(selected) {
                    return Ok(None);
                }
                let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
                let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: index_ty,
                        value: IntegerValue::Unsigned(raw_index),
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: length_ty,
                        value: IntegerValue::Unsigned(raw_length),
                    }),
                ) = (
                    self.values.get_dense(*index_slot),
                    self.values.get_dense(*length_slot),
                )
                else {
                    return Ok(None);
                };
                if *index_ty != u64_type || *length_ty != u64_type {
                    return Ok(None);
                }
                let slice = bytes.bytes();
                let Ok(start) = usize::try_from(*raw_index) else {
                    return Ok(None);
                };
                let width_usize = usize::from(*width);
                if *raw_length != slice.len() as u128
                    || start > slice.len()
                    || width_usize > slice.len() - start
                {
                    return Ok(None);
                }
                let assembled: u64 = match *width {
                    1 => u64::from(slice[start]),
                    4 => u64::from(u32::from_le_bytes(
                        slice[start..start + 4]
                            .try_into()
                            .expect("checked 4-byte window"),
                    )),
                    8 => u64::from_le_bytes(
                        slice[start..start + 8]
                            .try_into()
                            .expect("checked 8-byte window"),
                    ),
                    _ => return Ok(None),
                };
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *result_int_type,
                        value: IntegerValue::Unsigned(u128::from(assembled)),
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastElementViewLength {
                dst,
                source,
                expected_type,
            } => {
                let Some(selected) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if selected.structural_type != *expected_type {
                    return Ok(None);
                }
                let Some(view) = self.element_view_values.get(source) else {
                    return Ok(None);
                };
                if !view.matches_descriptor_home(selected) {
                    return Ok(None);
                }
                let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: u64_type,
                        value: IntegerValue::Unsigned(view.len() as u128),
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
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
                    let Some(cell) = self.structural_scalar_fields.get_by_scalar_field(
                        identity,
                        &[],
                        crate::boundary::values::StructuralFieldNamespace::Member,
                        *field,
                    ) else {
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
                let Some(cell) = self.structural_scalar_fields.get_by_scalar_field(
                    sv.opaque_identity,
                    &sv.path,
                    crate::boundary::values::StructuralFieldNamespace::Member,
                    *field,
                ) else {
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
                let should_update_fast_field = empty_path
                    && usize::try_from(field.get())
                        .is_ok_and(|field_index| field_index < FastFieldTable::MAX_FIELD_INDEX);
                let val = val.clone();
                if self
                    .structural_scalar_fields
                    .write_local_in_place_by_scalar_field(
                        identity,
                        &parent.path,
                        crate::boundary::values::StructuralFieldNamespace::Member,
                        *field,
                        val.clone(),
                    )
                {
                    if should_update_fast_field {
                        let version = self.structural_scalar_fields.version();
                        self.fast_field_table.set(version, identity, *field, val);
                    }
                } else {
                    let parent_path = parent.path.clone();
                    let key = StructuralScalarRuntimeField::member(
                        StructuralRuntimePlace {
                            opaque_identity: identity,
                            path: parent_path,
                        },
                        *field,
                    );
                    if let Some(cell) = self.structural_scalar_fields.get_mut(&key) {
                        cell.write(val)?;
                    } else if self.array_initialization.rows.is_empty() {
                        self.structural_scalar_fields.insert(key, val)?;
                    } else {
                        return Ok(None);
                    }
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
                let is_u8 = scalar_type.as_integer().is_some_and(|int_ty| {
                    int_ty.sign() == IntegerSign::Unsigned && int_ty.bits() == Some(8)
                });
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || (is_u8 && !self.structural_byte_storage.is_empty())
                    || self.element_view_values.contains_key(source)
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
                let is_u8 = scalar_type.as_integer().is_some_and(|int_ty| {
                    int_ty.sign() == IntegerSign::Unsigned && int_ty.bits() == Some(8)
                });
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || (is_u8 && !self.structural_byte_storage.is_empty())
                    || self.element_view_values.contains_key(destination)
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
    fn has_live_retire_place(&self, retire_places: &[PlaceId]) -> bool {
        if retire_places.is_empty() {
            return false;
        }
        if !self.scalar_array_values.is_empty() {
            return true;
        }
        if self.structural_values.is_empty() {
            return false;
        }
        let first_retire = retire_places[0];
        let last_index = retire_places.len() - 1;
        let last_retire = retire_places[last_index];
        if self.structural_values.len() < retire_places.len() {
            let first_raw = first_retire.get();
            let is_contiguous = last_retire.get() - first_raw == last_index as u64;
            if is_contiguous {
                return self
                    .structural_values
                    .range_has_any(first_retire, last_retire);
            }
            retire_places
                .iter()
                .any(|place| self.structural_values.contains_key(place))
        } else {
            retire_places
                .iter()
                .any(|place| self.structural_values.contains_key(place))
        }
    }

    #[inline]
    fn sorted_places_contains(sorted_places: &[PlaceId], target: PlaceId) -> bool {
        let Some(&first) = sorted_places.first() else {
            return false;
        };
        if target < first {
            return false;
        }
        if target == first {
            return true;
        }
        let last_index = sorted_places.len() - 1;
        if last_index == 0 {
            return false;
        }
        let last = sorted_places[last_index];
        if target > last {
            return false;
        }
        if target == last {
            return true;
        }
        if last_index <= 1 {
            return false;
        }
        let first_raw = first.get();
        if last.get() - first_raw == last_index as u64 {
            return true;
        }
        let offset = (target.get() - first_raw) as usize;
        (offset < last_index && sorted_places[offset] == target)
            || sorted_places[1..last_index].binary_search(&target).is_ok()
    }

    #[inline]
    fn preflight_fast_cleanups(
        &self,
        actions: &[FastCleanupAction],
        records_retired_homes: bool,
    ) -> bool {
        if actions.is_empty() {
            return true;
        }
        if records_retired_homes
            || !self.linear_homes.is_empty()
            || !self.scalar_array_values.is_empty()
        {
            return false;
        }
        // Reject duplicate targets in one fast cleanup batch so each action
        // validates independently without mutating live tables before charging.
        if actions.len() > 1 {
            for (index, left) in actions.iter().enumerate() {
                let left_place = match left {
                    FastCleanupAction::DiscardRoot(p) | FastCleanupAction::RetireHome(p) => *p,
                };
                for right in &actions[index + 1..] {
                    let right_place = match right {
                        FastCleanupAction::DiscardRoot(p) | FastCleanupAction::RetireHome(p) => *p,
                    };
                    if left_place == right_place {
                        return false;
                    }
                }
            }
        }
        for action in actions {
            match action {
                FastCleanupAction::DiscardRoot(place) => {
                    let Some(val) = self.structural_values.get(place) else {
                        return false;
                    };
                    if self.needs_descriptor_retirement(val)
                        || crate::engine::custody::place_is_claimed(&self.live_claims, *place)
                    {
                        return false;
                    }
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *place,
                    );
                    if range.len() != 1
                        || !self.live_affine_frontier.as_slice()[range.start]
                            .path
                            .is_empty()
                    {
                        return false;
                    }
                }
                FastCleanupAction::RetireHome(place) => {
                    let Some(val) = self.structural_values.get(place) else {
                        return false;
                    };
                    if self.needs_descriptor_retirement(val)
                        || !crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            *place,
                        )
                        .is_empty()
                        || crate::engine::custody::place_is_claimed(&self.live_claims, *place)
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    #[inline]
    fn commit_fast_cleanups(&mut self, actions: &[FastCleanupAction]) {
        if actions.is_empty() {
            return;
        }
        let has_bytes = !self.byte_sequence_values.is_empty();
        let has_views = !self.element_view_values.is_empty();
        let has_backings = !self.aggregate_argument_backings.is_empty();
        let has_loans = !self.primitive_loan_values.is_empty();
        for action in actions {
            match action {
                FastCleanupAction::DiscardRoot(place) => {
                    self.structural_values.remove(place);
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *place,
                    );
                    if range.len() == 1 {
                        self.live_affine_frontier.remove_range(range);
                    }
                    if has_bytes {
                        self.byte_sequence_values.remove(place);
                    }
                    if has_views {
                        self.element_view_values.remove(place);
                    }
                }
                FastCleanupAction::RetireHome(place) => {
                    self.structural_values.remove(place);
                    if has_bytes {
                        self.byte_sequence_values.remove(place);
                    }
                    if has_views {
                        self.element_view_values.remove(place);
                    }
                    if has_backings {
                        self.aggregate_argument_backings.remove(place);
                    }
                    if has_loans {
                        self.primitive_loan_values.remove(place);
                    }
                }
            }
        }
    }

    #[inline]
    pub(crate) fn try_execute_fast_edge(
        &mut self,
        edge: &FastEdge,
        terminator: &Terminator,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if !self.linear_homes.is_empty() {
            return Ok(None);
        }
        if !self.preflight_fast_cleanups(&edge.cleanup_actions, edge.records_retired_homes) {
            return Ok(None);
        }
        // Check that neither `retire_places` nor `rebind_places` conflicts with
        // live affine discards or live claims (unrelated affine locals in the
        // frame stay untouched on the fast edge!).
        if !self.live_affine_frontier.is_empty() {
            if !edge.retire_places.is_empty()
                && self.live_affine_frontier.iter().any(|entry| {
                    Self::sorted_places_contains(&edge.retire_places, entry.place)
                        && !edge.cleanup_actions.iter().any(|action| {
                            matches!(action, FastCleanupAction::DiscardRoot(p) if *p == entry.place)
                        })
                        && !edge.rebind_places.iter().any(|rebind| {
                            rebind.kind.is_affine_owned() && rebind.arg_place == entry.place
                        })
                })
            {
                return Ok(None);
            }
            for rebind in edge.rebind_places.iter() {
                let param_is_retired_by_move =
                    rebind.kind.is_affine_owned() && rebind.arg_place == rebind.param_place;
                let param_is_cleaned = edge.cleanup_actions.iter().any(|action| {
                    matches!(action, FastCleanupAction::DiscardRoot(p) if *p == rebind.param_place)
                });
                if !param_is_retired_by_move
                    && !param_is_cleaned
                    && !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        rebind.param_place,
                    )
                    .is_empty()
                {
                    return Ok(None);
                }
                match rebind.kind {
                    BorrowedParamKind::Plain
                    | BorrowedParamKind::MutablePlain
                    | BorrowedParamKind::OwnedPlain { .. }
                    | BorrowedParamKind::OwnedByteSequence { .. }
                    | BorrowedParamKind::OwnedElementView { .. } => {}
                    BorrowedParamKind::SharedByteSequence => {
                        if !crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            rebind.arg_place,
                        )
                        .is_empty()
                        {
                            return Ok(None);
                        }
                    }
                    BorrowedParamKind::SharedElementView => {
                        let range = crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            rebind.arg_place,
                        );
                        if self.live_affine_frontier.as_slice()[range]
                            .last()
                            .is_some_and(|entry| !entry.path.is_empty())
                        {
                            return Ok(None);
                        }
                    }
                }
            }
        }
        if !self.live_claims.is_empty() {
            if !edge.retire_places.is_empty()
                && self.live_claims.values().any(|claim| {
                    claim
                        .place
                        .is_some_and(|p| Self::sorted_places_contains(&edge.retire_places, p))
                })
            {
                return Ok(None);
            }
            if edge.rebind_places.iter().any(|rebind| {
                crate::engine::custody::place_is_claimed(&self.live_claims, rebind.param_place)
            }) {
                return Ok(None);
            }
        }
        let needs_retire = self.has_live_retire_place(&edge.retire_places);
        if needs_retire
            && (edge.retire_has_primitive_locals
                || !self.access_view_occurrences.is_empty()
                || !self.scalar_array_values.is_empty()
                || !self.aggregate_argument_backings.is_empty()
                || !self.primitive_loan_values.is_empty()
                || (self.may_have_descriptor_cells()
                    && edge.retire_places.iter().any(|place| {
                        self.structural_values
                            .get(place)
                            .is_some_and(|val| self.needs_descriptor_retirement(val))
                    })))
        {
            return Ok(None);
        }
        if !edge.rebind_places.is_empty()
            && ((self.may_have_descriptor_cells()
                && edge.rebind_places.iter().any(|rebind| {
                    rebind.arg_place != rebind.param_place
                        && self
                            .structural_values
                            .get(&rebind.param_place)
                            .is_some_and(|val| self.needs_descriptor_retirement(val))
                }))
                || (!self.scalar_array_values.is_empty()
                    && edge
                        .rebind_places
                        .iter()
                        .any(|rebind| self.scalar_array_values.contains_key(&rebind.param_place))))
        {
            return Ok(None);
        }
        let mut single_rebind: Option<(
            PlaceId,
            StructuralTypeId,
            BorrowedParamKind,
            FastBorrowedValue,
        )> = None;
        let mut inline_rebinds: [Option<(
            PlaceId,
            StructuralTypeId,
            BorrowedParamKind,
            FastBorrowedValue,
        )>; 4] = [const { None }; 4];
        let mut inline_rebind_count = 0usize;
        let mut multi_rebind: Vec<(
            PlaceId,
            StructuralTypeId,
            BorrowedParamKind,
            FastBorrowedValue,
        )> = Vec::new();
        let has_cleanups = !edge.cleanup_actions.is_empty();
        let has_affine_owned_move = edge
            .rebind_places
            .iter()
            .any(|rebind| rebind.kind.is_affine_owned());
        let mut rebind_cells = 0usize;
        if edge.rebind_places.len() == 1 {
            let rebind = &edge.rebind_places[0];
            let Some(binding) = self.fast_borrowed_binding(
                rebind.arg_place,
                rebind.expected_type,
                &rebind.required_qualifications,
                rebind.kind,
            ) else {
                return Ok(None);
            };
            if rebind.arg_place != rebind.param_place || needs_retire || has_cleanups {
                rebind_cells = binding.cell_count();
                single_rebind = Some((
                    rebind.param_place,
                    rebind.expected_type,
                    rebind.kind,
                    binding,
                ));
            }
        } else if edge.rebind_places.len() <= 4 && !edge.rebind_places.is_empty() {
            for (slot_out, rebind) in inline_rebinds[..edge.rebind_places.len()]
                .iter_mut()
                .zip(edge.rebind_places.iter())
            {
                let Some(binding) = self.fast_borrowed_binding(
                    rebind.arg_place,
                    rebind.expected_type,
                    &rebind.required_qualifications,
                    rebind.kind,
                ) else {
                    return Ok(None);
                };
                rebind_cells += binding.cell_count();
                *slot_out = Some((
                    rebind.param_place,
                    rebind.expected_type,
                    rebind.kind,
                    binding,
                ));
            }
            inline_rebind_count = edge.rebind_places.len();
        } else if !edge.rebind_places.is_empty() {
            multi_rebind.reserve(edge.rebind_places.len());
            for rebind in edge.rebind_places.iter() {
                let Some(binding) = self.fast_borrowed_binding(
                    rebind.arg_place,
                    rebind.expected_type,
                    &rebind.required_qualifications,
                    rebind.kind,
                ) else {
                    return Ok(None);
                };
                rebind_cells += binding.cell_count();
                multi_rebind.push((
                    rebind.param_place,
                    rebind.expected_type,
                    rebind.kind,
                    binding,
                ));
            }
        }
        let scalar_cells = if self.account.is_some() {
            edge.arg_slots
                .iter()
                .zip(edge.param_slots.iter())
                .filter(|&(&arg_slot, &(param_slot, _))| {
                    (edge.has_self_rebind || arg_slot != param_slot)
                        && !self.values.is_dense_occupied(param_slot)
                })
                .count()
        } else {
            0
        };
        let mut budget;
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
            budget = self.reserve_cell_budget(rebind_cells)?;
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
            budget = self.reserve_cell_budget(scalar_cells + rebind_cells)?;
            for (&arg_slot, &(param_slot, _)) in edge.arg_slots.iter().zip(edge.param_slots.iter())
            {
                if arg_slot != param_slot {
                    let val = self
                        .values
                        .get_dense(arg_slot)
                        .expect("validated dense argument slot before meter charge")
                        .clone();
                    self.values.set_dense_funded(param_slot, val, &mut budget)?;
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
            budget = self.reserve_cell_budget(scalar_cells + rebind_cells)?;
            for ((param_slot, _), slot_in) in edge
                .param_slots
                .iter()
                .zip(inline[..edge.arg_slots.len()].iter_mut())
            {
                if let Some(val) = slot_in.take() {
                    self.values
                        .set_dense_funded(*param_slot, val, &mut budget)?;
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
            budget = self.reserve_cell_budget(scalar_cells + rebind_cells)?;
            for ((param_slot, _), val) in edge.param_slots.iter().zip(staged) {
                self.values
                    .set_dense_funded(*param_slot, val, &mut budget)?;
            }
        }
        self.commit_fast_cleanups(&edge.cleanup_actions);
        if has_affine_owned_move {
            for rebind in edge.rebind_places.iter() {
                if rebind.kind.is_affine_owned()
                    && (edge.rebind_places.len() > 1
                        || rebind.arg_place != rebind.param_place
                        || needs_retire
                        || has_cleanups)
                {
                    self.structural_values.remove(&rebind.arg_place);
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        rebind.arg_place,
                    );
                    if range.len() == 1 {
                        self.live_affine_frontier.remove_range(range);
                    }
                    match rebind.kind {
                        BorrowedParamKind::OwnedByteSequence { .. } => {
                            self.byte_sequence_values.remove(&rebind.arg_place);
                        }
                        BorrowedParamKind::OwnedElementView { .. } => {
                            self.element_view_values.remove(&rebind.arg_place);
                        }
                        BorrowedParamKind::Plain
                        | BorrowedParamKind::MutablePlain
                        | BorrowedParamKind::SharedByteSequence
                        | BorrowedParamKind::SharedElementView
                        | BorrowedParamKind::OwnedPlain { .. } => {}
                    }
                }
            }
        }
        if needs_retire {
            let has_bytes = !self.byte_sequence_values.is_empty();
            let has_views = !self.element_view_values.is_empty();
            if self.structural_values.len() < edge.retire_places.len() {
                let last_index = edge.retire_places.len() - 1;
                let first_retire = edge.retire_places[0];
                let last_retire = edge.retire_places[last_index];
                let first_raw = first_retire.get();
                let is_contiguous = last_retire.get() - first_raw == last_index as u64;
                let in_retire_set = |place: PlaceId| -> bool {
                    if place < first_retire || place > last_retire {
                        return false;
                    }
                    if is_contiguous || place == first_retire || place == last_retire {
                        return true;
                    }
                    if last_index <= 1 {
                        return false;
                    }
                    let offset = (place.get() - first_raw) as usize;
                    (offset < last_index && edge.retire_places[offset] == place)
                        || edge.retire_places[1..last_index]
                            .binary_search(&place)
                            .is_ok()
                };
                self.structural_values
                    .retain(|&place, _| !in_retire_set(place));
                if has_bytes {
                    self.byte_sequence_values
                        .retain(|&place, _| !in_retire_set(place));
                }
                if has_views {
                    self.element_view_values
                        .retain(|&place, _| !in_retire_set(place));
                }
            } else {
                for &place in edge.retire_places.iter() {
                    if self.structural_values.remove(&place).is_some() {
                        if has_bytes {
                            self.byte_sequence_values.remove(&place);
                        }
                        if has_views {
                            self.element_view_values.remove(&place);
                        }
                    }
                }
            }
        }
        if let Some((param_place, param_ty, kind, binding)) = single_rebind {
            self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
            if kind.is_affine_owned() {
                self.live_affine_frontier
                    .insert(terminal_psi::StructuralAffineDiscard {
                        place: param_place,
                        path: Vec::new(),
                        structural_type: param_ty,
                    });
            }
        } else if inline_rebind_count > 0 {
            for slot_in in &mut inline_rebinds[..inline_rebind_count] {
                if let Some((param_place, param_ty, kind, binding)) = slot_in.take() {
                    self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
                    if kind.is_affine_owned() {
                        self.live_affine_frontier
                            .insert(terminal_psi::StructuralAffineDiscard {
                                place: param_place,
                                path: Vec::new(),
                                structural_type: param_ty,
                            });
                    }
                }
            }
        } else {
            for (param_place, param_ty, kind, binding) in multi_rebind {
                self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
                if kind.is_affine_owned() {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: param_place,
                            path: Vec::new(),
                            structural_type: param_ty,
                        });
                }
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
        has_primitive_locals: bool,
        cleanup_actions: &[FastCleanupAction],
        terminator: &Terminator,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
            || !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.call_stack.is_empty()
            || self.returning_owned_activation()
            || self.activation_storage.has_ledgers()
            || has_primitive_locals
            || !self.access_view_occurrences.is_empty()
            || self.scalar_array_values.has_retired()
        {
            return Ok(None);
        }
        if self.may_have_descriptor_cells()
            && self
                .structural_values
                .values()
                .any(|val| self.needs_descriptor_retirement(val))
        {
            return Ok(None);
        }
        if !self.preflight_fast_cleanups(cleanup_actions, false) {
            return Ok(None);
        }
        // Every live affine discard in the callee must be settled by `cleanup_actions`.
        let discard_root_count = cleanup_actions
            .iter()
            .filter(|action| matches!(action, FastCleanupAction::DiscardRoot(_)))
            .count();
        if self.live_affine_frontier.len() != discard_root_count {
            return Ok(None);
        }
        let Some(caller_ref) = self.call_stack.last() else {
            return Ok(None);
        };
        if !caller_ref.loan_completions.is_empty() {
            return Ok(None);
        }
        let caller_dst =
            if let (SuspendedCallResult::Scalar(id), Some(_)) = (&caller_ref.result, returned) {
                Some(*id)
            } else if let (SuspendedCallResult::Unit, None) = (&caller_ref.result, returned) {
                None
            } else {
                return Ok(None);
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

    /// Execute a fast-path plain structural return back to an ordinary caller frame.
    #[inline]
    pub(crate) fn try_execute_fast_return_structural(
        &mut self,
        source: PlaceId,
        expected_type: StructuralTypeId,
        expected_qualifications: &[semantic_vocabulary::StructuralDomainId],
        multiplicity: StructuralMultiplicity,
        has_primitive_locals: bool,
        cleanup_actions: &[FastCleanupAction],
        terminator: &Terminator,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
            || !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.call_stack.is_empty()
            || self.returning_owned_activation()
            || self.activation_storage.has_ledgers()
            || has_primitive_locals
            || !self.access_view_occurrences.is_empty()
            || self.scalar_array_values.has_retired()
            || self.scalar_array_values.contains_key(&source)
            || (self.may_have_descriptor_cells()
                && self
                    .structural_values
                    .iter()
                    .any(|(&place, val)| place != source && self.needs_descriptor_retirement(val)))
        {
            return Ok(None);
        }
        if !self.preflight_fast_cleanups(cleanup_actions, false) {
            return Ok(None);
        }
        let Some(value) = self.structural_values.get(&source) else {
            return Ok(None);
        };
        if value.structural_type != expected_type
            || !value.projected_qualifications.is_empty()
            || !value.path.is_empty()
            || expected_qualifications
                .iter()
                .any(|domain| !value.qualifications.contains(domain))
        {
            return Ok(None);
        }
        let discard_root_count = cleanup_actions
            .iter()
            .filter(|action| matches!(action, FastCleanupAction::DiscardRoot(_)))
            .count();
        let source_range =
            crate::engine::custody::frontier_place_range(&self.live_affine_frontier, source);
        let expected_source_frontier = usize::from(multiplicity == StructuralMultiplicity::Affine);
        if source_range.len() != expected_source_frontier
            || self.live_affine_frontier.len() != discard_root_count + expected_source_frontier
        {
            return Ok(None);
        }
        if expected_source_frontier == 1 {
            let entry = &self.live_affine_frontier.as_slice()[source_range.start];
            if !entry.path.is_empty() || entry.structural_type != expected_type {
                return Ok(None);
            }
        }
        let byte_sequence = match self.byte_sequence_values.get(&source) {
            None => None,
            Some(
                binding @ crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                    bytes,
                ),
            ) if bytes.matches_descriptor_home(value) => Some(binding.clone()),
            Some(
                crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(_)
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(_)
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableArray {
                    ..
                }
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableField {
                    ..
                }
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableOwner {
                    ..
                },
            ) => return Ok(None),
        };
        let element_view = match self.element_view_values.get(&source) {
            None => None,
            Some(view) if view.matches_descriptor_home(value) => Some(view.clone()),
            Some(_) => return Ok(None),
        };
        let Some(caller_ref) = self.call_stack.last() else {
            return Ok(None);
        };
        if !caller_ref.loan_completions.is_empty() {
            return Ok(None);
        }
        let dest_place = match &caller_ref.result {
            SuspendedCallResult::Structural {
                result,
                opened_owner: None,
                claim_origin: crate::engine::execution::ResultClaimOrigin::CalleeReturn,
                expected_reference_backings,
                preserved_projected_qualifications,
                profile_completion: None,
            } if expected_reference_backings.all_items().is_empty()
                && result.structural_type == expected_type
                && result.multiplicity == multiplicity
                && result.qualifications.as_slice() == expected_qualifications
                && result.projected_qualifications.is_empty()
                && result.claims.is_empty()
                && preserved_projected_qualifications.is_empty()
                && !caller_ref.structural_values.contains_key(&result.place)
                && !caller_ref.scalar_array_values.contains_key(&result.place)
                && !caller_ref.element_view_values.contains_key(&result.place)
                && !caller_ref.byte_sequence_values.contains_key(&result.place)
                && crate::engine::custody::frontier_place_range(
                    &caller_ref.live_affine_frontier,
                    result.place,
                )
                .is_empty() =>
            {
                result.place
            }
            SuspendedCallResult::Unit
            | SuspendedCallResult::Scalar(_)
            | SuspendedCallResult::Structural { .. }
            | SuspendedCallResult::NoNormal { .. }
            | SuspendedCallResult::ExternalCompletion { .. }
            | SuspendedCallResult::OwnedCleanups { .. } => return Ok(None),
        };
        let returned_value = value.clone();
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
        let needed_cells =
            1 + usize::from(byte_sequence.is_some()) + usize::from(element_view.is_some());
        let mut budget = self.reserve_cell_budget(needed_cells)?;
        self.structural_values
            .insert_funded(dest_place, returned_value, &mut budget)?;
        if let Some(binding) = byte_sequence {
            self.byte_sequence_values
                .insert_funded(dest_place, binding, &mut budget)?;
        }
        if let Some(view) = element_view {
            self.element_view_values
                .insert_funded(dest_place, view, &mut budget)?;
        }
        if multiplicity == StructuralMultiplicity::Affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place: dest_place,
                    path: Vec::new(),
                    structural_type: expected_type,
                });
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
                has_primitive_locals: false,
                cleanup_actions: Box::from([]),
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
            | other @ CompiledTerminator::FastReturnStructural { .. }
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
            | other @ CompiledTerminator::FastReturnStructural { .. }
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
            | other @ CompiledTerminator::FastReturnStructural { .. }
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

    #[test]
    fn fast_scalar_record_lifecycle_and_structural_call_match_semantics() {
        let mut module = (**empty_program().catalogs).clone();
        let record_type_id = StructuralTypeId::new(1).unwrap();
        let left_identity = terminal_psi::TerminalIdentityIndex(1);
        let right_identity = terminal_psi::TerminalIdentityIndex(2);
        let left_field = StructuralFieldId::new(1).unwrap();
        let right_field = StructuralFieldId::new(2).unwrap();
        module
            .types
            .structural_types
            .push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: record_type_id,
                identity: Default::default(),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: left_field,
                            identity: left_identity,
                            relevance: terminal_psi::BindingRelevance::Relevant,
                            field_type: terminal_psi::StructuralFieldType::Scalar(
                                ScalarType::Integer(u64_ty()),
                            ),
                            storage: None,
                        },
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: right_field,
                            identity: right_identity,
                            relevance: terminal_psi::BindingRelevance::Relevant,
                            field_type: terminal_psi::StructuralFieldType::Scalar(
                                ScalarType::Integer(u64_ty()),
                            ),
                            storage: None,
                        },
                    ],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });

        let make_struct_result = |place| {
            OperationResult::Structural(Box::new(terminal_psi::StructuralOperationResult {
                place,
                structural_type: record_type_id,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            }))
        };
        let make_affine_param = |place| terminal_psi::StructuralParameterDeclaration {
            position: 0,
            place,
            structural_type: record_type_id,
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
            qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        };

        // Helper machine (id=2): takes Owned Affine Pair and scalar delta, returns Pair(left+delta, right).
        let helper_id = MachineId::new(2).unwrap();
        let helper_entry = BlockId::new(1).unwrap();
        let helper_param_place = PlaceId::new(1).unwrap();
        let helper_out_place = PlaceId::new(2).unwrap();
        let helper_delta = val_decl(1);
        let helper_left = val_decl(2);
        let helper_right = val_decl(3);
        let helper_sum = val_decl(4);
        let mut helper = module.machines[0].clone();
        helper.id = helper_id;
        helper.contract.parameters = vec![helper_delta];
        helper.contract.structural_parameters = vec![make_affine_param(helper_param_place)];
        helper.structural_places = vec![
            terminal_psi::StructuralPlaceDeclaration {
                id: helper_param_place,
                kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: helper_out_place,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(4).unwrap(),
                    structural_type: record_type_id,
                },
            },
        ];
        helper.entry = helper_entry;
        helper.blocks = vec![Block {
            id: helper_entry,
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(helper_left),
                    OperationKind::PrimitiveScalarRead {
                        source: helper_param_place,
                        path: vec![StructuralPathSegment::Field(left_identity)],
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(helper_right),
                    OperationKind::PrimitiveScalarRead {
                        source: helper_param_place,
                        path: vec![StructuralPathSegment::Field(right_identity)],
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(3).unwrap(),
                    OperationResult::Scalar(helper_sum),
                    OperationKind::WrappingIntegerAdd {
                        left: helper_left.id,
                        right: helper_delta.id,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(4).unwrap(),
                    make_struct_result(helper_out_place),
                    OperationKind::EstablishRecord {
                        fields: vec![
                            terminal_psi::RecordFieldInitializer {
                                field: left_field,
                                value: terminal_psi::RecordFieldValue::Scalar {
                                    value: helper_sum.id,
                                    range_obligation: None,
                                },
                            },
                            terminal_psi::RecordFieldInitializer {
                                field: right_field,
                                value: terminal_psi::RecordFieldValue::Scalar {
                                    value: helper_right.id,
                                    range_obligation: None,
                                },
                            },
                        ],
                    },
                ),
            ],
            terminator: Terminator::ReturnStructural {
                edge: EdgeId::new(1).unwrap(),
                source: helper_out_place,
                returned_claims: Vec::new(),
                cleanup_actions: vec![terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
                    helper_param_place,
                )],
            },
            assembly_exit: None,
        }];
        helper.contract.result =
            TerminalMachineResult::Structural(terminal_psi::StructuralResultDeclaration {
                place: PlaceId::new(99).unwrap(),
                structural_type: record_type_id,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                reference_sources: Vec::new(),
            });
        module.machines.push(helper);

        // Entry machine (id=1): EstablishStructuralLocal -> EstablishRecord -> StoreStructuralField ->
        // CallStructuralWithScalarArguments(bump_pair) -> Jump(Owned Affine block arg) -> Read & Return.
        let main_b0 = BlockId::new(1).unwrap();
        let main_b1 = BlockId::new(2).unwrap();
        let p_local = PlaceId::new(1).unwrap();
        let p_init = PlaceId::new(2).unwrap();
        let p_called = PlaceId::new(3).unwrap();
        let p_block_arg = PlaceId::new(4).unwrap();
        let v_a = val_decl(1);
        let v_b = val_decl(2);
        let v_delta = val_decl(3);
        let v_out_l = val_decl(4);
        let v_out_r = val_decl(5);
        let v_total = val_decl(6);

        let main = &mut module.machines[0];
        main.contract.result = TerminalMachineResult::Scalar(v_total);
        main.structural_places = vec![
            terminal_psi::StructuralPlaceDeclaration {
                id: p_local,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(4).unwrap(),
                    structural_type: record_type_id,
                },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: p_init,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(5).unwrap(),
                    structural_type: record_type_id,
                },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: p_called,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(7).unwrap(),
                    structural_type: record_type_id,
                },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: p_block_arg,
                kind: semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                    block: main_b1,
                    position: 0,
                },
            },
        ];
        main.blocks = vec![
            Block {
                id: main_b0,
                parameters: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(1).unwrap(),
                        OperationResult::Scalar(v_a),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(10),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(2).unwrap(),
                        OperationResult::Scalar(v_b),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(20),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(3).unwrap(),
                        OperationResult::Scalar(v_delta),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(7),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(4).unwrap(),
                        make_struct_result(p_local),
                        OperationKind::EstablishStructuralLocal {},
                    ),
                    Operation::unsuspended(
                        OperationId::new(5).unwrap(),
                        make_struct_result(p_init),
                        OperationKind::EstablishRecord {
                            fields: vec![
                                terminal_psi::RecordFieldInitializer {
                                    field: left_field,
                                    value: terminal_psi::RecordFieldValue::Scalar {
                                        value: v_a.id,
                                        range_obligation: None,
                                    },
                                },
                                terminal_psi::RecordFieldInitializer {
                                    field: right_field,
                                    value: terminal_psi::RecordFieldValue::Scalar {
                                        value: v_b.id,
                                        range_obligation: None,
                                    },
                                },
                            ],
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(6).unwrap(),
                        OperationResult::Unit,
                        OperationKind::StoreStructuralField {
                            disposition:
                                terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
                            destination: p_local,
                            path: Vec::new(),
                            field: None,
                            value: terminal_psi::StructuralArgument {
                                place: p_init,
                                path: Vec::new(),
                                access: StructuralAccess::Owned,
                            },
                            streaming: false,
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(7).unwrap(),
                        make_struct_result(p_called),
                        OperationKind::CallStructuralWithScalarArguments {
                            callee: helper_id,
                            arguments: vec![v_delta.id],
                            erased_arguments: Vec::new(),
                            erased_proof_arguments: Vec::new(),
                            structural_arguments: vec![terminal_psi::StructuralArgument {
                                place: p_local,
                                path: Vec::new(),
                                access: StructuralAccess::Owned,
                            }],
                            claim_transfers: Vec::new(),
                            requirement_obligations: Vec::new(),
                            crash_continuations: Vec::new(),
                            selected_evidence: Vec::new(),
                        },
                    ),
                ],
                terminator: Terminator::Jump {
                    edge: EdgeId::new(1).unwrap(),
                    target: main_b1,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: vec![terminal_psi::StructuralArgument {
                        place: p_called,
                        path: Vec::new(),
                        access: StructuralAccess::Owned,
                    }],
                    cleanup_actions: Vec::new(),
                },
                assembly_exit: None,
            },
            Block {
                id: main_b1,
                parameters: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: vec![make_affine_param(p_block_arg)],
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(8).unwrap(),
                        OperationResult::Scalar(v_out_l),
                        OperationKind::PrimitiveScalarRead {
                            source: p_block_arg,
                            path: vec![StructuralPathSegment::Field(left_identity)],
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(9).unwrap(),
                        OperationResult::Scalar(v_out_r),
                        OperationKind::PrimitiveScalarRead {
                            source: p_block_arg,
                            path: vec![StructuralPathSegment::Field(right_identity)],
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(10).unwrap(),
                        OperationResult::Scalar(v_total),
                        OperationKind::WrappingIntegerAdd {
                            left: v_out_l.id,
                            right: v_out_r.id,
                        },
                    ),
                ],
                terminator: Terminator::Return {
                    edge: EdgeId::new(2).unwrap(),
                    value: v_total.id,
                    cleanup_actions: vec![terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
                        p_block_arg,
                    )],
                },
                assembly_exit: None,
            },
        ];

        let program = Arc::new(AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&module).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
            None,
            None,
        ));
        let compiled = CompiledProgram::compile(&program);
        let main_compiled = compiled.machine(&program, 0).unwrap();
        assert!(matches!(
            main_compiled.blocks[0].ops[3],
            CompiledOp::FastEstablishStructuralLocal {
                is_affine: true,
                ..
            }
        ));
        assert!(matches!(
            main_compiled.blocks[0].ops[4],
            CompiledOp::FastEstablishScalarRecord {
                is_affine: true,
                ..
            }
        ));
        assert!(matches!(
            main_compiled.blocks[0].ops[5],
            CompiledOp::FastStoreScalarRecord {
                source_is_affine: true,
                ..
            }
        ));
        assert!(matches!(
            main_compiled.blocks[0].ops[6],
            CompiledOp::FastBorrowedCall {
                dst: FastCallDestination::Structural(_),
                ..
            }
        ));
        assert!(matches!(
            main_compiled.blocks[0].terminator,
            CompiledTerminator::FastJump(_)
        ));
        assert!(matches!(
            main_compiled.blocks[1].terminator,
            CompiledTerminator::FastReturnScalar { .. }
        ));
        let helper_compiled = compiled.machine(&program, 1).unwrap();
        assert!(matches!(
            helper_compiled.blocks[0].terminator,
            CompiledTerminator::FastReturnStructural { .. }
        ));

        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let mut meter = WorkMeter::with_budget(10_000);
        let mut handler = RejectingHandler;
        let status = execution.resume(&mut meter, &mut handler).unwrap();
        assert_eq!(
            status,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer {
                    scalar_type: u64_ty(),
                    value: IntegerValue::Unsigned(37),
                }
            ))
        );
    }
}
