// First-class Stage 01 SSA lowering for SIMD values and homogeneous vector records.
//
// Omega represents packed SIMD values (`Lanes<T, N>`, `[T; N]`) as ordinary
// structural places in Terminal Psi and `LegalizedScalarFunction`. Without
// first-class vector SSA lowering, every packed operation, slice load/store,
// homogeneous splat, and loop-carried `Lanes<T, N>` block parameter allocates a
// `LocalStorageSlotId` and round-trips through stack memory.
//
// `VectorSsaPlan` pre-classifies every non-escaping, SIMD-participating 16-,
// 32-, or 64-byte vector or aggregate of vector chunks whose
// uses and block-level CPU features admit direct register residency in
// `VECTOR128`, `VECTOR256`, or `VECTOR512` virtual registers. Promoted places
// live in `Transport::packed_vectors` (and promoted `StructuralBlockParameter`s
// become native `SelectedBlockParameter`s with zero arbitrary parameter cap),
// emitting direct `PackedLoad*` / `PackedStore*` / `PackedBroadcastGpr*` /
// `PackedMaterializeZero*` instructions with zero temporary stack slots.

use super::aggregates::place_aliasing::{self, PlaceAliasingFacts};
use super::scalars::packed_f32x8::is_f32x8_op;
use super::scalars::packed_int256::is_int256_op;
use super::{
    LegalizedScalarInstructionKind, PlaceId, SelectedBlockId, ValueId, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::scalar_graph::WideFeatures;
use operation_evidence::provenance::ValueDefinitionSite;
use register_model::{PreparedRegisterConstraintCatalog, RegisterClassId};
use selected_instructions::{MachineSemanticKind, SelectedConstraintKeys};
use semantic_vocabulary::{BlockId, OperationId};
use target::{Architecture, NativeTarget, X86FeatureSet, X86TargetFeature};
use terminal_psi::{RecordFieldValue, StructuralAccess};

// Bound the scratch buffers shared by emission and edge transport. Only
// promoted block parameters need a copyable array of value/register pairs.
pub(crate) const MAX_VECTOR_CHUNKS: usize = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PackedVectorChunk {
    pub(crate) place: PlaceId,
    pub(crate) byte_offset: u32,
    pub(crate) byte_width: u32,
    pub(crate) register: VirtualRegisterId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct VectorSsaSpec {
    pub(crate) total_bytes: u32,
    pub(crate) chunk_bytes: u32,
}

impl VectorSsaSpec {
    pub(crate) const fn chunk_count(self) -> usize {
        (self.total_bytes / self.chunk_bytes) as usize
    }
}

// Match the register bank required by the selected packed operation. The two
// F16C conversions share the integer selector but only imply AVX, not AVX2.
fn packed_transport_feature(kind: &LegalizedScalarInstructionKind) -> Option<X86TargetFeature> {
    if is_int256_op(kind) {
        return Some(
            if matches!(
                kind,
                LegalizedScalarInstructionKind::PackedFloatUnary { .. }
            ) {
                X86TargetFeature::Avx
            } else {
                X86TargetFeature::Avx2
            },
        );
    }
    is_f32x8_op(kind).then_some(X86TargetFeature::Avx)
}

fn resolve_slice_bounds(
    const_u64_values: &mut Vec<(ValueId, u64)>,
    add_u64_ops: &[(ValueId, ValueId, ValueId)],
) {
    // Resolve each sum once, including chains in reverse block order.
    // Use the sorted operand edges for sparse ValueIds.
    let mut users = Vec::with_capacity(add_u64_ops.len() * 2);
    for (index, &(_, left, right)) in add_u64_ops.iter().enumerate() {
        users.push((left, index));
        users.push((right, index));
    }
    users.sort_unstable();
    let mut first_operand = vec![None; add_u64_ops.len()];
    let mut next = 0;
    while next < const_u64_values.len() {
        let (value, constant) = const_u64_values[next];
        next += 1;
        let start = users.partition_point(|&(operand, _)| operand < value);
        for &(operand, index) in &users[start..] {
            if operand != value {
                break;
            }
            if let Some(first) = first_operand[index].replace(constant)
                && let Some(sum) = constant.checked_add(first)
            {
                const_u64_values.push((add_u64_ops[index].0, sum));
            }
        }
    }
    const_u64_values.sort_unstable_by_key(|&(value, _)| value);
}

fn is_vector_byte_size(total_bytes: u32) -> bool {
    select_vector_spec(total_bytes, true, |_| true).is_some()
}

fn select_vector_spec(
    total_bytes: u32,
    prefer_zmm: bool,
    admits: impl Fn(u32) -> bool,
) -> Option<VectorSsaSpec> {
    [64, 32, 16].into_iter().find_map(|chunk_bytes| {
        (total_bytes != 0
            && (chunk_bytes != 64 || prefer_zmm)
            && total_bytes.is_multiple_of(chunk_bytes)
            && total_bytes / chunk_bytes <= MAX_VECTOR_CHUNKS as u32
            && admits(chunk_bytes))
        .then_some(VectorSsaSpec {
            total_bytes,
            chunk_bytes,
        })
    })
}

fn vector_record_spec(
    total_bytes: u32,
    field_count: usize,
    admits: impl Fn(u32) -> bool,
) -> Option<VectorSsaSpec> {
    select_vector_spec(total_bytes, true, |width| {
        (total_bytes / width) as usize == field_count && admits(width)
    })
}

// Both encoders produce one 16-byte register per channel. In particular
// RGBA is four XMM outputs even in a block with wider registers. Only the
// block's proven features authorize the VEX forms and the RGB shuffle mask.
fn deinterleave_spec(
    operation: semantic_vocabulary::PackedIntegerUnaryOperation,
    total_bytes: u32,
    architecture: Architecture,
    proved: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
) -> Option<VectorSsaSpec> {
    use semantic_vocabulary::PackedIntegerUnaryOperation as Unary;
    let rgb = operation == Unary::Deinterleave3U8x16 && total_bytes == 48;
    let semantic = if rgb {
        MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
    } else if operation == Unary::Deinterleave4U8x16 && total_bytes == 64 {
        MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs
    } else {
        return None;
    };
    let supported = architecture == Architecture::Aarch64
        || (architecture == Architecture::X86_64
            && proved.contains(X86TargetFeature::Avx)
            && (!rgb
                || (proved.contains(X86TargetFeature::Ssse3)
                    && proved.contains(X86TargetFeature::Sse4_1))));
    (supported && constraints.for_semantic(semantic).is_some()).then_some(VectorSsaSpec {
        total_bytes,
        chunk_bytes: 16,
    })
}

// The wide selectors already index input chunks by the projection's byte
// offset. A field can therefore supply a whole operand without materializing
// its parent, provided every occurrence uses a supported register form.
fn admits_wide_vector_operand(
    source: &NativeFunction<'_>,
    kind: &LegalizedScalarInstructionKind,
    place: PlaceId,
    spec: VectorSsaSpec,
    features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
) -> bool {
    if !is_int256_op(kind) && !is_f32x8_op(kind) {
        return false;
    }
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as Binary, PackedIntegerUnaryOperation as Unary,
    };
    // Half projections can forward a resident XMM on both architectures.
    // The chunked integer selector also reads each concatenation input and
    // both table operands at their own place-relative displacement.
    let half_projection = matches!(
        kind,
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: Unary::LowHalfU8x32
                | Unary::HighHalfU8x32
                | Unary::LowHalfI16x16
                | Unary::HighHalfI16x16
                | Unary::LowHalfI32x8
                | Unary::HighHalfI32x8,
            ..
        }
    );
    let expected_chunk = if half_projection && spec.chunk_bytes == 16 {
        16
    } else if constraints.packed_load_256.is_none() {
        let LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } = kind else {
            return false;
        };
        if !matches!(
            operation,
            Binary::ConcatPairU8x16ToU8x32
                | Binary::ConcatPairI16x8ToI16x16
                | Binary::ConcatPairI32x4ToI32x8
                | Binary::Permute2x128I16x16 { .. }
        ) && !(*operation == Binary::PermuteVarI32x8
            && constraints
                .for_semantic(MachineSemanticKind::PackedTableLookup2U8x16Reg)
                .is_some())
        {
            return false;
        }
        16
    } else if packed_op_uses_zmm(kind, features) {
        64
    } else if let Some(width) =
        avx2_packed_input_chunk_bytes(kind, constraints.packed_movemask_u8x32_reg.is_some())
    {
        width
    } else {
        return false;
    };
    if spec.chunk_bytes != expected_chunk {
        return false;
    }
    let accepts = |argument: &terminal_psi::StructuralArgument| {
        argument.place != place
            || (argument.access == StructuralAccess::SharedBorrow
                && projected_element_view_window(source, argument)
                    .is_some_and(|(offset, bytes)| vector_window_fits(spec, offset, bytes)))
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only packed operations can read vector chunks"
    )]
    match kind {
        LegalizedScalarInstructionKind::PackedIntegerUnary { result, source, .. }
        | LegalizedScalarInstructionKind::PackedFloatUnary { result, source, .. } => {
            result.place != place && source.place == place && accepts(source)
        }
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            left,
            right,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            left,
            right,
            ..
        } => {
            result.place != place
                && (left.place == place || right.place == place)
                && accepts(left)
                && accepts(right)
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result, a, b, c, ..
        }
        | LegalizedScalarInstructionKind::PackedFloatTernary {
            result, a, b, c, ..
        } => {
            result.place != place
                && [a, b, c].iter().any(|arg| arg.place == place)
                && accepts(a)
                && accepts(b)
                && accepts(c)
        }
        _ => false,
    }
}

fn vector_window_fits(spec: VectorSsaSpec, offset: u32, bytes: u32) -> bool {
    bytes != 0
        && bytes.is_multiple_of(spec.chunk_bytes)
        && vector_slice_compatible(
            spec,
            VectorSsaSpec {
                total_bytes: bytes,
                chunk_bytes: spec.chunk_bytes,
            },
            offset,
        )
}

fn vector_record_sources<'op>(
    source: &NativeFunction<'_>,
    row: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
    spec: VectorSsaSpec,
) -> Option<std::rc::Rc<[PlaceId]>> {
    let row = row.into();
    if spec.chunk_count() < u8::BITS as usize {
        let (sources, count) = multi_field_vector_record_sources(source, row, spec)?;
        return Some(std::rc::Rc::from(&sources[..count]));
    }
    // A full eight-row record has no spare bit for the admission helper's
    // (1 << count) sentinel. Validate its exact cover by slot instead.
    let LegalizedScalarInstructionKind::EstablishRecord { fields, shape, .. } = row.structural()?
    else {
        return None;
    };
    let layout = crate::instruction_selection::selection::record_input::fields(
        source,
        row.structural(),
        row.result,
    )?;
    if shape.byte_size != spec.total_bytes || layout.len() != fields.len() {
        return None;
    }
    ordered_record_rows(
        spec,
        fields
            .iter()
            .zip(layout)
            .map(|(field, (offset, shape, _))| {
                let RecordFieldValue::Structural(argument) = &field.value else {
                    return None;
                };
                (argument.access == StructuralAccess::Owned && argument.path.is_empty())
                    .then_some((offset, shape.byte_size, argument.place))
            }),
    )
}

fn ordered_record_rows(
    spec: VectorSsaSpec,
    fields: impl Iterator<Item = Option<(u32, u32, PlaceId)>>,
) -> Option<std::rc::Rc<[PlaceId]>> {
    let mut sources = [None; MAX_VECTOR_CHUNKS];
    let rows = sources.get_mut(..spec.chunk_count())?;
    for field in fields {
        let (offset, bytes, source) = field?;
        if bytes != spec.chunk_bytes || !offset.is_multiple_of(spec.chunk_bytes) {
            return None;
        }
        if rows
            .get_mut((offset / bytes) as usize)?
            .replace(source)
            .is_some()
        {
            return None;
        }
    }
    rows.iter().copied().collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct VectorSsaBlockParameter {
    pub(crate) source_block: BlockId,
    pub(crate) selected_block: SelectedBlockId,
    pub(crate) place: PlaceId,
    pub(crate) spec: VectorSsaSpec,
    pub(crate) chunk_count: u8,
    pub(crate) chunks: [(ValueId, VirtualRegisterId); MAX_VECTOR_CHUNKS],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum CandidateKind {
    PackedOp {
        def_block: usize,
        def_op: OperationId,
    },
    DeferredLocal {
        def_block: usize,
        source_place: PlaceId,
    },
    WrapperRecord {
        def_block: usize,
        def_op: OperationId,
        source_place: PlaceId,
    },
    MultiFieldVectorRecord {
        def_block: usize,
        def_op: OperationId,
        field_count: u8,
        field_sources: std::rc::Rc<[PlaceId]>,
    },
    LeafCopy {
        def_block: usize,
        def_op: OperationId,
        source_place: PlaceId,
        byte_offset: u32,
    },
    MemoryLeafLoad {
        def_block: usize,
        def_op: OperationId,
        source_place: PlaceId,
    },
    HomogeneousSplat {
        def_block: usize,
        def_op: OperationId,
        lane_bytes: u8,
    },
    Gpr64Pair {
        def_block: usize,
        def_op: OperationId,
    },
    ZeroedVector {
        def_block: usize,
        def_op: OperationId,
    },
    SharedRefAlias {
        def_block: usize,
        def_op: OperationId,
        source_place: PlaceId,
        byte_offset: u32,
    },
    BlockParameter {
        block_index: usize,
        source_block: BlockId,
    },
    EntryVector128,
}

// Forwarding a record never joins adjacent registers. Carry the producer's
// partition through exact aliases even when the destination was seeded before
// its producer (for example a local established before its deferred store).
fn propagate_row_widths(
    candidates: &mut [(PlaceId, VectorSsaSpec, CandidateKind)],
    edges: &[(PlaceId, PlaceId)],
    parameter_edges: &[(PlaceId, PlaceId)],
    admits: impl Fn(usize, u32) -> bool,
) {
    let mut sources = Vec::new();
    for (index, (_, spec, kind)) in candidates.iter().enumerate() {
        if spec.chunk_count() > 1
            && matches!(
                kind,
                CandidateKind::MultiFieldVectorRecord { .. } | CandidateKind::PackedOp { .. }
            )
        {
            sources.push(index);
        }
    }
    if sources.is_empty() {
        return;
    }
    // Visit joins and back edges once. The first producer proposes the row
    // width. Admission still checks every incoming argument and rejects
    // incompatible partitions before allocating any block registers.
    let mut forwarded = vec![false; candidates.len()];
    while let Some(index) = sources.pop() {
        let (source, spec, _) = candidates[index];
        let start = edges.partition_point(|&(place, _)| place < source);
        for &(place, user) in &edges[start..] {
            if place != source {
                break;
            }
            let Ok(user_index) = candidates.binary_search_by_key(&user, |entry| entry.0) else {
                continue;
            };
            if forwarded[user_index] {
                continue;
            }
            let (_, destination, kind) = &mut candidates[user_index];
            if destination.total_bytes != spec.total_bytes {
                continue;
            }
            let block = match *kind {
                CandidateKind::BlockParameter { block_index, .. } => {
                    if parameter_edges.binary_search(&(source, user)).is_err() {
                        continue;
                    }
                    block_index
                }
                CandidateKind::DeferredLocal {
                    source_place,
                    def_block,
                }
                | CandidateKind::WrapperRecord {
                    source_place,
                    def_block,
                    ..
                }
                | CandidateKind::SharedRefAlias {
                    source_place,
                    def_block,
                    byte_offset: 0,
                    ..
                }
                | CandidateKind::LeafCopy {
                    source_place,
                    def_block,
                    byte_offset: 0,
                    ..
                } => {
                    if source_place != source {
                        continue;
                    }
                    def_block
                }
                CandidateKind::PackedOp { .. }
                | CandidateKind::MultiFieldVectorRecord { .. }
                | CandidateKind::LeafCopy { .. }
                | CandidateKind::SharedRefAlias { .. }
                | CandidateKind::MemoryLeafLoad { .. }
                | CandidateKind::HomogeneousSplat { .. }
                | CandidateKind::Gpr64Pair { .. }
                | CandidateKind::ZeroedVector { .. }
                | CandidateKind::EntryVector128 => continue,
            };
            if admits(block, spec.chunk_bytes) {
                *destination = spec;
                forwarded[user_index] = true;
                sources.push(user_index);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum VectorMemoryReason {
    TargetLacksVectorSupport,
    AddressEscaped,
    NotSimdParticipating,
    EntryParameterNotVector128Register,
    AddressJoinedBlockParameter,
    ViewDescriptorBacking,
    RestrictedClaimsOrQualifications,
    UnsupportedVectorByteWidth,
    UnsupportedBlockVectorFeature,
    ByteLiteralOrAliasedByteSlice,
    DeferredOrDirectZeroStoreElided,
    NonVectorProducerInstruction,
    DuplicateCandidateDefinition,
    IncompatibleSourceSpec,
    FragmentScalarizedSource,
    MemoryBackedSourceRequired,
    UnsupportedIncomingBlockEdge,
    UnsupportedTerminatorConsumer,
    UnsupportedConsumerInstruction,
    UnsupportedPackedOperation,
    UnsupportedScalarLaneRead,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum VectorResidencyDecision {
    RegisterSsa(VectorSsaSpec),
    MemoryRequired(VectorMemoryReason),
}

#[derive(Default)]
pub(crate) struct VectorSsaPlan {
    places: Vec<(PlaceId, VectorSsaSpec, u32)>,
    block_parameters: Vec<VectorSsaBlockParameter>,
    view_lengths: std::sync::Arc<[(PlaceId, u64)]>,
    decisions: std::sync::Arc<[(PlaceId, VectorResidencyDecision)]>,
}

impl VectorSsaPlan {
    pub(crate) fn spec(&self, place: PlaceId) -> Option<VectorSsaSpec> {
        self.places
            .binary_search_by_key(&place, |&(candidate, _, _)| candidate)
            .ok()
            .map(|idx| self.places[idx].1)
    }

    pub(crate) fn decision(&self, place: PlaceId) -> Option<VectorResidencyDecision> {
        self.decisions
            .binary_search_by_key(&place, |&(candidate, _)| candidate)
            .ok()
            .map(|entry_index| self.decisions[entry_index].1)
    }

    #[cfg(test)]
    pub(crate) fn with_decisions(
        mut self,
        mut decisions: Vec<(PlaceId, VectorResidencyDecision)>,
    ) -> Self {
        decisions.sort_unstable_by_key(|&(place, _)| place);
        decisions.dedup_by_key(|entry| entry.0);
        self.decisions = std::sync::Arc::from(decisions);
        self
    }

    fn all_memory_required(
        place_facts: &[operation_operands::place_facts::PlaceFact],
        reason: VectorMemoryReason,
    ) -> Self {
        let mut decisions: Vec<(PlaceId, VectorResidencyDecision)> = place_facts
            .iter()
            .filter(|fact| !fact.escapes_address && fact.reg_class.is_vector())
            .map(|fact| (fact.place, VectorResidencyDecision::MemoryRequired(reason)))
            .collect();
        decisions.sort_unstable_by_key(|&(place, _)| place);
        decisions.dedup_by_key(|entry| entry.0);
        Self {
            places: Vec::new(),
            block_parameters: Vec::new(),
            view_lengths: std::sync::Arc::from([]),
            decisions: std::sync::Arc::from(decisions),
        }
    }

    pub(crate) fn slice_offset(&self, place: PlaceId) -> u32 {
        self.places
            .binary_search_by_key(&place, |&(candidate, _, _)| candidate)
            .ok()
            .map_or(0, |idx| self.places[idx].2)
    }

    pub(crate) fn view_length(&self, place: PlaceId) -> Option<u64> {
        self.view_lengths
            .binary_search_by_key(&place, |&(candidate, _)| candidate)
            .ok()
            .map(|idx| self.view_lengths[idx].1)
    }

    pub(crate) fn is_promoted_block_parameter(&self, block: BlockId, place: PlaceId) -> bool {
        self.block_parameter(block, place).is_some()
    }

    pub(crate) fn block_parameter(
        &self,
        block: BlockId,
        place: PlaceId,
    ) -> Option<&VectorSsaBlockParameter> {
        self.block_parameters
            .binary_search_by_key(&(block, place), |entry| (entry.source_block, entry.place))
            .ok()
            .map(|idx| &self.block_parameters[idx])
    }

    pub(crate) fn has_block_parameters(&self) -> bool {
        !self.block_parameters.is_empty()
    }

    pub(crate) fn allocate_block_parameter_registers(
        &mut self,
        source: &NativeFunction<'_>,
        order: &[usize],
        constraints: &SelectedConstraintKeys,
        catalog: &PreparedRegisterConstraintCatalog,
        registers: &mut Vec<VirtualRegister>,
    ) -> Result<(), SelectedInstructionError> {
        if self.block_parameters.is_empty() {
            return Ok(());
        }
        let class_for_width =
            |chunk_bytes: u32| -> Result<RegisterClassId, SelectedInstructionError> {
                let key = match chunk_bytes {
                    16 => constraints.packed_copy_128_reg,
                    32 => constraints.packed_copy_256_reg,
                    64 => constraints.packed_copy_512_reg,
                    _ => None,
                }
                .ok_or_else(SelectedInstructionError::custody)?;
                let row = crate::instruction_selection::selection::constraints::row(catalog, key)?;
                row.operands
                    .first()
                    .map(|op| op.class)
                    .ok_or_else(SelectedInstructionError::custody)
            };
        let mut next_value_raw: u64 = 1;
        for parameter in &source.parameters {
            next_value_raw = next_value_raw.max(parameter.value.get().saturating_add(1));
        }
        for block in &source.blocks {
            for parameter in &block.parameters {
                next_value_raw = next_value_raw.max(parameter.value.get().saturating_add(1));
            }
            for instruction in block.instructions.iter() {
                if let Some(result) = instruction.result {
                    next_value_raw = next_value_raw.max(result.value.get().saturating_add(1));
                }
            }
        }
        for (block_index, &source_index) in order.iter().enumerate() {
            let block = &source.blocks[source_index];
            let selected_block = SelectedBlockId(
                u32::try_from(block_index).map_err(|_| SelectedInstructionError::custody())?,
            );
            let mut next_parameter_index = block.parameters.len();
            let start = self
                .block_parameters
                .partition_point(|entry| entry.source_block < block.id);
            let mut end = start;
            while end < self.block_parameters.len()
                && self.block_parameters[end].source_block == block.id
            {
                end += 1;
            }
            for entry in &mut self.block_parameters[start..end] {
                entry.selected_block = selected_block;
                let register_class = class_for_width(entry.spec.chunk_bytes)?;
                let scalar_type = vector_scalar_type(entry.spec.chunk_bytes)?;
                let count = usize::from(entry.chunk_count);
                for slot in entry.chunks.iter_mut().take(count) {
                    let source_value = ValueId::new(next_value_raw)
                        .ok_or_else(SelectedInstructionError::custody)?;
                    next_value_raw = next_value_raw.saturating_add(1);
                    let virtual_register_id = VirtualRegisterId(
                        u32::try_from(registers.len())
                            .map_err(|_| SelectedInstructionError::custody())?,
                    );
                    let position = u32::try_from(next_parameter_index)
                        .map_err(|_| SelectedInstructionError::custody())?;
                    registers.push(VirtualRegister {
                        id: virtual_register_id,
                        scalar_type,
                        class: register_class,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            source_value,
                            block: selected_block,
                            parameter_index: next_parameter_index,
                        },
                        definition_site: Some(ValueDefinitionSite::TransportParameter {
                            block: block.id,
                            position,
                        }),
                        entry_fixed_view: None,
                    });
                    *slot = (source_value, virtual_register_id);
                    next_parameter_index += 1;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn analyze(
        source: &NativeFunction<'_>,
        inputs: VectorSsaAnalysisInputs<'_>,
    ) -> Self {
        let VectorSsaAnalysisInputs {
            place_facts,
            selected_positions,
            wide_features,
            deployment_features,
            target_env,
            constraints,
            allow_vector128_copy,
            place_aliasing,
            publication,
            byte_slice_aliases,
        } = inputs;
        if source.structural.is_none() || !place_aliasing.has_mention_index() {
            return Self::all_memory_required(
                place_facts,
                VectorMemoryReason::TargetLacksVectorSupport,
            );
        }
        let architecture = target_env.architecture;
        let has_128 = allow_vector128_copy
            && matches!(architecture, Architecture::X86_64 | Architecture::Aarch64)
            && constraints.packed_load_128.is_some()
            && constraints.packed_store_128.is_some()
            && constraints.packed_copy_128_reg.is_some();
        let has_256 = architecture == Architecture::X86_64
            && constraints.packed_load_256.is_some()
            && constraints.packed_store_256.is_some()
            && constraints.packed_copy_256_reg.is_some();
        let has_512 = architecture == Architecture::X86_64
            && constraints.packed_load_512.is_some()
            && constraints.packed_store_512.is_some()
            && constraints.packed_copy_512_reg.is_some();
        if !has_128 && !has_256 && !has_512 {
            return Self::all_memory_required(
                place_facts,
                VectorMemoryReason::TargetLacksVectorSupport,
            );
        }

        // Compute per-block proven features plus whether each block already executes
        // 256-bit AVX/AVX2 packed operations (whose lowering unconditionally emits YMM).
        let base_features = deployment_features.with_implied();
        let proved_block_features: Vec<X86FeatureSet> = (0..source.blocks.len())
            .map(|b_idx| {
                wide_features
                    .map_or(base_features, |wf| wf.at(b_idx))
                    .with_implied()
            })
            .collect();
        let has_packed_op = source
            .blocks
            .first()
            .is_none_or(|block| block.instructions.slab().has_packed_op);
        let block_features: Vec<X86FeatureSet> = source
            .blocks
            .iter()
            .zip(&proved_block_features)
            .map(|(block, &proved)| {
                if !has_256 || !has_packed_op || proved.contains(X86TargetFeature::Avx2) {
                    return proved;
                }
                let mut features = proved;
                for instruction in block.instructions.iter() {
                    if let Some(feature) =
                        instruction.structural().and_then(packed_transport_feature)
                    {
                        features =
                            features.union(X86FeatureSet::from_feature(feature).with_implied());
                        if feature == X86TargetFeature::Avx2 {
                            break;
                        }
                    }
                }
                features
            })
            .collect();

        let block_admits_chunk = |b_idx: usize, chunk_bytes: u32| -> bool {
            match chunk_bytes {
                16 => has_128,
                32 => has_256 && block_features[b_idx].contains(X86TargetFeature::Avx),
                64 => has_512 && block_features[b_idx].contains(X86TargetFeature::Avx512f),
                _ => false,
            }
        };

        // 1. Identify all SIMD-participating places by seeding from packed ops and
        //    propagating across whole-value copies, wrapper records, shared refs,
        //    and block-parameter edges. This ensures plain non-SIMD structs/arrays
        //    are never forced into vector registers.
        let place_escapes_by_fact = |place: PlaceId| -> bool {
            place_facts
                .binary_search_by_key(&place, |fact| fact.place)
                .ok()
                .is_some_and(|index| place_facts[index].escapes_address)
        };
        let mut simd_places: Vec<PlaceId> = Vec::new();
        let mut simd_edges: Vec<(PlaceId, PlaceId)> = Vec::new();
        let mut parameter_edges = Vec::new();
        let mut const_u64_values: Vec<(ValueId, u64)> = Vec::new();
        let mut add_u64_ops: Vec<(ValueId, ValueId, ValueId)> = Vec::new();
        let mut element_view_bytes: Vec<(PlaceId, u32)> = Vec::new();
        let mut element_view_offsets: Vec<(PlaceId, u32)> = Vec::new();
        let mut candidate_view_lengths: Vec<(PlaceId, u64)> = Vec::new();
        let mut subslice_parents: Vec<(PlaceId, PlaceId)> = Vec::new();
        let mut subslice_ranges: Vec<(PlaceId, ValueId, ValueId, u64)> = Vec::new();
        // Seed from packed instructions first. Vector-class storage alone
        // also permits register transport, but never requires field-width
        // chunks when a single wider transfer can carry multiple rows.
        for block in &source.blocks {
            for row in block.instructions.iter() {
                if let Some(const_value) = row.imm_u64_nonnegative() {
                    if let Some(def) = row.result {
                        const_u64_values.push((def.value, const_value));
                    }
                    continue;
                }
                match row.op_kind() {
                    legalized_operations::control_flow::slab::NativeOpKind::ExactBinary {
                        operator: legalized_operations::LegalizedExactIntegerOperator::Add,
                        left,
                        right,
                        ..
                    }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingAdd {
                        left,
                        right,
                    } => {
                        if let Some(def) = row.result {
                            add_u64_ops.push((def.value, left, right));
                        }
                        continue;
                    }
                    legalized_operations::control_flow::slab::NativeOpKind::Structural(kind) => {
                match kind {
                    LegalizedScalarInstructionKind::PackedIntegerUnary {
                        result,
                        source: input,
                        ..
                    }
                    | LegalizedScalarInstructionKind::PackedFloatUnary {
                        result,
                        source: input,
                        ..
                    } => {
                        simd_places.push(result.place);
                        simd_places.push(input.place);
                    }
                    LegalizedScalarInstructionKind::PackedIntegerBinary {
                        result,
                        left,
                        right,
                        ..
                    }
                    | LegalizedScalarInstructionKind::PackedFloatBinary {
                        result,
                        left,
                        right,
                        ..
                    } => {
                        simd_places.push(result.place);
                        simd_places.push(left.place);
                        simd_places.push(right.place);
                    }
                    LegalizedScalarInstructionKind::PackedIntegerTernary {
                        result,
                        a,
                        b,
                        c,
                        ..
                    }
                    | LegalizedScalarInstructionKind::PackedFloatTernary {
                        result, a, b, c, ..
                    } => {
                        simd_places.push(result.place);
                        simd_places.push(a.place);
                        simd_places.push(b.place);
                        simd_places.push(c.place);
                    }
                    LegalizedScalarInstructionKind::EstablishRecord {
                        result,
                        fields,
                        shape,
                        ..
                    } if is_vector_byte_size(shape.byte_size)
                        && !fields.is_empty()
                        && fields.len() <= MAX_VECTOR_CHUNKS =>
                    {
                        let all_owned_structural = fields.iter().all(|field_init| {
                            matches!(
                                &field_init.value,
                                RecordFieldValue::Structural(field_argument)
                                    if field_argument.access == StructuralAccess::Owned
                                        && field_argument.path.is_empty()
                            )
                        });
                        if all_owned_structural {
                            for field_init in fields.iter() {
                                if let RecordFieldValue::Structural(field_argument) =
                                    &field_init.value
                                {
                                    simd_edges.push((result.place, field_argument.place));
                                    simd_edges.push((field_argument.place, result.place));
                                }
                            }
                        }
                    }
                    LegalizedScalarInstructionKind::StructuralLeafCopy {
                        result,
                        source: src,
                        byte_offset,
                        shape,
                        indices,
                        path,
                        ..
                    } if is_vector_byte_size(shape.byte_size) => {
                        simd_edges.push((result.place, *src));
                        simd_edges.push((*src, result.place));
                        if *byte_offset == 0
                            && indices.is_empty()
                            && matches!(
                                path,
                                operation_operands::structural_stores::StructuralCopyPath::Ordinary(p)
                                    if p.is_empty()
                            )
                            && place_aliasing::is_view_descriptor(source, result.structural_type)
                        {
                            subslice_parents.push((result.place, *src));
                        }
                    }
                    LegalizedScalarInstructionKind::StoreStructuralField {
                        destination,
                        value,
                        shape,
                        ..
                    } if is_vector_byte_size(shape.byte_size) => {
                        simd_edges.push((destination.place(), *value));
                        simd_edges.push((*value, destination.place()));
                    }
                    LegalizedScalarInstructionKind::EstablishReference { result, .. } => {
                        if let Some(addr) =
                            crate::instruction_selection::selection::reference_input::establishment(
                                source,
                                row.structural(),
                                row.result,
                                row.operation,
                            )
                            && addr.byte_offset.is_multiple_of(16)
                            && addr.indices.is_empty()
                            && addr.pointer_slots.len() <= 1
                        {
                            simd_edges.push((result.place, addr.place));
                            simd_edges.push((addr.place, result.place));
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishElementView {
                        result,
                        destination,
                        source: src,
                        element,
                        region: terminal_psi::ElementViewRegion::WholeCollection,
                        indices,
                        ..
                    } if result.place == *destination
                        && src.access == StructuralAccess::SharedBorrow
                        && indices.is_empty() =>
                    {
                        if let Some((projected_offset, projected_bytes)) =
                            projected_element_view_window(source, src)
                            && projected_offset.is_multiple_of(16)
                            && is_vector_byte_size(projected_bytes)
                        {
                            simd_edges.push((result.place, src.place));
                            simd_edges.push((src.place, result.place));
                            element_view_bytes.push((result.place, projected_bytes));
                            element_view_offsets.push((result.place, projected_offset));
                            if let Ok(elem_shape) = source.geometry().shape(*element)
                                && let Some(stride) = crate::instruction_selection::structural_inputs::structural_reference_input::align(
                                    elem_shape.byte_size,
                                    elem_shape.alignment,
                                )
                                && stride > 0
                                && projected_bytes.is_multiple_of(stride)
                            {
                                candidate_view_lengths.push((
                                    result.place,
                                    u64::from(projected_bytes / stride),
                                ));
                            }
                        }
                    }
                    LegalizedScalarInstructionKind::ElementViewSubslice {
                        result,
                        source: src,
                        indices,
                        start,
                        end,
                        ..
                    } if src.access == StructuralAccess::SharedBorrow
                        && src.path.is_empty()
                        && indices.is_empty() =>
                    {
                        simd_edges.push((result.place, src.place));
                        simd_edges.push((src.place, result.place));
                        subslice_parents.push((result.place, src.place));
                        if let Some(element_stride) =
                            element_view_stride(source, result.structural_type)
                        {
                            subslice_ranges.push((result.place, *start, *end, element_stride));
                        }
                    }
                    LegalizedScalarInstructionKind::ByteSequenceSubslice {
                        result,
                        source: src,
                        indices,
                        start,
                        end,
                        ..
                    } if src.access == StructuralAccess::SharedBorrow
                        && src.path.is_empty()
                        && indices.is_empty() =>
                    {
                        simd_edges.push((result.place, src.place));
                        simd_edges.push((src.place, result.place));
                        subslice_parents.push((result.place, src.place));
                        subslice_ranges.push((result.place, *start, *end, 1));
                    }
                    LegalizedScalarInstructionKind::ElementViewFixedArray {
                        result,
                        source: src,
                        indices,
                        ..
                    } if src.access == StructuralAccess::SharedBorrow
                        && src.path.is_empty()
                        && indices.is_empty() =>
                    {
                        simd_edges.push((result.place, src.place));
                        simd_edges.push((src.place, result.place));
                    }
                    LegalizedScalarInstructionKind::Constant(constant) => {
                        if let Some(def) = row.result {
                            let val = match constant {
                                semantic_vocabulary::IntegerValue::Unsigned(v) => {
                                    u64::try_from(*v).ok()
                                }
                                semantic_vocabulary::IntegerValue::Signed(v) => {
                                    u64::try_from(*v).ok()
                                }
                            };
                            if let Some(v) = val {
                                const_u64_values.push((def.value, v));
                            }
                        }
                    }
                    LegalizedScalarInstructionKind::ExactBinary {
                        operator: legalized_operations::LegalizedExactIntegerOperator::Add,
                        left,
                        right,
                        ..
                    }
                    | LegalizedScalarInstructionKind::WrappingAdd { left, right } => {
                        if let Some(def) = row.result {
                            add_u64_ops.push((def.value, *left, *right));
                        }
                    }
                    LegalizedScalarInstructionKind::StoreStructuralField { .. }
                    | LegalizedScalarInstructionKind::EstablishRecord { .. }
                    | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                    | LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                    | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                    | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                    | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                    | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                    | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                    | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                    | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                    | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                    | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                    | LegalizedScalarInstructionKind::MachineAddress { .. }
                    | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                    | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                    | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                    | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                    | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                    | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                    | LegalizedScalarInstructionKind::FxState { .. }
                    | LegalizedScalarInstructionKind::RegisterAccess { .. }
                    | LegalizedScalarInstructionKind::PortWrite { .. }
                    | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                    | LegalizedScalarInstructionKind::AtomicFence { .. }
                    | LegalizedScalarInstructionKind::SelectMachine { .. }
                    | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                    | LegalizedScalarInstructionKind::AtomicAccess { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                    | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                        ..
                    }
                    | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                    | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                    | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                    | LegalizedScalarInstructionKind::EstablishCase { .. }
                    | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                    | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                    | LegalizedScalarInstructionKind::BorrowAt { .. }
                    | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                    | LegalizedScalarInstructionKind::ReleaseReference { .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                    | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                    | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                    | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                    | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                    | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                    | LegalizedScalarInstructionKind::EstablishElementView { .. }
                    | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                    | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                    | LegalizedScalarInstructionKind::ElementViewRead { .. }
                    | LegalizedScalarInstructionKind::ElementViewLength { .. }
                    | LegalizedScalarInstructionKind::BooleanNot { .. }
                    | LegalizedScalarInstructionKind::IntegerWiden { .. }
                    | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                    | LegalizedScalarInstructionKind::ScalarSelect { .. }
                    | LegalizedScalarInstructionKind::ScalarClassify { .. }
                    | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
                    | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    | LegalizedScalarInstructionKind::Call(..)
                    | LegalizedScalarInstructionKind::BoundarySettlement(..)
                    | LegalizedScalarInstructionKind::NormalizedForeignCall(..)
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingConvert { .. }
                    | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                    | LegalizedScalarInstructionKind::WrappingDivide { .. }
                    | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                    | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactBinary { .. }
                    | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                    | LegalizedScalarInstructionKind::BitwiseOr { .. }
                    | LegalizedScalarInstructionKind::BitwiseXor { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. }
                    | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                    | LegalizedScalarInstructionKind::Compare { .. } => {}
                }
                    }
                    legalized_operations::control_flow::slab::NativeOpKind::Constant(_)
                    | legalized_operations::control_flow::slab::NativeOpKind::Call(_)
                    | legalized_operations::control_flow::slab::NativeOpKind::NormalizedForeignCall(_)
                    | legalized_operations::control_flow::slab::NativeOpKind::BooleanNot { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::BitwiseNot { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingSubtract { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingMultiply { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingShiftLeft { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::WrappingShiftRight { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::BitwiseAnd { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::BitwiseOr { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::BitwiseXor { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::Compare { .. }
                    | legalized_operations::control_flow::slab::NativeOpKind::ExactBinary { .. } => {}
                }
            }
            for succ in terminator_structural_successors(&block.terminator) {
                for binding in &succ.structural_bindings {
                    simd_edges.push((binding.semantic.parameter, binding.semantic.argument.place));
                    simd_edges.push((binding.semantic.argument.place, binding.semantic.parameter));
                    if has_256
                        && binding.indices.is_empty()
                        && binding.semantic.argument.path.is_empty()
                    {
                        parameter_edges
                            .push((binding.semantic.argument.place, binding.semantic.parameter));
                    }
                }
            }
        }
        simd_edges.sort_unstable();
        simd_edges.dedup();
        // Walk each outgoing list once. Mark components reached from packed
        // operations before including places seeded only by their ABI class.
        let mut reached = vec![None; simd_edges.len()];
        let edge_start = |place| simd_edges.partition_point(|&(source, _)| source < place);
        let mut next = 0;
        for from_packed_op in [true, false] {
            if !from_packed_op {
                simd_places.extend(place_facts.iter().filter_map(|fact| {
                    (!fact.escapes_address && fact.reg_class.is_vector()).then_some(fact.place)
                }));
            }
            while next < simd_places.len() {
                let place = simd_places[next];
                next += 1;
                let start = edge_start(place);
                if start == simd_edges.len()
                    || simd_edges[start].0 != place
                    || reached[start].is_some()
                {
                    continue;
                }
                reached[start] = Some(from_packed_op);
                for &(source, neighbor) in &simd_edges[start..] {
                    if source != place {
                        break;
                    }
                    simd_places.push(neighbor);
                }
            }
        }
        if simd_places.is_empty() {
            return Self::all_memory_required(
                place_facts,
                VectorMemoryReason::NotSimdParticipating,
            );
        }
        simd_places.sort_unstable();
        simd_places.dedup();
        let has_packed_use = |place| {
            let start = edge_start(place);
            start < simd_edges.len() && simd_edges[start].0 == place && reached[start] == Some(true)
        };
        let is_simd_place = |place: PlaceId| simd_places.binary_search(&place).is_ok();
        if !subslice_parents.is_empty() && !const_u64_values.is_empty() && !add_u64_ops.is_empty() {
            resolve_slice_bounds(&mut const_u64_values, &add_u64_ops);
        } else {
            const_u64_values.sort_unstable_by_key(|&(value, _)| value);
        }
        let lookup_const_u64 = |value: ValueId| -> Option<u64> {
            const_u64_values
                .binary_search_by_key(&value, |&(v, _)| v)
                .ok()
                .map(|pos| const_u64_values[pos].1)
        };
        let is_zero_value = |value: ValueId| lookup_const_u64(value) == Some(0);
        let mut const_subslice_windows: Vec<(PlaceId, u32, u32, u64)> = Vec::new();
        for &(subslice_place, start_value, end_value, element_stride) in &subslice_ranges {
            if let (Some(start_elem), Some(end_elem)) =
                (lookup_const_u64(start_value), lookup_const_u64(end_value))
                && end_elem > start_elem
                && let Some(offset_u64) = start_elem.checked_mul(element_stride)
                && let Some(bytes_u64) = (end_elem - start_elem).checked_mul(element_stride)
                && let (Ok(slice_offset), Ok(slice_bytes)) =
                    (u32::try_from(offset_u64), u32::try_from(bytes_u64))
                && slice_offset.is_multiple_of(16)
                && is_vector_byte_size(slice_bytes)
            {
                const_subslice_windows.push((
                    subslice_place,
                    slice_offset,
                    slice_bytes,
                    end_elem - start_elem,
                ));
                element_view_bytes.push((subslice_place, slice_bytes));
            }
        }
        const_subslice_windows.sort_unstable_by_key(|&(place, _, _, _)| place);
        const_subslice_windows.dedup_by_key(|entry| entry.0);
        let lookup_const_subslice = |place: PlaceId| -> Option<(u32, u32, u64)> {
            const_subslice_windows
                .binary_search_by_key(&place, |&(candidate, _, _, _)| candidate)
                .ok()
                .map(|pos| {
                    let (_, offset, bytes, len) = const_subslice_windows[pos];
                    (offset, bytes, len)
                })
        };
        element_view_offsets.sort_unstable_by_key(|&(place, _)| place);
        element_view_offsets.dedup_by_key(|entry| entry.0);
        let lookup_element_view_offset = |place: PlaceId| -> u32 {
            element_view_offsets
                .binary_search_by_key(&place, |&(candidate, _)| candidate)
                .ok()
                .map_or(0, |pos| element_view_offsets[pos].1)
        };
        element_view_bytes.sort_unstable_by_key(|&(place, _)| place);
        element_view_bytes.dedup_by_key(|entry| entry.0);
        if !element_view_bytes.is_empty() && !subslice_parents.is_empty() {
            loop {
                let mut added = false;
                for &(child, parent) in &subslice_parents {
                    if element_view_bytes
                        .binary_search_by_key(&child, |&(p, _)| p)
                        .is_err()
                        && let Ok(pos) =
                            element_view_bytes.binary_search_by_key(&parent, |&(p, _)| p)
                    {
                        let bytes = element_view_bytes[pos].1;
                        element_view_bytes.push((child, bytes));
                        element_view_bytes.sort_unstable_by_key(|&(p, _)| p);
                        added = true;
                    }
                }
                if !added {
                    break;
                }
            }
        }
        let lookup_view_bytes = |place: PlaceId| -> Option<u32> {
            element_view_bytes
                .binary_search_by_key(&place, |&(p, _)| p)
                .ok()
                .map(|pos| element_view_bytes[pos].1)
        };

        // 2. Seed candidate vector-SSA places from SIMD-participating definitions.
        let mut candidates: Vec<(PlaceId, VectorSsaSpec, CandidateKind)> = Vec::new();
        let mut rejection_reasons: Vec<(PlaceId, VectorMemoryReason)> = Vec::new();
        let mut record_rejection = |place: PlaceId, reason: VectorMemoryReason| {
            rejection_reasons.push((place, reason));
        };
        let choose_spec = |total_bytes, block_index, prefer_zmm| {
            select_vector_spec(total_bytes, prefer_zmm, |width| {
                block_admits_chunk(block_index, width)
            })
        };

        if let Some(structural) = source.structural.as_ref()
            && let Some(entry_block_index) = source.block_index(source.entry_block)
        {
            for parameter in structural.parameters.iter() {
                let place = parameter.semantic.place;
                if !block_admits_chunk(entry_block_index, 16) {
                    record_rejection(place, VectorMemoryReason::UnsupportedBlockVectorFeature);
                    continue;
                }
                if !is_simd_place(place) {
                    record_rejection(place, VectorMemoryReason::NotSimdParticipating);
                    continue;
                }
                if place_aliasing::is_view_descriptor(source, parameter.semantic.structural_type) {
                    record_rejection(place, VectorMemoryReason::ViewDescriptorBacking);
                    continue;
                }
                if parameter.target.placement.shape.class
                    == calling_conventions::ValueClass::Vector128
                    && let [
                        calling_conventions::ValueLocation::Register {
                            value_byte_offset: 0,
                            byte_size: 16,
                            ..
                        },
                    ] = parameter.target.placement.locations.as_slice()
                {
                    candidates.push((
                        place,
                        VectorSsaSpec {
                            total_bytes: 16,
                            chunk_bytes: 16,
                        },
                        CandidateKind::EntryVector128,
                    ));
                } else {
                    record_rejection(
                        place,
                        VectorMemoryReason::EntryParameterNotVector128Register,
                    );
                }
            }
        }
        for (block_index, block) in source.blocks.iter().enumerate() {
            // Candidate block parameters (non-entry, non-address-joined, non-view-descriptor).
            if block.id != source.entry_block {
                for parameter in block.structural_parameters.iter() {
                    if !is_simd_place(parameter.place) {
                        record_rejection(parameter.place, VectorMemoryReason::NotSimdParticipating);
                        continue;
                    }
                    if crate::instruction_selection::selection::address_join_input::join(
                        source,
                        parameter.place,
                    )
                    .is_some()
                    {
                        record_rejection(
                            parameter.place,
                            VectorMemoryReason::AddressJoinedBlockParameter,
                        );
                        continue;
                    }
                    if place_aliasing::is_view_descriptor(source, parameter.structural_type) {
                        record_rejection(
                            parameter.place,
                            VectorMemoryReason::ViewDescriptorBacking,
                        );
                        continue;
                    }
                    let Some(shape) =
                        crate::instruction_selection::selection::aggregate_result_input::block_parameter_shape(
                            source, parameter,
                        )
                    else {
                        record_rejection(
                            parameter.place,
                            VectorMemoryReason::UnsupportedVectorByteWidth,
                        );
                        continue;
                    };
                    if let Some(spec) = choose_spec(shape.byte_size, block_index, true) {
                        candidates.push((
                            parameter.place,
                            spec,
                            CandidateKind::BlockParameter {
                                block_index,
                                source_block: block.id,
                            },
                        ));
                    } else {
                        record_rejection(
                            parameter.place,
                            if is_vector_byte_size(shape.byte_size) {
                                VectorMemoryReason::UnsupportedBlockVectorFeature
                            } else {
                                VectorMemoryReason::UnsupportedVectorByteWidth
                            },
                        );
                    }
                }
            }

            for row in block.instructions.iter() {
                let Some(kind) = row.structural() else {
                    let output = row
                        .call_ref()
                        .and_then(|call| call.structural_result.as_ref().map(|result| result.place))
                        .or_else(|| {
                            row.foreign_call()?
                                .result
                                .structural_home()
                                .map(|home| home.place())
                        });
                    if let Some(place) = output {
                        record_rejection(place, VectorMemoryReason::NonVectorProducerInstruction);
                    }
                    continue;
                };
                match kind {
                    LegalizedScalarInstructionKind::PackedIntegerUnary { result, .. }
                    | LegalizedScalarInstructionKind::PackedIntegerBinary { result, .. }
                    | LegalizedScalarInstructionKind::PackedIntegerTernary { result, .. }
                    | LegalizedScalarInstructionKind::PackedFloatUnary { result, .. }
                    | LegalizedScalarInstructionKind::PackedFloatBinary { result, .. }
                    | LegalizedScalarInstructionKind::PackedFloatTernary { result, .. } => {
                        if !result.claims.is_empty()
                            || !result.qualification_establishments.is_empty()
                        {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::RestrictedClaimsOrQualifications,
                            );
                            continue;
                        }
                        let Ok(shape) = source.geometry().shape(result.structural_type) else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::UnsupportedVectorByteWidth,
                            );
                            continue;
                        };
                        if !is_vector_byte_size(shape.byte_size) {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::UnsupportedVectorByteWidth,
                            );
                            continue;
                        }
                        if constraints.packed_load_256.is_none()
                            && (matches!(
                                *kind,
                                LegalizedScalarInstructionKind::PackedFloatUnary {
                                    operation: semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToF16x8,
                                    ..
                                }
                            ) || (matches!(
                                *kind,
                                LegalizedScalarInstructionKind::PackedIntegerBinary {
                                    operation: semantic_vocabulary::PackedIntegerBinaryOperation::PermuteVarI32x8,
                                    ..
                                }
                            ) && constraints.for_semantic(MachineSemanticKind::PackedTableLookup2U8x16Reg).is_none())
                             || (matches!(
                                *kind,
                                LegalizedScalarInstructionKind::PackedFloatUnary {
                                    operation: semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8,
                                    ..
                                }
                            ) && constraints
                                .for_semantic(MachineSemanticKind::PackedBroadcastGpr)
                                .is_none()))
                        {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::UnsupportedPackedOperation,
                            );
                            continue;
                        }
                        let planes = if let LegalizedScalarInstructionKind::PackedIntegerUnary {
                            operation,
                            ..
                        } = *kind
                        {
                            deinterleave_spec(
                                operation,
                                shape.byte_size,
                                architecture,
                                proved_block_features[block_index],
                                constraints,
                            )
                            .filter(|_| has_128)
                        } else {
                            None
                        };
                        if !is_int256_op(kind) && !is_f32x8_op(kind) && planes.is_none() {
                            // The generic register path produces one XMM/NEON value.
                            if shape.byte_size != 16
                                || !super::scalars::packed_primitive_map::packed_register_path_supported(
                                    target_env,
                                    proved_block_features[block_index],
                                    kind,
                                )
                            {
                                record_rejection(
                                    result.place,
                                    VectorMemoryReason::UnsupportedPackedOperation,
                                );
                                continue;
                            }
                        }
                        let prefer_zmm = shape.byte_size == 64
                            && packed_op_uses_zmm(kind, block_features[block_index]);
                        let spec = planes
                            .or_else(|| choose_spec(shape.byte_size, block_index, prefer_zmm));
                        if let Some(spec) = spec {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::PackedOp {
                                    def_block: block_index,
                                    def_op: row.operation,
                                },
                            ));
                        } else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::UnsupportedBlockVectorFeature,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishRecord {
                        result,
                        fields,
                        shape,
                        ..
                    } if is_simd_place(result.place)
                        && is_vector_byte_size(shape.byte_size)
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && publication
                            .and_then(|pub_fn| pub_fn.byte_literal(row.operation))
                            .is_none()
                        && !place_aliasing
                            .is_direct_zero_store_establish(row.operation, result.place)
                        && !place_aliasing.is_deferred_establish(row.operation, result.place)
                        && !place_aliasing::is_view_descriptor(source, result.structural_type) =>
                    {
                        // Preserve the rows of a SIMD record even on a target
                        // that could join two of them in a wider register.
                        let record_spec = if fields.len() > 1 {
                            vector_record_spec(shape.byte_size, fields.len(), |width| {
                                block_admits_chunk(block_index, width)
                            })
                        } else {
                            choose_spec(shape.byte_size, block_index, true)
                        };
                        if let Some(spec) = record_spec {
                            if let Some(record_fields) =
                                crate::instruction_selection::selection::record_input::fields(
                                    source,
                                    row.structural(),
                                    row.result,
                                )
                                && let [(offset, field_shape, _)] = record_fields.as_slice()
                                && *offset == 0
                                && field_shape.byte_size == shape.byte_size
                                && let [init] = fields.as_ref()
                                && let RecordFieldValue::Structural(arg) = &init.value
                                && arg.access == StructuralAccess::Owned
                                && arg.path.is_empty()
                            {
                                candidates.push((
                                    result.place,
                                    spec,
                                    CandidateKind::WrapperRecord {
                                        def_block: block_index,
                                        def_op: row.operation,
                                        source_place: arg.place,
                                    },
                                ));
                            } else if let Some(field_sources) =
                                vector_record_sources(source, row, spec)
                            {
                                candidates.push((
                                    result.place,
                                    spec,
                                    CandidateKind::MultiFieldVectorRecord {
                                        def_block: block_index,
                                        def_op: row.operation,
                                        field_count: field_sources.len() as u8,
                                        field_sources,
                                    },
                                ));
                            } else {
                                record_rejection(
                                    result.place,
                                    VectorMemoryReason::NonVectorProducerInstruction,
                                );
                            }
                        } else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::UnsupportedBlockVectorFeature,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishRecord { result, .. } => {
                        let reason = if !is_simd_place(result.place) {
                            VectorMemoryReason::NotSimdParticipating
                        } else if !result.claims.is_empty()
                            || !result.qualification_establishments.is_empty()
                        {
                            VectorMemoryReason::RestrictedClaimsOrQualifications
                        } else if publication
                            .and_then(|pub_fn| pub_fn.byte_literal(row.operation))
                            .is_some()
                        {
                            VectorMemoryReason::ByteLiteralOrAliasedByteSlice
                        } else if place_aliasing
                            .is_direct_zero_store_establish(row.operation, result.place)
                            || place_aliasing.is_deferred_establish(row.operation, result.place)
                        {
                            VectorMemoryReason::DeferredOrDirectZeroStoreElided
                        } else if place_aliasing::is_view_descriptor(source, result.structural_type)
                        {
                            VectorMemoryReason::ViewDescriptorBacking
                        } else {
                            VectorMemoryReason::UnsupportedVectorByteWidth
                        };
                        record_rejection(result.place, reason);
                    }
                    LegalizedScalarInstructionKind::StructuralLeafCopy {
                        result,
                        source: src_place,
                        byte_offset,
                        shape,
                        indices,
                        path,
                        ..
                    } if is_simd_place(result.place)
                        && is_vector_byte_size(shape.byte_size)
                        && (!indices.is_empty()
                            || (*byte_offset != 0 && !ordinary_vector_leaf_copy_path(path)))
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && !place_aliasing::is_view_descriptor(source, result.structural_type)
                        && !place_aliasing.is_fragment_eligible(*src_place) =>
                    {
                        let source_is_small_owned_parameter =
                            crate::instruction_selection::selection::arrival_parameter_input::parameter(
                                source,
                                *src_place,
                            )
                            .is_some_and(|parameter| {
                                parameter.access == StructuralAccess::Owned
                                    && source
                                        .geometry()
                                        .shape(parameter.structural_type)
                                        .is_ok_and(|param_shape| param_shape.byte_size <= 16)
                            });
                        if !source_is_small_owned_parameter
                            && let operation_operands::structural_stores::StructuralCopyPath::Ordinary(
                                segments,
                            ) = path
                            && !segments.is_empty()
                            && let Some(root_type) =
                                crate::instruction_selection::selection::reference_input::root_type(
                                    source,
                                    *src_place,
                                )
                            && let Some(geometry) =
                                crate::instruction_selection::structural_inputs::structural_reference_input::leaf_copy_geometry(
                                    root_type,
                                    crate::instruction_selection::selection::arrival_parameter_input::parameter(
                                        source,
                                        *src_place,
                                    ),
                                    segments,
                                    result.structural_type,
                                    source.geometry(),
                                )
                            && geometry.readable
                            && geometry.byte_offset == *byte_offset
                            && !geometry
                                .pointer_slots
                                .iter()
                                .any(|slot| slot.scalar_descriptor)
                            && crate::instruction_selection::structural_inputs::runtime_indices_match(
                                indices,
                                &geometry.elements,
                            )
                            && let Some(spec) = choose_spec(shape.byte_size, block_index, true)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::MemoryLeafLoad {
                                    def_block: block_index,
                                    def_op: row.operation,
                                    source_place: *src_place,
                                },
                            ));
                        } else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::NonVectorProducerInstruction,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::StructuralLeafCopy {
                        result,
                        source: src_place,
                        byte_offset,
                        shape,
                        indices,
                        path,
                        ..
                    } if is_simd_place(result.place)
                        && is_vector_byte_size(shape.byte_size)
                        && indices.is_empty()
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty() =>
                    {
                        if place_aliasing::is_view_descriptor(source, result.structural_type) {
                            if *byte_offset == 0
                                && matches!(
                                    path,
                                    operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments)
                                        if segments.is_empty()
                                )
                                && let Some(view_bytes) = lookup_view_bytes(result.place)
                                && let Some(spec) = choose_spec(view_bytes, block_index, true)
                            {
                                if let Some(&(_, parent_len)) = candidate_view_lengths
                                    .iter()
                                    .find(|&&(candidate_place, _)| candidate_place == *src_place)
                                {
                                    candidate_view_lengths.push((result.place, parent_len));
                                }
                                candidates.push((
                                    result.place,
                                    spec,
                                    CandidateKind::SharedRefAlias {
                                        def_block: block_index,
                                        def_op: row.operation,
                                        source_place: *src_place,
                                        byte_offset: 0,
                                    },
                                ));
                            } else {
                                record_rejection(
                                    result.place,
                                    VectorMemoryReason::ViewDescriptorBacking,
                                );
                            }
                        } else if ordinary_vector_leaf_copy_path(path)
                            && let Some(spec) = choose_spec(shape.byte_size, block_index, true)
                            && (*byte_offset).is_multiple_of(spec.chunk_bytes)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::LeafCopy {
                                    def_block: block_index,
                                    def_op: row.operation,
                                    source_place: *src_place,
                                    byte_offset: *byte_offset,
                                },
                            ));
                        } else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::NonVectorProducerInstruction,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::StructuralLeafCopy { result, .. } => {
                        let reason = if !is_simd_place(result.place) {
                            VectorMemoryReason::NotSimdParticipating
                        } else if !result.claims.is_empty()
                            || !result.qualification_establishments.is_empty()
                        {
                            VectorMemoryReason::RestrictedClaimsOrQualifications
                        } else {
                            VectorMemoryReason::NonVectorProducerInstruction
                        };
                        record_rejection(result.place, reason);
                    }
                    LegalizedScalarInstructionKind::EstablishScalarArray { result, .. } => {
                        if let Some((established, storage, elements)) =
                            crate::instruction_selection::selection::scalar_array_input::storage(
                                source,
                                row.structural(),
                                row.result,
                            )
                            && is_simd_place(established.place)
                            && established.claims.is_empty()
                            && established.qualification_establishments.is_empty()
                            && publication
                                .and_then(|pub_fn| pub_fn.byte_literal(row.operation))
                                .is_none()
                            && byte_slice_aliases.alias(row.operation).is_none()
                        {
                            let shape = storage.shape();
                            if is_vector_byte_size(shape.byte_size)
                                && elements.len() >= 2
                                && elements.iter().all(|&element| element == elements[0])
                                && let Some((0, lane_width)) = storage.element_offset(0)
                                && matches!(lane_width, 1 | 2 | 4 | 8)
                                && u32::try_from(elements.len())
                                    .ok()
                                    .and_then(|count| count.checked_mul(u32::from(lane_width)))
                                    == Some(shape.byte_size)
                                && (0..elements.len()).all(|ordinal| {
                                    storage.element_offset(ordinal)
                                        == Some((
                                            (ordinal as u32) * u32::from(lane_width),
                                            lane_width,
                                        ))
                                })
                                && let Some(spec) = choose_spec(shape.byte_size, block_index, true)
                                && supports_broadcast_gpr(
                                    spec.chunk_bytes,
                                    lane_width,
                                    block_features[block_index],
                                    constraints,
                                )
                            {
                                candidates.push((
                                    established.place,
                                    spec,
                                    CandidateKind::HomogeneousSplat {
                                        def_block: block_index,
                                        def_op: row.operation,
                                        lane_bytes: lane_width,
                                    },
                                ));
                            } else if elements.len() == (shape.byte_size / 8) as usize
                                && let Some((_, 8)) = storage.element_offset(0)
                                && let Some(spec) = choose_spec(shape.byte_size, block_index, true)
                                && spec.chunk_bytes == 16
                                && constraints.packed_from_gpr64_pair.is_some()
                            {
                                candidates.push((
                                    established.place,
                                    spec,
                                    CandidateKind::Gpr64Pair {
                                        def_block: block_index,
                                        def_op: row.operation,
                                    },
                                ));
                            } else {
                                record_rejection(
                                    result.place,
                                    VectorMemoryReason::NonVectorProducerInstruction,
                                );
                            }
                        } else {
                            let reason = if !is_simd_place(result.place) {
                                VectorMemoryReason::NotSimdParticipating
                            } else if publication
                                .and_then(|pub_fn| pub_fn.byte_literal(row.operation))
                                .is_some()
                                || byte_slice_aliases.alias(row.operation).is_some()
                            {
                                VectorMemoryReason::ByteLiteralOrAliasedByteSlice
                            } else if !result.claims.is_empty()
                                || !result.qualification_establishments.is_empty()
                            {
                                VectorMemoryReason::RestrictedClaimsOrQualifications
                            } else {
                                VectorMemoryReason::NonVectorProducerInstruction
                            };
                            record_rejection(result.place, reason);
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishStructuralLocal {
                        result: established,
                        shape,
                    } if is_simd_place(established.place)
                        && is_vector_byte_size(shape.byte_size)
                        && established.claims.is_empty()
                        && established.qualification_establishments.is_empty() =>
                    {
                        if let Some((establish_op, _, deferred_src)) =
                            place_aliasing.deferred_source_of(established.place)
                            && establish_op == row.operation
                            && let Some(spec) = choose_spec(shape.byte_size, block_index, true)
                        {
                            candidates.push((
                                established.place,
                                spec,
                                CandidateKind::DeferredLocal {
                                    def_block: block_index,
                                    source_place: deferred_src,
                                },
                            ));
                        } else {
                            record_rejection(
                                established.place,
                                VectorMemoryReason::DeferredOrDirectZeroStoreElided,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishStructuralLocal { result, .. } => {
                        record_rejection(
                            result.place,
                            if !is_simd_place(result.place) {
                                VectorMemoryReason::NotSimdParticipating
                            } else {
                                VectorMemoryReason::NonVectorProducerInstruction
                            },
                        );
                    }
                    LegalizedScalarInstructionKind::EstablishZeroedStructural {
                        result, ..
                    } => {
                        if let Some((established, shape)) =
                            crate::instruction_selection::selection::zeroed_structural_input::home(
                                source,
                                row.structural(),
                                row.result,
                            )
                            && is_simd_place(established.place)
                            && is_vector_byte_size(shape.byte_size)
                            && established.claims.is_empty()
                            && established.qualification_establishments.is_empty()
                        {
                            if let Some((establish_op, _, deferred_src)) =
                                place_aliasing.deferred_source_of(established.place)
                                && establish_op == row.operation
                            {
                                if let Some(spec) = choose_spec(shape.byte_size, block_index, true)
                                {
                                    candidates.push((
                                        established.place,
                                        spec,
                                        CandidateKind::DeferredLocal {
                                            def_block: block_index,
                                            source_place: deferred_src,
                                        },
                                    ));
                                } else {
                                    record_rejection(
                                        established.place,
                                        VectorMemoryReason::UnsupportedBlockVectorFeature,
                                    );
                                }
                            } else if !place_aliasing
                                .is_direct_zero_store_establish(row.operation, established.place)
                                && let Some(spec) = choose_spec(shape.byte_size, block_index, true)
                                && supports_materialize_zero(spec.chunk_bytes, constraints)
                            {
                                candidates.push((
                                    established.place,
                                    spec,
                                    CandidateKind::ZeroedVector {
                                        def_block: block_index,
                                        def_op: row.operation,
                                    },
                                ));
                            } else {
                                record_rejection(
                                    established.place,
                                    VectorMemoryReason::DeferredOrDirectZeroStoreElided,
                                );
                            }
                        } else {
                            record_rejection(
                                result.place,
                                if !is_simd_place(result.place) {
                                    VectorMemoryReason::NotSimdParticipating
                                } else {
                                    VectorMemoryReason::NonVectorProducerInstruction
                                },
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishReference {
                        result,
                        source: ref_source,
                        ..
                    } if is_simd_place(result.place)
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty() =>
                    {
                        let path_admits_vector_ref =
                            ref_source.path.iter().all(|segment| {
                                matches!(segment, terminal_psi::StructuralPathSegment::Field(_))
                            }) || (matches!(
                                ref_source.path.first(),
                                Some(terminal_psi::StructuralPathSegment::Referent)
                            ) && ref_source.path[1..].iter().all(|segment| {
                                matches!(segment, terminal_psi::StructuralPathSegment::Field(_))
                            }));
                        if path_admits_vector_ref
                            && let Some(addr) =
                                crate::instruction_selection::selection::reference_input::establishment(source, row.structural(), row.result, row.operation)
                            && addr.indices.is_empty()
                            && addr.pointer_slots.len() <= 1
                            && addr.storage.is_none()
                            && !addr.load_pointer
                            && !addr.load_codec
                            && addr.codec.is_none()
                            && let Ok(ref_decl) =
                                source.geometry().declaration(result.structural_type)
                            && let terminal_psi::StructuralTypeShape::Reference {
                                referent,
                                access: StructuralAccess::SharedBorrow,
                                ..
                            } = ref_decl.shape
                            && let Ok(ref_shape) = source.geometry().shape(referent)
                            && is_vector_byte_size(ref_shape.byte_size)
                            && let Some(spec) = choose_spec(ref_shape.byte_size, block_index, true)
                            && addr.byte_offset.is_multiple_of(spec.chunk_bytes)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: block_index,
                                    def_op: row.operation,
                                    source_place: addr.place,
                                    byte_offset: addr.byte_offset,
                                },
                            ));
                        } else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::NonVectorProducerInstruction,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishReference { result, .. } => {
                        record_rejection(result.place, VectorMemoryReason::NotSimdParticipating);
                    }
                    LegalizedScalarInstructionKind::EstablishElementView {
                        result,
                        destination,
                        source: src,
                        region: terminal_psi::ElementViewRegion::WholeCollection,
                        indices,
                        ..
                    } if is_simd_place(result.place)
                        && result.place == *destination
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && result.qualifications.is_empty()
                        && src.access == StructuralAccess::SharedBorrow
                        && indices.is_empty() =>
                    {
                        let view_offset = lookup_element_view_offset(result.place);
                        if let Some(view_bytes) = lookup_view_bytes(result.place)
                            && let Some(spec) = choose_spec(view_bytes, block_index, true)
                            && view_offset.is_multiple_of(spec.chunk_bytes)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: block_index,
                                    def_op: row.operation,
                                    source_place: src.place,
                                    byte_offset: view_offset,
                                },
                            ));
                        } else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::ViewDescriptorBacking,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishElementView { result, .. } => {
                        record_rejection(result.place, VectorMemoryReason::ViewDescriptorBacking);
                    }
                    LegalizedScalarInstructionKind::ElementViewSubslice {
                        result,
                        source: src,
                        indices,
                        start,
                        end,
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceSubslice {
                        result,
                        source: src,
                        indices,
                        start,
                        end,
                        ..
                    } if is_simd_place(result.place)
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && result.qualifications.is_empty()
                        && src.access == StructuralAccess::SharedBorrow
                        && src.path.is_empty()
                        && indices.is_empty() =>
                    {
                        if let Some((slice_offset, slice_bytes, slice_len)) =
                            lookup_const_subslice(result.place)
                            && let Some(spec) = choose_spec(slice_bytes, block_index, true)
                            && slice_offset.is_multiple_of(spec.chunk_bytes)
                        {
                            candidate_view_lengths.push((result.place, slice_len));
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: block_index,
                                    def_op: row.operation,
                                    source_place: src.place,
                                    byte_offset: slice_offset,
                                },
                            ));
                        } else if is_zero_value(*start)
                            && let Some(view_bytes) = lookup_view_bytes(result.place)
                            && let Some(spec) = choose_spec(view_bytes, block_index, true)
                        {
                            if let Some(end_len) = lookup_const_u64(*end) {
                                candidate_view_lengths.push((result.place, end_len));
                            }
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: block_index,
                                    def_op: row.operation,
                                    source_place: src.place,
                                    byte_offset: 0,
                                },
                            ));
                        } else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::ViewDescriptorBacking,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::ElementViewSubslice { result, .. }
                    | LegalizedScalarInstructionKind::ByteSequenceSubslice { result, .. } => {
                        record_rejection(result.place, VectorMemoryReason::ViewDescriptorBacking);
                    }
                    LegalizedScalarInstructionKind::ElementViewFixedArray {
                        result,
                        source: src,
                        indices,
                        ..
                    } if is_simd_place(result.place)
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && result.qualifications.is_empty()
                        && src.access == StructuralAccess::SharedBorrow
                        && src.path.is_empty()
                        && indices.is_empty() =>
                    {
                        if let Ok(decl) = source.geometry().declaration(result.structural_type)
                            && let terminal_psi::StructuralTypeShape::Reference {
                                referent,
                                access: StructuralAccess::SharedBorrow,
                                ..
                            } = decl.shape
                            && let Ok(ref_shape) = source.geometry().shape(referent)
                            && is_vector_byte_size(ref_shape.byte_size)
                            && let Some(spec) = choose_spec(ref_shape.byte_size, block_index, true)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: block_index,
                                    def_op: row.operation,
                                    source_place: src.place,
                                    byte_offset: 0,
                                },
                            ));
                        } else {
                            record_rejection(
                                result.place,
                                VectorMemoryReason::ViewDescriptorBacking,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::ElementViewFixedArray { result, .. } => {
                        record_rejection(result.place, VectorMemoryReason::ViewDescriptorBacking);
                    }
                    LegalizedScalarInstructionKind::EstablishStructuralArray { result, .. }
                    | LegalizedScalarInstructionKind::EstablishCase { result, .. }
                    | LegalizedScalarInstructionKind::EstablishAccessReference { result, .. }
                    | LegalizedScalarInstructionKind::BorrowAt { result, .. }
                    | LegalizedScalarInstructionKind::UpgradeMutability { result, .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { result, .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                        result,
                        ..
                    }
                    | LegalizedScalarInstructionKind::EstablishActivationClaim { result, .. }
                    | LegalizedScalarInstructionKind::SplitActivationClaim { result, .. }
                    | LegalizedScalarInstructionKind::MergeActivationClaim { result, .. }
                    | LegalizedScalarInstructionKind::CoreResidentStore { result, .. }
                    | LegalizedScalarInstructionKind::CoreResidentLoad { result, .. }
                    | LegalizedScalarInstructionKind::CoreResidentProject { result, .. }
                    | LegalizedScalarInstructionKind::EstablishNativeCodeLayout {
                        result, ..
                    }
                    | LegalizedScalarInstructionKind::AccessLifecycle { result, .. }
                    | LegalizedScalarInstructionKind::IeeeFloatClassify { result, .. } => {
                        record_rejection(
                            result.place,
                            VectorMemoryReason::NonVectorProducerInstruction,
                        );
                    }
                    LegalizedScalarInstructionKind::StaticInterrupt { result, .. } => {
                        if let Some(result_place) = result {
                            record_rejection(
                                result_place.place,
                                VectorMemoryReason::NonVectorProducerInstruction,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::AtomicAccess { outcome, .. } => {
                        if let Some((outcome_result, _)) = outcome {
                            record_rejection(
                                outcome_result.place,
                                VectorMemoryReason::NonVectorProducerInstruction,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::AccessorScalarAccess { transfer, .. } => {
                        if let target_vocabulary::storage::AccessorTransfer::Structural {
                            displaced: Some(displaced_result),
                            ..
                        } = transfer
                        {
                            record_rejection(
                                displaced_result.place,
                                VectorMemoryReason::NonVectorProducerInstruction,
                            );
                        }
                    }
                    LegalizedScalarInstructionKind::Call(_)
                    | LegalizedScalarInstructionKind::NormalizedForeignCall(_) => {
                        unreachable!("calls use separate columns")
                    }
                    LegalizedScalarInstructionKind::EstablishTrivialAffineLocal {
                        place, ..
                    } => {
                        record_rejection(
                            place.id,
                            VectorMemoryReason::NonVectorProducerInstruction,
                        );
                    }
                    LegalizedScalarInstructionKind::EstablishByteSequenceLiteral {
                        destination,
                        ..
                    } => {
                        record_rejection(
                            destination.id,
                            VectorMemoryReason::ByteLiteralOrAliasedByteSlice,
                        );
                    }
                    LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                    | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                    | LegalizedScalarInstructionKind::MachineAddress { .. }
                    | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                    | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                    | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                    | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                    | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                    | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                    | LegalizedScalarInstructionKind::FxState { .. }
                    | LegalizedScalarInstructionKind::RegisterAccess { .. }
                    | LegalizedScalarInstructionKind::PortWrite { .. }
                    | LegalizedScalarInstructionKind::AtomicFence { .. }
                    | LegalizedScalarInstructionKind::SelectMachine { .. }
                    | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                    | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                    | LegalizedScalarInstructionKind::ReleaseReference { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                    | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                    | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                    | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                    | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                    | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                    | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                    | LegalizedScalarInstructionKind::ElementViewRead { .. }
                    | LegalizedScalarInstructionKind::ElementViewLength { .. }
                    | LegalizedScalarInstructionKind::Constant(_)
                    | LegalizedScalarInstructionKind::BooleanNot { .. }
                    | LegalizedScalarInstructionKind::IntegerWiden { .. }
                    | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                    | LegalizedScalarInstructionKind::ScalarSelect { .. }
                    | LegalizedScalarInstructionKind::ScalarClassify { .. }
                    | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
                    | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    | LegalizedScalarInstructionKind::BoundarySettlement(_)
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingConvert { .. }
                    | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                    | LegalizedScalarInstructionKind::WrappingDivide { .. }
                    | LegalizedScalarInstructionKind::WrappingAdd { .. }
                    | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                    | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactBinary { .. }
                    | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                    | LegalizedScalarInstructionKind::BitwiseOr { .. }
                    | LegalizedScalarInstructionKind::BitwiseXor { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. }
                    | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                    | LegalizedScalarInstructionKind::Compare { .. } => {}
                }
            }
        }

        candidates.retain(|&(place, spec, ref kind)| {
            if place_escapes_by_fact(place) {
                record_rejection(place, VectorMemoryReason::AddressEscaped);
                return false;
            }
            // A copy-only aggregate can move two rows at a time through the
            // ordinary wide copy path. Keeping each row live independently
            // across the copy increases register pressure for no SIMD user.
            if spec.chunk_count() > 1
                && let CandidateKind::MultiFieldVectorRecord { def_block, .. }
                | CandidateKind::WrapperRecord { def_block, .. }
                | CandidateKind::LeafCopy { def_block, .. }
                | CandidateKind::MemoryLeafLoad { def_block, .. } = kind
                && block_admits_chunk(*def_block, spec.chunk_bytes * 2)
                && !has_packed_use(place)
            {
                record_rejection(place, VectorMemoryReason::NotSimdParticipating);
                return false;
            }
            true
        });
        if candidates.is_empty() {
            rejection_reasons.sort_unstable_by_key(|&(place, _)| place);
            rejection_reasons.dedup_by_key(|entry| entry.0);
            let mut decisions: Vec<(PlaceId, VectorResidencyDecision)> = place_facts
                .iter()
                .filter(|fact| !fact.escapes_address && fact.reg_class.is_vector())
                .map(|fact| {
                    let reason = rejection_reasons
                        .binary_search_by_key(&fact.place, |&(place, _)| place)
                        .ok()
                        .map_or(VectorMemoryReason::NonVectorProducerInstruction, |index| {
                            rejection_reasons[index].1
                        });
                    (fact.place, VectorResidencyDecision::MemoryRequired(reason))
                })
                .collect();
            decisions.sort_unstable_by_key(|&(place, _)| place);
            decisions.dedup_by_key(|entry| entry.0);
            return Self {
                places: Vec::new(),
                block_parameters: Vec::new(),
                view_lengths: std::sync::Arc::from([]),
                decisions: std::sync::Arc::from(decisions),
            };
        }
        candidates.sort_unstable_by_key(|&(place, _, _)| place);
        // Fail closed if any PlaceId has duplicate candidate definitions.
        let mut deduped: Vec<(PlaceId, VectorSsaSpec, CandidateKind)> =
            Vec::with_capacity(candidates.len());
        let mut candidate_index = 0usize;
        while candidate_index < candidates.len() {
            let place = candidates[candidate_index].0;
            let mut group_end = candidate_index + 1;
            while group_end < candidates.len() && candidates[group_end].0 == place {
                group_end += 1;
            }
            if group_end == candidate_index + 1 {
                deduped.push(candidates[candidate_index].clone());
            } else {
                record_rejection(place, VectorMemoryReason::DuplicateCandidateDefinition);
            }
            candidate_index = group_end;
        }
        if has_256 {
            parameter_edges.sort_unstable();
            propagate_row_widths(
                &mut deduped,
                &simd_edges,
                &parameter_edges,
                block_admits_chunk,
            );
        }
        let mut candidate_reasons: Vec<Option<VectorMemoryReason>> = vec![None; deduped.len()];

        let lookup_active = |candidate_reasons: &[Option<VectorMemoryReason>],
                             place: PlaceId|
         -> Option<(usize, VectorSsaSpec, CandidateKind)> {
            let pos = deduped
                .binary_search_by_key(&place, |&(candidate_place, _, _)| candidate_place)
                .ok()?;
            candidate_reasons[pos]
                .is_none()
                .then(|| (pos, deduped[pos].1, deduped[pos].2.clone()))
        };

        candidate_view_lengths.sort_unstable_by_key(|&(place, _)| place);
        candidate_view_lengths.dedup_by_key(|entry| entry.0);
        let has_view_length = |place: PlaceId| {
            candidate_view_lengths
                .binary_search_by_key(&place, |&(candidate_place, _)| candidate_place)
                .is_ok()
        };

        // 3. Fixed-point fail-closed pruning of candidates against every mention,
        //    incoming edge, and feature availability requirement.
        loop {
            let mut changed = false;
            for entry_index in 0..deduped.len() {
                if candidate_reasons[entry_index].is_some() {
                    continue;
                }
                let (place, spec, ref kind) = deduped[entry_index];
                let mut reject_reason: Option<VectorMemoryReason> = None;

                // Source-dependent aliases must match an active source with a compatible spec.
                match *kind {
                    CandidateKind::DeferredLocal { source_place, .. } => {
                        if !lookup_active(&candidate_reasons, source_place)
                            .is_some_and(|(_, src_spec, _)| src_spec == spec)
                        {
                            reject_reason = Some(VectorMemoryReason::IncompatibleSourceSpec);
                        }
                    }
                    CandidateKind::SharedRefAlias {
                        source_place,
                        byte_offset,
                        ..
                    } => {
                        if !lookup_active(&candidate_reasons, source_place).is_some_and(
                            |(_, src_spec, _)| vector_slice_compatible(src_spec, spec, byte_offset),
                        ) {
                            reject_reason = Some(VectorMemoryReason::IncompatibleSourceSpec);
                        }
                    }
                    CandidateKind::WrapperRecord { source_place, .. } => {
                        // If source is ALSO active, require matching spec so forwarding is exact.
                        if let Some((_, src_spec, _)) =
                            lookup_active(&candidate_reasons, source_place)
                            && src_spec != spec
                        {
                            reject_reason = Some(VectorMemoryReason::IncompatibleSourceSpec);
                        }
                    }
                    CandidateKind::MultiFieldVectorRecord {
                        field_count,
                        ref field_sources,
                        ..
                    } => {
                        for &field_source in &field_sources[..usize::from(field_count)] {
                            if let Some((_, src_spec, _)) =
                                lookup_active(&candidate_reasons, field_source)
                            {
                                if src_spec.total_bytes != spec.chunk_bytes
                                    || src_spec.chunk_bytes != spec.chunk_bytes
                                {
                                    reject_reason =
                                        Some(VectorMemoryReason::IncompatibleSourceSpec);
                                    break;
                                }
                            } else if place_aliasing.is_fragment_eligible(field_source) {
                                reject_reason = Some(VectorMemoryReason::FragmentScalarizedSource);
                                break;
                            }
                        }
                    }
                    CandidateKind::LeafCopy {
                        source_place,
                        byte_offset,
                        ..
                    } => {
                        if let Some((_, src_spec, _)) =
                            lookup_active(&candidate_reasons, source_place)
                        {
                            if !vector_slice_compatible(src_spec, spec, byte_offset) {
                                reject_reason = Some(VectorMemoryReason::IncompatibleSourceSpec);
                            }
                        } else if byte_offset != 0
                            && place_aliasing.is_fragment_eligible(source_place)
                        {
                            reject_reason = Some(VectorMemoryReason::FragmentScalarizedSource);
                        }
                    }
                    CandidateKind::MemoryLeafLoad { source_place, .. } => {
                        // Indexed or offset memory loads must read from a memory-backed source place.
                        if lookup_active(&candidate_reasons, source_place).is_some() {
                            reject_reason = Some(VectorMemoryReason::MemoryBackedSourceRequired);
                        }
                    }
                    CandidateKind::PackedOp { .. }
                    | CandidateKind::HomogeneousSplat { .. }
                    | CandidateKind::Gpr64Pair { .. }
                    | CandidateKind::ZeroedVector { .. }
                    | CandidateKind::BlockParameter { .. }
                    | CandidateKind::EntryVector128 => {}
                }

                // For BlockParameter, verify every incoming edge can supply the vector chunks.
                if reject_reason.is_none()
                    && let CandidateKind::BlockParameter { source_block, .. } = *kind
                {
                    let mut incoming_count = 0usize;
                    for (pred_index, pred_block) in source.blocks.iter().enumerate() {
                        for succ in terminator_structural_successors(&pred_block.terminator) {
                            if succ.target != source_block {
                                continue;
                            }
                            incoming_count += 1;
                            if !block_admits_chunk(pred_index, spec.chunk_bytes) {
                                reject_reason =
                                    Some(VectorMemoryReason::UnsupportedBlockVectorFeature);
                                break;
                            }
                            let Some(binding) = succ
                                .structural_bindings
                                .iter()
                                .find(|binding| binding.semantic.parameter == place)
                            else {
                                reject_reason =
                                    Some(VectorMemoryReason::UnsupportedIncomingBlockEdge);
                                break;
                            };
                            if !binding.indices.is_empty() {
                                reject_reason =
                                    Some(VectorMemoryReason::UnsupportedIncomingBlockEdge);
                                break;
                            }
                            if let Some((_, arg_spec, _)) =
                                lookup_active(&candidate_reasons, binding.semantic.argument.place)
                            {
                                if arg_spec != spec || !binding.semantic.argument.path.is_empty() {
                                    reject_reason =
                                        Some(VectorMemoryReason::IncompatibleSourceSpec);
                                    break;
                                }
                            } else {
                                // Memory-backed incoming argument: ensure readable offset-0 full projection.
                                if !argument_projects_whole_zero(
                                    source,
                                    &binding.semantic.argument,
                                    spec.total_bytes,
                                ) {
                                    reject_reason =
                                        Some(VectorMemoryReason::UnsupportedIncomingBlockEdge);
                                    break;
                                }
                            }
                        }
                        if reject_reason.is_some() {
                            break;
                        }
                    }
                    if incoming_count == 0 {
                        reject_reason = Some(VectorMemoryReason::UnsupportedIncomingBlockEdge);
                    }
                }

                // Verify every mention of `place` across the entire function.
                if reject_reason.is_none() {
                    let mut staged_reads_per_chunk = [0u32; MAX_VECTOR_CHUNKS];
                    for &(_, block_u32, inst_u32) in place_aliasing.mentions_of(place) {
                        let block_index = block_u32 as usize;
                        if !block_admits_chunk(block_index, spec.chunk_bytes) {
                            reject_reason = Some(VectorMemoryReason::UnsupportedBlockVectorFeature);
                            break;
                        }
                        let place_target = VectorPlaceTarget {
                            source,
                            target_env,
                            place,
                            spec,
                            constraints,
                        };
                        if inst_u32 == place_aliasing::TERMINATOR_MENTION_SITE {
                            if let Err(reason) = terminator_admits_vector_place(
                                place_target,
                                &source.blocks[block_index].terminator,
                                block_features[block_index],
                                |other_place| {
                                    lookup_active(&candidate_reasons, other_place)
                                        .map(|(_, other_spec, other_kind)| (other_spec, other_kind))
                                },
                            ) {
                                reject_reason = Some(reason);
                                break;
                            }
                            continue;
                        }
                        let instruction = source.blocks[block_index]
                            .instructions
                            .at(inst_u32 as usize);
                        if is_defining_mention(
                            kind.clone(),
                            instruction.operation,
                            place,
                            place_aliasing,
                        ) {
                            continue;
                        }
                        if let Err(reason) = instruction_admits_vector_place(
                            place_target,
                            instruction,
                            BlockVectorFeatures {
                                chunk: block_features[block_index],
                                proved: proved_block_features[block_index],
                            },
                            place_aliasing,
                            &has_view_length,
                            |other_place| {
                                lookup_active(&candidate_reasons, other_place)
                                    .map(|(_, other_spec, other_kind)| (other_spec, other_kind))
                            },
                        ) && !(reason == VectorMemoryReason::UnsupportedPackedOperation
                            && instruction.structural().is_some_and(|kind| {
                                admits_wide_vector_operand(
                                    source,
                                    kind,
                                    place,
                                    spec,
                                    block_features[block_index],
                                    constraints,
                                )
                            }))
                        {
                            reject_reason = Some(reason);
                            break;
                        }
                        // Loop-carried block parameters stay in vector registers so
                        // post-loop scalar lane extraction does not spill the loop body.
                        if !matches!(kind, CandidateKind::BlockParameter { .. })
                            && let Some(chunk_index) = staged_scalar_lane_read_chunk(
                                source,
                                target_env,
                                instruction,
                                place,
                                spec,
                                constraints,
                            )
                        {
                            staged_reads_per_chunk[chunk_index] =
                                staged_reads_per_chunk[chunk_index].saturating_add(1);
                            if staged_reads_per_chunk[chunk_index] > 1 {
                                reject_reason = Some(VectorMemoryReason::UnsupportedScalarLaneRead);
                                break;
                            }
                        }
                    }
                }

                if let Some(reason) = reject_reason {
                    candidate_reasons[entry_index] = Some(reason);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut places = Vec::new();
        let mut block_parameters = Vec::new();
        let mut decisions: Vec<(PlaceId, VectorResidencyDecision)> = Vec::new();
        for (entry_index, (place, spec, kind)) in deduped.into_iter().enumerate() {
            if let Some(reason) = candidate_reasons[entry_index] {
                decisions.push((place, VectorResidencyDecision::MemoryRequired(reason)));
                continue;
            }
            decisions.push((place, VectorResidencyDecision::RegisterSsa(spec)));
            let slice_offset = match kind {
                CandidateKind::SharedRefAlias { byte_offset, .. } => byte_offset,
                CandidateKind::PackedOp { .. }
                | CandidateKind::DeferredLocal { .. }
                | CandidateKind::WrapperRecord { .. }
                | CandidateKind::MultiFieldVectorRecord { .. }
                | CandidateKind::LeafCopy { .. }
                | CandidateKind::MemoryLeafLoad { .. }
                | CandidateKind::HomogeneousSplat { .. }
                | CandidateKind::Gpr64Pair { .. }
                | CandidateKind::ZeroedVector { .. }
                | CandidateKind::BlockParameter { .. }
                | CandidateKind::EntryVector128 => 0,
            };
            places.push((place, spec, slice_offset));
            if let CandidateKind::BlockParameter {
                block_index,
                source_block,
            } = kind
            {
                let selected_block = SelectedBlockId(selected_positions[block_index] as u32);
                block_parameters.push(VectorSsaBlockParameter {
                    source_block,
                    selected_block,
                    place,
                    spec,
                    chunk_count: spec.chunk_count() as u8,
                    chunks: [(ValueId::new(1).expect("nonzero"), VirtualRegisterId(0));
                        MAX_VECTOR_CHUNKS],
                });
            }
        }
        rejection_reasons.sort_unstable_by_key(|&(place, _)| place);
        rejection_reasons.dedup_by_key(|entry| entry.0);
        decisions.sort_unstable_by_key(|&(place, _)| place);
        let existing_decision_count = decisions.len();
        for fact in place_facts {
            if fact.escapes_address || !fact.reg_class.is_vector() {
                continue;
            }
            if decisions[..existing_decision_count]
                .binary_search_by_key(&fact.place, |&(place, _)| place)
                .is_err()
            {
                let reason = rejection_reasons
                    .binary_search_by_key(&fact.place, |&(place, _)| place)
                    .ok()
                    .map_or(VectorMemoryReason::NonVectorProducerInstruction, |index| {
                        rejection_reasons[index].1
                    });
                decisions.push((fact.place, VectorResidencyDecision::MemoryRequired(reason)));
            }
        }
        if decisions.len() > existing_decision_count {
            decisions.sort_unstable_by_key(|&(place, _)| place);
        }
        places.sort_unstable_by_key(|&(place, _, _)| place);
        block_parameters.sort_unstable_by_key(|entry| (entry.source_block, entry.place));
        candidate_view_lengths.retain(|&(place, _)| {
            places
                .binary_search_by_key(&place, |&(candidate_place, _, _)| candidate_place)
                .is_ok()
        });
        Self {
            places,
            block_parameters,
            view_lengths: std::sync::Arc::from(candidate_view_lengths),
            decisions: std::sync::Arc::from(decisions),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct VectorSsaAnalysisInputs<'a> {
    pub(crate) place_facts: &'a [operation_operands::place_facts::PlaceFact],
    pub(crate) selected_positions: &'a [usize],
    pub(crate) wide_features: Option<WideFeatures<'a>>,
    pub(crate) deployment_features: X86FeatureSet,
    pub(crate) target_env: NativeTarget,
    pub(crate) constraints: &'a SelectedConstraintKeys,
    pub(crate) allow_vector128_copy: bool,
    pub(crate) place_aliasing: &'a PlaceAliasingFacts,
    pub(crate) publication: Option<&'a target_vocabulary::NativeFunctionPublication>,
    pub(crate) byte_slice_aliases: &'a super::aggregates::scalar_array::ByteSliceArrayAliasPlan,
}

#[cfg(test)]
mod chunk_tests {
    use super::*;
    use semantic_vocabulary::{PackedFloatUnaryOperation, StructuralTypeId};
    use terminal_psi::{StructuralArgument, StructuralMultiplicity, StructuralOperationResult};

    #[test]
    fn forwarding_preserves_rows_through_reverse_order_aliases() {
        let place = |index| PlaceId::new(index).unwrap();
        let rows = vector_record_spec(32, 2, |_| true).unwrap();
        let wide = select_vector_spec(32, false, |_| true).unwrap();
        let local = |source| CandidateKind::DeferredLocal {
            def_block: 0,
            source_place: place(source),
        };
        let mut candidates = [
            (place(1), wide, local(2)),
            (
                place(2),
                wide,
                CandidateKind::BlockParameter {
                    block_index: 1,
                    source_block: BlockId::new(2).unwrap(),
                },
            ),
            (
                place(3),
                rows,
                CandidateKind::MultiFieldVectorRecord {
                    def_block: 0,
                    def_op: OperationId::new(1).unwrap(),
                    field_count: 2,
                    field_sources: std::rc::Rc::from([place(5), place(6)]),
                },
            ),
            (place(4), wide, local(7)),
        ];
        let edges = [
            (place(1), place(2)),
            (place(2), place(1)),
            (place(3), place(2)),
            (place(3), place(4)),
        ];
        let bindings = [(place(1), place(2)), (place(3), place(2))];
        propagate_row_widths(&mut candidates, &edges, &[], |_, _| true);
        assert_eq!(candidates[1].1, wide);
        propagate_row_widths(&mut candidates, &edges, &bindings, |_, width| width == 32);
        assert_eq!(candidates[1].1, wide);
        propagate_row_widths(&mut candidates, &edges, &bindings, |_, _| true);
        assert_eq!(candidates[0].1, rows);
        assert_eq!(candidates[1].1, rows);
        assert_eq!(candidates[3].1, wide);
    }

    #[test]
    fn eight_rows_forward_in_layout_order_without_partial_publication() {
        for width in [16, 32] {
            let bytes = 8 * width;
            let spec = vector_record_spec(bytes, 8, |_| true).unwrap();
            assert_eq!(spec.chunk_bytes, width);
            assert_eq!(spec.chunk_count(), 8);
            let row = |index: u32| {
                Some((
                    index * width,
                    width,
                    PlaceId::new(u64::from(index) + 1).unwrap(),
                ))
            };
            let rows = ordered_record_rows(spec, (0..8).rev().map(row)).unwrap();
            assert!(ordered_record_rows(spec, (0..7).map(row)).is_none());
            assert!(ordered_record_rows(spec, (0..7).chain([0]).map(row)).is_none());
            assert!(ordered_record_rows(spec, (0..7).chain([8]).map(row)).is_none());
            assert!(vector_record_spec(9 * width, 9, |_| true).is_none());
            let mut transport = super::super::Transport::default();
            let source = PlaceId::new(20).unwrap();
            let destination = PlaceId::new(21).unwrap();
            for (index, place) in rows.iter().enumerate() {
                transport.push_packed_vector(
                    source,
                    index as u32 * width,
                    width,
                    VirtualRegisterId(place.get() as u32),
                );
            }
            assert!(transport.forward_packed_vector_slice(source, 0, bytes, destination));
            assert_eq!(
                transport.packed_vector_chunk(destination, 7 * width, width),
                Some(VirtualRegisterId(8))
            );
            assert!(vector_window_fits(spec, 7 * width, width));
            assert!(!vector_window_fits(spec, width - 1, width));
            assert!(!vector_window_fits(spec, 7 * width, 2 * width));
            assert!(!vector_window_fits(spec, width, width / 2));
        }
    }

    #[test]
    fn avx2_record_uses_first_and_last_rows_in_registers_and_refuses_escape() {
        use super::super::aggregates::scalar_array::ByteSliceArrayAliasPlan;
        use crate::instruction_selection::native_geometry::NativeGeometries;
        use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
        use legalized_operations::{
            LegalizedScalarInstruction, LegalizedScalarReturn, LegalizedScalarReturnValue,
            LegalizedScalarTerminator, LegalizedStructuralContract,
        };
        use operation_evidence::provenance::EffectLink;
        use operation_operands::place_facts::{PlaceFact, PlaceRegisterClass};
        use semantic_vocabulary::{
            EdgeId, IntegerSign, IntegerType, MachineId, PackedIntegerBinaryOperation, ScalarType,
            StructuralFieldId,
        };
        use terminal_psi::{
            ArrayExtent, BindingRelevance, RecordFieldInitializer, StructuralFieldDeclaration,
            StructuralFieldType, StructuralPathSegment, StructuralRecordStorage,
            StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        };
        let target = NativeTarget::linux_x64();
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let entry = BlockId::new(1).unwrap();
        let byte = StructuralTypeId::new(1).unwrap();
        let row = StructuralTypeId::new(2).unwrap();
        let record = StructuralTypeId::new(3).unwrap();
        let field = |index| StructuralFieldId::new(index).unwrap();
        let place = |index| PlaceId::new(index).unwrap();
        let declaration = |id, shape| StructuralTypeDeclaration {
            id,
            shape,
            declaration_identity: Default::default(),
            quotient_carrier: None,
            identity: TerminalIdentityIndex(0),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let types = vec![
            declaration(
                byte,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                )),
            ),
            declaration(
                row,
                StructuralTypeShape::FixedArray {
                    element: byte,
                    length: ArrayExtent::Literal(32),
                },
            ),
            declaration(
                record,
                StructuralTypeShape::Record {
                    fields: (1..=8)
                        .map(|index| StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: field(index),
                            identity: TerminalIdentityIndex(index as u32),
                            field_type: StructuralFieldType::Structural(row),
                            relevance: BindingRelevance::Relevant,
                            storage: None,
                        })
                        .collect(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];
        let result = |index, structural_type| StructuralOperationResult {
            place: place(index),
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            claims: Vec::new().into(),
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
        };
        let instruction = |index, kind| LegalizedScalarInstruction {
            operation: OperationId::new(index).unwrap(),
            result: None,
            kind,
            work: vec![].into(),
            effect: EffectLink {
                input: index,
                output: index + 1,
            },
            ownership: vec![].into(),
        };
        let input = |index| StructuralArgument {
            place: place(index),
            access: StructuralAccess::SharedBorrow,
            path: Vec::new().into(),
        };
        let mut instructions: Vec<_> = (1..=2)
            .map(|index| {
                instruction(
                    index,
                    LegalizedScalarInstructionKind::EstablishZeroedStructural {
                        result: result(index, row),
                        shape: ValueShape::integer(32, 1),
                    },
                )
            })
            .collect();
        instructions.extend((3..=10).map(|index| {
            instruction(
                index,
                LegalizedScalarInstructionKind::PackedIntegerBinary {
                    operation: PackedIntegerBinaryOperation::WrappingAddU8x32,
                    result: result(index, row),
                    left: input(1),
                    right: input(2),
                },
            )
        }));
        instructions.push(instruction(
            11,
            LegalizedScalarInstructionKind::EstablishRecord {
                result: result(11, record),
                instantiated: Default::default(),
                shape: ValueShape::integer(256, 1),
                fields: (1..=8)
                    .map(|index| RecordFieldInitializer {
                        field: field(index),
                        value: RecordFieldValue::Structural(StructuralArgument {
                            access: StructuralAccess::Owned,
                            ..input(index + 2)
                        }),
                    })
                    .collect::<Vec<_>>()
                    .into(),
            },
        ));
        let projection = |index| StructuralArgument {
            path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(index))].into(),
            ..input(11)
        };
        instructions.push(instruction(
            12,
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: PackedIntegerBinaryOperation::WrappingSubU8x32,
                result: result(12, row),
                left: projection(1),
                right: projection(8),
            },
        ));
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: evaluate_call_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            parameters: Vec::new(),
            entry_block: entry,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: types.into(),
                parameters: [].into(),
                structural_places: (1..=12)
                    .map(|index| terminal_psi::StructuralPlaceDeclaration {
                        id: place(index),
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(index).unwrap(),
                            structural_type: if index == 11 { record } else { row },
                        },
                    })
                    .collect(),
                entry_claims: [].into(),
                block_entry_claims: [].into(),
                published_service_ceiling: [].into(),
            }),
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: entry,
                parameters: Vec::new(),
                structural_parameters: [].into(),
                instructions,
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: vec![].into(),
                    effect: EffectLink {
                        input: 13,
                        output: 14,
                    },
                    ownership: vec![].into(),
                }),
            }],
        };
        let fixture = crate::test_support::fixture_slab(function.clone());
        let geometries = NativeGeometries::new(
            std::iter::once(fixture.header().native_layout_inputs()),
            target,
        )
        .unwrap();
        let (declaration, inputs) = fixture.header().native_layout_inputs();
        let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
        assert_eq!(
            projected_element_view_window(&source, &projection(8)),
            Some((224, 32))
        );
        let aliasing = PlaceAliasingFacts::analyze(&source, true);
        let byte_slice_aliases = ByteSliceArrayAliasPlan::analyze(
            &legalized_operations::native_geometry::NativeBody::from_slab(&fixture),
            &aliasing,
            None,
        );
        let analyze = |escapes_address| {
            VectorSsaPlan::analyze(
                &source,
                VectorSsaAnalysisInputs {
                    place_facts: &[PlaceFact {
                        place: place(11),
                        structural_type: record,
                        byte_size: 256,
                        alignment: 1,
                        reg_class: PlaceRegisterClass::Aggregate,
                        escapes_address,
                    }],
                    selected_positions: &[0],
                    wide_features: None,
                    deployment_features: X86FeatureSet::from_feature(X86TargetFeature::Avx2),
                    target_env: target,
                    constraints: &environment.selected_keys(),
                    allow_vector128_copy: true,
                    place_aliasing: &aliasing,
                    publication: None,
                    byte_slice_aliases: &byte_slice_aliases,
                },
            )
        };
        let plan = analyze(false);
        assert_eq!(
            plan.spec(place(11)),
            Some(VectorSsaSpec {
                total_bytes: 256,
                chunk_bytes: 32
            }),
            "{:?}",
            plan.decision(place(11))
        );
        assert!(analyze(true).spec(place(11)).is_none());
    }

    #[test]
    fn eight_chunk_zero_uses_one_register_and_no_stack_transport() {
        use super::super::access_lifecycles::tests::with_builder;
        for (target, width) in [
            (NativeTarget::macos_arm64(), 16),
            (NativeTarget::linux_x64(), 16),
            (NativeTarget::linux_x64(), 32),
        ] {
            with_builder(target, |builder, row| {
                let destination = PlaceId::new(1).unwrap();
                let spec = vector_record_spec(width * 8, 8, |_| true).unwrap();
                assert!(emit_zero_into_packed_vectors(builder, row, destination, spec).unwrap());
                assert_eq!(builder.instructions.len(), 1);
                for index in 0..8 {
                    assert_eq!(
                        builder
                            .transport
                            .packed_vector_chunk(destination, index * width, width),
                        Some(VirtualRegisterId(0))
                    );
                }
            });
        }
    }

    #[test]
    fn aggregate_selection_respects_field_boundaries_and_available_banks() {
        for total_bytes in [16, 32, 48, 64, 128] {
            let spec = select_vector_spec(total_bytes, true, |width| width == 16).unwrap();
            assert_eq!(spec.chunk_bytes, 16);
        }
        assert_eq!(vector_record_spec(64, 4, |_| true).unwrap().chunk_bytes, 16);
        assert_eq!(vector_record_spec(64, 2, |_| true).unwrap().chunk_bytes, 32);
        assert!(vector_record_spec(64, 2, |width| width == 16).is_none());
        assert_eq!(
            select_vector_spec(64, false, |_| true).unwrap().chunk_bytes,
            32
        );
        assert_eq!(
            select_vector_spec(64, true, |_| true).unwrap().chunk_bytes,
            64
        );
        assert!(select_vector_spec(256, true, |width| width == 16).is_none());
        assert!(!is_vector_byte_size(0));
        assert!(!is_vector_byte_size(56));
    }

    #[test]
    fn deinterleaving_preserves_plane_width_and_requires_proven_x86_features() {
        use semantic_vocabulary::PackedIntegerUnaryOperation as Unary;
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment =
                register_environment::baseline_target_register_environment(target).unwrap();
            let constraints = environment.selected_keys();
            for (operation, bytes) in [
                (Unary::Deinterleave3U8x16, 48),
                (Unary::Deinterleave4U8x16, 64),
            ] {
                let spec = |width, features| {
                    deinterleave_spec(
                        operation,
                        width,
                        target.architecture,
                        features,
                        &constraints,
                    )
                };
                let avx2 = X86FeatureSet::from_feature(X86TargetFeature::Avx2).with_implied();
                assert_eq!(
                    spec(bytes, avx2),
                    Some(VectorSsaSpec {
                        total_bytes: bytes,
                        chunk_bytes: 16
                    })
                );
                assert!(spec(bytes - 16, avx2).is_none());
                assert_eq!(
                    spec(bytes, X86FeatureSet::EMPTY).is_some(),
                    target.architecture == Architecture::Aarch64
                );
            }
        }
    }

    #[test]
    fn f16c_wide_conversions_do_not_authorize_avx2_broadcasts() {
        for operation in [
            PackedFloatUnaryOperation::ConvertF16x8ToF32x8,
            PackedFloatUnaryOperation::ConvertF32x8ToF16x8,
        ] {
            let kind = LegalizedScalarInstructionKind::PackedFloatUnary {
                operation,
                source: StructuralArgument {
                    place: PlaceId::new(1).unwrap(),
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new().into(),
                },
                result: StructuralOperationResult {
                    place: PlaceId::new(2).unwrap(),
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    claims: Vec::new().into(),
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                    qualification_establishments: Vec::new().into(),
                },
            };
            assert_eq!(packed_transport_feature(&kind), Some(X86TargetFeature::Avx));
        }
    }

    #[test]
    fn slice_bounds_follow_reverse_order_sums_and_refuse_overflow() {
        let value = |index| ValueId::new(index).unwrap();
        let mut constants = vec![(value(1), 16), (value(20), u64::MAX)];
        let mut additions: Vec<_> = (2..=8)
            .rev()
            .map(|index| (value(index), value(index - 1), value(1)))
            .collect();
        additions.push((value(21), value(20), value(8)));
        resolve_slice_bounds(&mut constants, &additions);
        assert!(constants.contains(&(value(8), 128)));
        assert!(!constants.iter().any(|&(id, _)| id == value(21)));
    }
}

mod admission;
mod emission;
#[cfg(test)]
mod tests;

use admission::{
    BlockVectorFeatures, VectorPlaceTarget, element_view_stride, instruction_admits_vector_place,
    is_defining_mention, multi_field_vector_record_sources, ordinary_vector_leaf_copy_path,
    packed_op_uses_zmm, projected_element_view_window, staged_scalar_lane_read_chunk,
    supports_broadcast_gpr, supports_materialize_zero, terminator_admits_vector_place,
    terminator_structural_successors, vector_slice_compatible,
};
pub(super) use admission::{argument_projects_vector_chunk_bytes, argument_projects_whole_zero};
use emission::avx2_packed_input_chunk_bytes;
pub(crate) use emission::{
    alloc_vector_register, emit_gpr64_pair_into_packed_vectors, emit_load_into_packed_vectors,
    emit_splat_into_packed_vectors, emit_splat_into_stack_slot, emit_store_from_packed_vectors,
    emit_zero_into_packed_vectors, load_chunks_from_memory, vector_scalar_type,
};
