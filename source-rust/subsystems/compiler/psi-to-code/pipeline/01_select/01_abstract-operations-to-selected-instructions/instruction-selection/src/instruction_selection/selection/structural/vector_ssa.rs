// First-class Stage 01 SSA lowering for 16-, 32-, and 64-byte SIMD values.
//
// Omega represents packed SIMD values (`Lanes<T, N>`, `[T; N]`) as ordinary
// structural places in Terminal Psi and `LegalizedScalarFunction`. Without
// first-class vector SSA lowering, every packed operation, slice load/store,
// homogeneous splat, and loop-carried `Lanes<T, N>` block parameter allocates a
// `LocalStorageSlotId` and round-trips through stack memory.
//
// `VectorSsaPlan` pre-classifies every non-escaping, SIMD-participating 16-,
// 32-, or 64-byte structural place (including `StructuralBlockParameter`s) whose
// uses and block-level CPU features admit direct register residency in
// `VECTOR128`, `VECTOR256`, or `VECTOR512` virtual registers. Promoted places
// live in `Transport::packed_vectors` (and promoted `StructuralBlockParameter`s
// become native `SelectedBlockParameter`s with zero arbitrary parameter cap),
// emitting direct `PackedLoad*` / `PackedStore*` / `PackedBroadcastGpr*` /
// `PackedMaterializeZero*` instructions with zero temporary stack slots.

use super::aggregates::place_aliasing::{self, PlaceAliasingFacts};
use super::runtime_address::{Written, footprint_at_origin};
use super::scalars::packed_f32x8::is_f32x8_op;
use super::scalars::packed_int256::is_int256_op;
use super::views_and_bytes::byte_copy::CopyEnd;
use super::{
    Builder, IntegerSign, IntegerType, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    PlaceId, ScalarType, SelectedBlockId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedMemoryAccessRole, ValueId, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    admits_memory_displacement, displaced_memory_pointer, invalid, provenance,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::scalar_graph::WideFeatures;
use legalized_operations::LegalizedScalarTerminator;
use operation_evidence::provenance::ValueDefinitionSite;
use register_model::{PreparedRegisterConstraintCatalog, RegisterClassId, RegisterConstraintKey};
use selected_instructions::{
    MachineSemanticKind, SelectedConstraintKeys, SelectedMemoryAccessOrigin,
};
use semantic_vocabulary::{BlockId, OperationId};
use target::{Architecture, NativeTarget, X86FeatureSet, X86TargetFeature};
use terminal_psi::{RecordFieldValue, StructuralAccess};

const MAX_VECTOR_CHUNKS: usize = 2;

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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct VectorSsaBlockParameter {
    pub(crate) source_block: BlockId,
    pub(crate) selected_block: SelectedBlockId,
    pub(crate) place: PlaceId,
    pub(crate) spec: VectorSsaSpec,
    pub(crate) chunk_count: u8,
    pub(crate) chunks: [(ValueId, VirtualRegisterId); MAX_VECTOR_CHUNKS],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CandidateKind {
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
    WholeLeafCopy {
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
    },
    BlockParameter {
        block_index: usize,
        source_block: BlockId,
    },
    EntryVector128,
}

#[derive(Default)]
pub(crate) struct VectorSsaPlan {
    places: Vec<(PlaceId, VectorSsaSpec)>,
    block_parameters: Vec<VectorSsaBlockParameter>,
    view_lengths: Vec<(PlaceId, u64)>,
}

impl VectorSsaPlan {
    pub(crate) fn spec(&self, place: PlaceId) -> Option<VectorSsaSpec> {
        self.places
            .binary_search_by_key(&place, |&(candidate, _)| candidate)
            .ok()
            .map(|idx| self.places[idx].1)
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
        if let Some(structural) = source.structural.as_ref() {
            for parameter in &structural.parameters {
                let _ = parameter;
            }
        }
        for parameter in &source.parameters {
            next_value_raw = next_value_raw.max(parameter.value.get().saturating_add(1));
        }
        for block in &source.blocks {
            for parameter in &block.parameters {
                next_value_raw = next_value_raw.max(parameter.value.get().saturating_add(1));
            }
            for inst in &block.instructions {
                if let Some(result) = inst.result {
                    next_value_raw = next_value_raw.max(result.value.get().saturating_add(1));
                }
            }
        }
        for (block_index, &source_index) in order.iter().enumerate() {
            let block = &source.blocks[source_index];
            let selected_block = SelectedBlockId(
                u32::try_from(block_index).map_err(|_| SelectedInstructionError::custody())?,
            );
            let mut next_param_idx = block.parameters.len();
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
                let reg_class = class_for_width(entry.spec.chunk_bytes)?;
                let scalar_type = vector_scalar_type(entry.spec.chunk_bytes)?;
                let count = usize::from(entry.chunk_count);
                for slot in entry.chunks.iter_mut().take(count) {
                    let source_value = ValueId::new(next_value_raw)
                        .ok_or_else(SelectedInstructionError::custody)?;
                    next_value_raw = next_value_raw.saturating_add(1);
                    let vreg_id = VirtualRegisterId(
                        u32::try_from(registers.len())
                            .map_err(|_| SelectedInstructionError::custody())?,
                    );
                    let position = u32::try_from(next_param_idx)
                        .map_err(|_| SelectedInstructionError::custody())?;
                    registers.push(VirtualRegister {
                        id: vreg_id,
                        scalar_type,
                        class: reg_class,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            source_value,
                            block: selected_block,
                            parameter_index: next_param_idx,
                        },
                        definition_site: Some(ValueDefinitionSite::BlockParameter {
                            block: block.id,
                            position,
                        }),
                        entry_fixed_view: None,
                    });
                    *slot = (source_value, vreg_id);
                    next_param_idx += 1;
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn analyze(
        source: &NativeFunction<'_>,
        place_facts: &[operation_operands::place_facts::PlaceFact],
        selected_positions: &[usize],
        wide_features: Option<WideFeatures<'_>>,
        deployment_features: X86FeatureSet,
        target_env: NativeTarget,
        constraints: &SelectedConstraintKeys,
        allow_vector128_copy: bool,
        place_aliasing: &PlaceAliasingFacts,
        publication: Option<&target_vocabulary::NativeFunctionPublication>,
        byte_slice_aliases: &super::aggregates::scalar_array::ByteSliceArrayAliasPlan,
    ) -> Self {
        if source.structural.is_none()
            || !place_aliasing.has_mention_index()
            || place_aliasing.has_opaque_sites()
        {
            return Self::default();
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
            return Self::default();
        }

        // Compute per-block proven features plus whether each block already executes
        // 256-bit AVX/AVX2 packed operations (whose lowering unconditionally emits YMM).
        let base_features = deployment_features.with_implied();
        let block_features: Vec<X86FeatureSet> = (0..source.blocks.len())
            .map(|b_idx| {
                let mut f = wide_features
                    .map_or(base_features, |wf| wf.at(b_idx))
                    .with_implied();
                if has_256 {
                    for inst in &source.blocks[b_idx].instructions {
                        if is_int256_op(&inst.kind) {
                            f = f.union(
                                X86FeatureSet::from_feature(X86TargetFeature::Avx2).with_implied(),
                            );
                        } else if is_f32x8_op(&inst.kind) {
                            f = f.union(
                                X86FeatureSet::from_feature(X86TargetFeature::Avx).with_implied(),
                            );
                        }
                    }
                }
                f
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
        let mut const_u64_values: Vec<(ValueId, u64)> = Vec::new();
        let mut add_u64_ops: Vec<(ValueId, ValueId, ValueId)> = Vec::new();
        let mut element_view_bytes: Vec<(PlaceId, u32)> = Vec::new();
        let mut candidate_view_lengths: Vec<(PlaceId, u64)> = Vec::new();
        let mut subslice_parents: Vec<(PlaceId, PlaceId)> = Vec::new();
        for fact in place_facts {
            if !fact.escapes_address
                && matches!(
                    fact.reg_class,
                    operation_operands::place_facts::PlaceRegisterClass::Vector128
                        | operation_operands::place_facts::PlaceRegisterClass::Vector256
                        | operation_operands::place_facts::PlaceRegisterClass::Vector512
                )
            {
                simd_places.push(fact.place);
            }
        }
        for block in &source.blocks {
            for row in &block.instructions {
                match &row.kind {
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
                    } if matches!(shape.byte_size, 16 | 32 | 64) && fields.len() == 1 => {
                        if let RecordFieldValue::Structural(arg) = &fields[0].value {
                            simd_edges.push((result.place, arg.place));
                            simd_edges.push((arg.place, result.place));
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
                    } if matches!(shape.byte_size, 16 | 32 | 64) => {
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
                    } if matches!(shape.byte_size, 16 | 32 | 64) => {
                        simd_edges.push((destination.place(), *value));
                        simd_edges.push((*value, destination.place()));
                    }
                    LegalizedScalarInstructionKind::EstablishReference { result, .. } => {
                        if let Some(addr) =
                            crate::instruction_selection::selection::reference_input::establishment(
                                source, row,
                            )
                            && addr.byte_offset == 0
                            && addr.indices.is_empty()
                            && addr.pointer_slots.is_empty()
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
                        if let Some(root_ty) =
                            crate::instruction_selection::selection::reference_input::root_type(
                                source, src.place,
                            )
                            && let Ok(root_shape) = source.geometry().shape(root_ty)
                            && matches!(root_shape.byte_size, 16 | 32 | 64)
                            && argument_projects_whole_zero(source, src, root_shape.byte_size)
                        {
                            simd_edges.push((result.place, src.place));
                            simd_edges.push((src.place, result.place));
                            element_view_bytes.push((result.place, root_shape.byte_size));
                            if let Ok(elem_shape) = source.geometry().shape(*element)
                                && let Some(stride) = crate::instruction_selection::structural_inputs::structural_reference_input::align(
                                    elem_shape.byte_size,
                                    elem_shape.alignment,
                                )
                                && stride > 0
                                && root_shape.byte_size.is_multiple_of(stride)
                            {
                                candidate_view_lengths.push((
                                    result.place,
                                    u64::from(root_shape.byte_size / stride),
                                ));
                            }
                        }
                    }
                    LegalizedScalarInstructionKind::ElementViewSubslice {
                        result,
                        source: src,
                        indices,
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceSubslice {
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
                        subslice_parents.push((result.place, src.place));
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
                    | LegalizedScalarInstructionKind::Compare { .. } => {}
                }
            }
            for succ in terminator_structural_successors(&block.terminator) {
                for binding in &succ.structural_bindings {
                    simd_edges.push((binding.semantic.parameter, binding.semantic.argument.place));
                    simd_edges.push((binding.semantic.argument.place, binding.semantic.parameter));
                }
            }
        }
        if simd_places.is_empty() {
            return Self::default();
        }
        simd_places.sort_unstable();
        simd_places.dedup();
        if !simd_edges.is_empty() {
            simd_edges.sort_unstable();
            simd_edges.dedup();
            let mut worklist = simd_places.clone();
            while let Some(place) = worklist.pop() {
                let start = simd_edges.partition_point(|&(a, _)| a < place);
                let mut i = start;
                while i < simd_edges.len() && simd_edges[i].0 == place {
                    let neighbor = simd_edges[i].1;
                    if let Err(pos) = simd_places.binary_search(&neighbor) {
                        simd_places.insert(pos, neighbor);
                        worklist.push(neighbor);
                    }
                    i += 1;
                }
            }
        }
        let is_simd_place = |place: PlaceId| simd_places.binary_search(&place).is_ok();
        const_u64_values.sort_unstable_by_key(|&(v, _)| v);
        if !const_u64_values.is_empty() && !add_u64_ops.is_empty() {
            for _ in 0..4 {
                let mut added = false;
                for &(dst, lhs, rhs) in &add_u64_ops {
                    if const_u64_values
                        .binary_search_by_key(&dst, |&(v, _)| v)
                        .is_err()
                        && let Ok(lp) = const_u64_values.binary_search_by_key(&lhs, |&(v, _)| v)
                        && let Ok(rp) = const_u64_values.binary_search_by_key(&rhs, |&(v, _)| v)
                        && let Some(sum) =
                            const_u64_values[lp].1.checked_add(const_u64_values[rp].1)
                    {
                        let ins = const_u64_values.partition_point(|&(v, _)| v < dst);
                        const_u64_values.insert(ins, (dst, sum));
                        added = true;
                    }
                }
                if !added {
                    break;
                }
            }
        }
        let lookup_const_u64 = |value: ValueId| -> Option<u64> {
            const_u64_values
                .binary_search_by_key(&value, |&(v, _)| v)
                .ok()
                .map(|pos| const_u64_values[pos].1)
        };
        let is_zero_value = |value: ValueId| lookup_const_u64(value) == Some(0);
        element_view_bytes.sort_unstable_by_key(|&(place, _)| place);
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
                        let ins = element_view_bytes.partition_point(|&(p, _)| p < child);
                        element_view_bytes.insert(ins, (child, bytes));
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
        let choose_spec =
            |total_bytes: u32, b_idx: usize, prefer_64_zmm: bool| -> Option<VectorSsaSpec> {
                match total_bytes {
                    16 if block_admits_chunk(b_idx, 16) => Some(VectorSsaSpec {
                        total_bytes: 16,
                        chunk_bytes: 16,
                    }),
                    32 if block_admits_chunk(b_idx, 32) => Some(VectorSsaSpec {
                        total_bytes: 32,
                        chunk_bytes: 32,
                    }),
                    32 if block_admits_chunk(b_idx, 16) => Some(VectorSsaSpec {
                        total_bytes: 32,
                        chunk_bytes: 16,
                    }),
                    64 if prefer_64_zmm && block_admits_chunk(b_idx, 64) => Some(VectorSsaSpec {
                        total_bytes: 64,
                        chunk_bytes: 64,
                    }),
                    64 if block_admits_chunk(b_idx, 32) => Some(VectorSsaSpec {
                        total_bytes: 64,
                        chunk_bytes: 32,
                    }),
                    _ => None,
                }
            };

        if let Some(structural) = source.structural.as_ref()
            && let Some(entry_b_idx) = source.block_index(source.entry_block)
            && block_admits_chunk(entry_b_idx, 16)
        {
            for parameter in &structural.parameters {
                let place = parameter.semantic.place;
                if !is_simd_place(place)
                    || place_aliasing::is_view_descriptor(
                        source,
                        parameter.semantic.structural_type,
                    )
                {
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
                }
            }
        }
        for (b_idx, block) in source.blocks.iter().enumerate() {
            // Candidate block parameters (non-entry, non-address-joined, non-view-descriptor).
            if block.id != source.entry_block {
                for parameter in block.structural_parameters.iter() {
                    if !is_simd_place(parameter.place) {
                        continue;
                    }
                    if crate::instruction_selection::selection::address_join_input::join(
                        source,
                        parameter.place,
                    )
                    .is_some()
                        || place_aliasing::is_view_descriptor(source, parameter.structural_type)
                    {
                        continue;
                    }
                    let Some(shape) =
                        crate::instruction_selection::selection::aggregate_result_input::block_parameter_shape(
                            source, parameter,
                        )
                    else {
                        continue;
                    };
                    if let Some(spec) = choose_spec(shape.byte_size, b_idx, true) {
                        candidates.push((
                            parameter.place,
                            spec,
                            CandidateKind::BlockParameter {
                                block_index: b_idx,
                                source_block: block.id,
                            },
                        ));
                    }
                }
            }

            for row in &block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "only vector-producing instruction kinds seed VectorSsa candidates"
                )]
                match &row.kind {
                    LegalizedScalarInstructionKind::PackedIntegerUnary { result, .. }
                    | LegalizedScalarInstructionKind::PackedIntegerBinary { result, .. }
                    | LegalizedScalarInstructionKind::PackedIntegerTernary { result, .. }
                    | LegalizedScalarInstructionKind::PackedFloatUnary { result, .. }
                    | LegalizedScalarInstructionKind::PackedFloatBinary { result, .. }
                    | LegalizedScalarInstructionKind::PackedFloatTernary { result, .. } => {
                        if !result.claims.is_empty()
                            || !result.qualification_establishments.is_empty()
                        {
                            continue;
                        }
                        let Ok(shape) = source.geometry().shape(result.structural_type) else {
                            continue;
                        };
                        if !matches!(shape.byte_size, 16 | 32 | 64) {
                            continue;
                        }
                        if constraints.packed_load_256.is_none()
                            && (matches!(
                                row.kind,
                                LegalizedScalarInstructionKind::PackedFloatUnary {
                                    operation: semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToF16x8,
                                    ..
                                } | LegalizedScalarInstructionKind::PackedIntegerBinary {
                                    operation: semantic_vocabulary::PackedIntegerBinaryOperation::PermuteVarI32x8,
                                    ..
                                }
                            ) || (matches!(
                                row.kind,
                                LegalizedScalarInstructionKind::PackedFloatUnary {
                                    operation: semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8,
                                    ..
                                }
                            ) && constraints
                                .for_semantic(MachineSemanticKind::PackedBroadcastGpr)
                                .is_none()))
                        {
                            continue;
                        }
                        if !is_int256_op(&row.kind) && !is_f32x8_op(&row.kind) {
                            // `packed_integer.rs` only supports register-path
                            // vector results for 16-byte ops (32/64-byte ops
                            // like Deinterleave4U8x16/Interleave4U8x8 use the
                            // memory-backed fallback).
                            if shape.byte_size != 16
                                || !super::scalars::packed_primitive_map::packed_register_path_supported(
                                    target_env, &row.kind,
                                )
                            {
                                continue;
                            }
                        }
                        let prefer_zmm = shape.byte_size == 64
                            && packed_op_uses_zmm(&row.kind, block_features[b_idx]);
                        let spec = if shape.byte_size == 64 && !prefer_zmm {
                            // Non-ZMM 64-byte op emits 2x32-byte chunks on AVX2.
                            if block_admits_chunk(b_idx, 32) {
                                Some(VectorSsaSpec {
                                    total_bytes: 64,
                                    chunk_bytes: 32,
                                })
                            } else {
                                None
                            }
                        } else {
                            choose_spec(shape.byte_size, b_idx, prefer_zmm)
                        };
                        if let Some(spec) = spec {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::PackedOp {
                                    def_block: b_idx,
                                    def_op: row.operation,
                                },
                            ));
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishRecord {
                        result,
                        fields,
                        shape,
                        ..
                    } if is_simd_place(result.place)
                        && matches!(shape.byte_size, 16 | 32 | 64)
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && publication
                            .and_then(|p| p.byte_literal(row.operation))
                            .is_none()
                        && !place_aliasing
                            .is_direct_zero_store_establish(row.operation, result.place)
                        && !place_aliasing.is_deferred_establish(row.operation, result.place)
                        && !place_aliasing::is_view_descriptor(source, result.structural_type) =>
                    {
                        if let Some(record_fields) =
                            crate::instruction_selection::selection::record_input::fields(
                                source, row,
                            )
                            && let [(offset, field_shape, _)] = record_fields.as_slice()
                            && *offset == 0
                            && field_shape.byte_size == shape.byte_size
                            && let [init] = fields.as_slice()
                            && let RecordFieldValue::Structural(arg) = &init.value
                            && arg.access == StructuralAccess::Owned
                            && arg.path.is_empty()
                            && let Some(spec) = choose_spec(shape.byte_size, b_idx, true)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::WrapperRecord {
                                    def_block: b_idx,
                                    def_op: row.operation,
                                    source_place: arg.place,
                                },
                            ));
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
                        && matches!(shape.byte_size, 16 | 32 | 64)
                        && *byte_offset == 0
                        && indices.is_empty()
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty() =>
                    {
                        if place_aliasing::is_view_descriptor(source, result.structural_type) {
                            if matches!(
                                path,
                                operation_operands::structural_stores::StructuralCopyPath::Ordinary(p)
                                    if p.is_empty()
                            ) && let Some(view_bytes) = lookup_view_bytes(result.place)
                                && let Some(spec) = choose_spec(view_bytes, b_idx, true)
                            {
                                if let Some(&(_, parent_len)) = candidate_view_lengths
                                    .iter()
                                    .find(|&&(p, _)| p == *src_place)
                                {
                                    candidate_view_lengths.push((result.place, parent_len));
                                }
                                candidates.push((
                                    result.place,
                                    spec,
                                    CandidateKind::SharedRefAlias {
                                        def_block: b_idx,
                                        def_op: row.operation,
                                        source_place: *src_place,
                                    },
                                ));
                            }
                        } else if matches!(
                            path,
                            operation_operands::structural_stores::StructuralCopyPath::Ordinary(p)
                                if p.is_empty()
                                    || matches!(p.as_slice(), [terminal_psi::StructuralPathSegment::Referent])
                                    || p.iter().all(|seg| matches!(seg, terminal_psi::StructuralPathSegment::Field(_)))
                        ) && let Some(spec) = choose_spec(shape.byte_size, b_idx, true)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::WholeLeafCopy {
                                    def_block: b_idx,
                                    def_op: row.operation,
                                    source_place: *src_place,
                                },
                            ));
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishScalarArray { .. } => {
                        if let Some((established, storage, elements)) =
                            crate::instruction_selection::selection::scalar_array_input::storage(
                                source, row,
                            )
                            && is_simd_place(established.place)
                            && established.claims.is_empty()
                            && established.qualification_establishments.is_empty()
                            && publication
                                .and_then(|p| p.byte_literal(row.operation))
                                .is_none()
                            && byte_slice_aliases.alias(row.operation).is_none()
                        {
                            let shape = storage.shape();
                            if matches!(shape.byte_size, 16 | 32 | 64)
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
                                && let Some(spec) = choose_spec(shape.byte_size, b_idx, true)
                                && supports_broadcast_gpr(
                                    spec.chunk_bytes,
                                    lane_width,
                                    block_features[b_idx],
                                    constraints,
                                )
                            {
                                candidates.push((
                                    established.place,
                                    spec,
                                    CandidateKind::HomogeneousSplat {
                                        def_block: b_idx,
                                        def_op: row.operation,
                                        lane_bytes: lane_width,
                                    },
                                ));
                            } else if matches!(shape.byte_size, 16 | 32)
                                && elements.len() == (shape.byte_size / 8) as usize
                                && let Some((_, 8)) = storage.element_offset(0)
                                && let Some(spec) = choose_spec(shape.byte_size, b_idx, true)
                                && spec.chunk_bytes == 16
                                && constraints.packed_from_gpr64_pair.is_some()
                            {
                                candidates.push((
                                    established.place,
                                    spec,
                                    CandidateKind::Gpr64Pair {
                                        def_block: b_idx,
                                        def_op: row.operation,
                                    },
                                ));
                            }
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishStructuralLocal {
                        result: established,
                        shape,
                    } if is_simd_place(established.place)
                        && matches!(shape.byte_size, 16 | 32 | 64)
                        && established.claims.is_empty()
                        && established.qualification_establishments.is_empty() =>
                    {
                        if let Some((establish_op, _, deferred_src)) =
                            place_aliasing.deferred_source_of(established.place)
                            && establish_op == row.operation
                            && let Some(spec) = choose_spec(shape.byte_size, b_idx, true)
                        {
                            candidates.push((
                                established.place,
                                spec,
                                CandidateKind::DeferredLocal {
                                    def_block: b_idx,
                                    source_place: deferred_src,
                                },
                            ));
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishZeroedStructural { .. } => {
                        if let Some((established, shape)) =
                            crate::instruction_selection::selection::zeroed_structural_input::home(
                                source, row,
                            )
                            && is_simd_place(established.place)
                            && matches!(shape.byte_size, 16 | 32 | 64)
                            && established.claims.is_empty()
                            && established.qualification_establishments.is_empty()
                        {
                            if let Some((establish_op, _, deferred_src)) =
                                place_aliasing.deferred_source_of(established.place)
                                && establish_op == row.operation
                            {
                                if let Some(spec) = choose_spec(shape.byte_size, b_idx, true) {
                                    candidates.push((
                                        established.place,
                                        spec,
                                        CandidateKind::DeferredLocal {
                                            def_block: b_idx,
                                            source_place: deferred_src,
                                        },
                                    ));
                                }
                            } else if !place_aliasing
                                .is_direct_zero_store_establish(row.operation, established.place)
                                && let Some(spec) = choose_spec(shape.byte_size, b_idx, true)
                                && supports_materialize_zero(spec.chunk_bytes, constraints)
                            {
                                candidates.push((
                                    established.place,
                                    spec,
                                    CandidateKind::ZeroedVector {
                                        def_block: b_idx,
                                        def_op: row.operation,
                                    },
                                ));
                            }
                        }
                    }
                    LegalizedScalarInstructionKind::EstablishReference { result, .. }
                        if is_simd_place(result.place)
                            && result.claims.is_empty()
                            && result.qualification_establishments.is_empty() =>
                    {
                        if let Some(addr) =
                            crate::instruction_selection::selection::reference_input::establishment(
                                source, row,
                            )
                            && addr.byte_offset == 0
                            && addr.indices.is_empty()
                            && addr.pointer_slots.is_empty()
                            && addr.storage.is_none()
                            && !addr.load_pointer
                            && !addr.load_codec
                            && addr.codec.is_none()
                            && let Some(root_ty) =
                                crate::instruction_selection::selection::reference_input::root_type(
                                    source, addr.place,
                                )
                            && let Ok(root_shape) = source.geometry().shape(root_ty)
                            && matches!(root_shape.byte_size, 16 | 32 | 64)
                            && let Some(spec) = choose_spec(root_shape.byte_size, b_idx, true)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: b_idx,
                                    def_op: row.operation,
                                    source_place: addr.place,
                                },
                            ));
                        }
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
                        if let Some(view_bytes) = lookup_view_bytes(result.place)
                            && let Some(spec) = choose_spec(view_bytes, b_idx, true)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: b_idx,
                                    def_op: row.operation,
                                    source_place: src.place,
                                },
                            ));
                        }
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
                        && indices.is_empty()
                        && is_zero_value(*start) =>
                    {
                        if let Some(view_bytes) = lookup_view_bytes(result.place)
                            && let Some(spec) = choose_spec(view_bytes, b_idx, true)
                        {
                            if let Some(end_len) = lookup_const_u64(*end) {
                                candidate_view_lengths.push((result.place, end_len));
                            }
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: b_idx,
                                    def_op: row.operation,
                                    source_place: src.place,
                                },
                            ));
                        }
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
                            && matches!(ref_shape.byte_size, 16 | 32 | 64)
                            && let Some(spec) = choose_spec(ref_shape.byte_size, b_idx, true)
                        {
                            candidates.push((
                                result.place,
                                spec,
                                CandidateKind::SharedRefAlias {
                                    def_block: b_idx,
                                    def_op: row.operation,
                                    source_place: src.place,
                                },
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }

        candidates.retain(|&(place, _, _)| !place_escapes_by_fact(place));
        if candidates.is_empty() {
            return Self::default();
        }
        candidates.sort_unstable_by_key(|&(place, _, _)| place);
        // Fail closed if any PlaceId has duplicate candidate definitions.
        let mut deduped: Vec<(PlaceId, VectorSsaSpec, CandidateKind)> =
            Vec::with_capacity(candidates.len());
        let mut idx = 0usize;
        while idx < candidates.len() {
            let place = candidates[idx].0;
            let mut end = idx + 1;
            while end < candidates.len() && candidates[end].0 == place {
                end += 1;
            }
            if end == idx + 1 {
                deduped.push(candidates[idx]);
            }
            idx = end;
        }
        let mut active = vec![true; deduped.len()];

        let lookup_active =
            |active: &[bool], place: PlaceId| -> Option<(usize, VectorSsaSpec, CandidateKind)> {
                let pos = deduped.binary_search_by_key(&place, |&(p, _, _)| p).ok()?;
                active[pos].then(|| (pos, deduped[pos].1, deduped[pos].2))
            };

        candidate_view_lengths.sort_unstable_by_key(|&(p, _)| p);
        candidate_view_lengths.dedup_by_key(|entry| entry.0);
        let has_view_length = |place: PlaceId| {
            candidate_view_lengths
                .binary_search_by_key(&place, |&(p, _)| p)
                .is_ok()
        };

        // 3. Fixed-point fail-closed pruning of candidates against every mention,
        //    incoming edge, and feature availability requirement.
        loop {
            let mut changed = false;
            for i in 0..deduped.len() {
                if !active[i] {
                    continue;
                }
                let (place, spec, kind) = deduped[i];
                let mut ok = true;

                // Source-dependent aliases must match an active source with the same spec.
                match kind {
                    CandidateKind::DeferredLocal { source_place, .. }
                    | CandidateKind::SharedRefAlias { source_place, .. } => {
                        if !lookup_active(&active, source_place)
                            .is_some_and(|(_, src_spec, _)| src_spec == spec)
                        {
                            ok = false;
                        }
                    }
                    CandidateKind::WrapperRecord { source_place, .. }
                    | CandidateKind::WholeLeafCopy { source_place, .. } => {
                        // If source is ALSO active, require matching spec so forwarding is exact.
                        if let Some((_, src_spec, _)) = lookup_active(&active, source_place)
                            && src_spec != spec
                        {
                            ok = false;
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
                if ok && let CandidateKind::BlockParameter { source_block, .. } = kind {
                    let mut incoming_count = 0usize;
                    for (pred_idx, pred_block) in source.blocks.iter().enumerate() {
                        for succ in terminator_structural_successors(&pred_block.terminator) {
                            if succ.target != source_block {
                                continue;
                            }
                            incoming_count += 1;
                            if !block_admits_chunk(pred_idx, spec.chunk_bytes) {
                                ok = false;
                                break;
                            }
                            let Some(binding) = succ
                                .structural_bindings
                                .iter()
                                .find(|b| b.semantic.parameter == place)
                            else {
                                ok = false;
                                break;
                            };
                            if !binding.indices.is_empty() {
                                ok = false;
                                break;
                            }
                            if let Some((_, arg_spec, _)) =
                                lookup_active(&active, binding.semantic.argument.place)
                            {
                                if arg_spec != spec || !binding.semantic.argument.path.is_empty() {
                                    ok = false;
                                    break;
                                }
                            } else {
                                // Memory-backed incoming argument: ensure readable offset-0 full projection.
                                if !argument_projects_whole_zero(
                                    source,
                                    &binding.semantic.argument,
                                    spec.total_bytes,
                                ) {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                    if incoming_count == 0 {
                        ok = false;
                    }
                }

                // Verify every mention of `place` across the entire function.
                if ok {
                    for &(_, b_u32, i_u32) in place_aliasing.mentions_of(place) {
                        let b_idx = b_u32 as usize;
                        if !block_admits_chunk(b_idx, spec.chunk_bytes) {
                            ok = false;
                            break;
                        }
                        if i_u32 == place_aliasing::TERMINATOR_MENTION_SITE {
                            if !terminator_admits_vector_place(
                                source,
                                target_env,
                                &source.blocks[b_idx].terminator,
                                place,
                                spec,
                                block_features[b_idx],
                                constraints,
                                |p| lookup_active(&active, p).map(|(_, s, k)| (s, k)),
                            ) {
                                ok = false;
                                break;
                            }
                            continue;
                        }
                        let inst = &source.blocks[b_idx].instructions[i_u32 as usize];
                        if is_defining_mention(kind, inst.operation, place, place_aliasing) {
                            continue;
                        }
                        if !instruction_admits_vector_place(
                            source,
                            target_env,
                            inst,
                            place,
                            spec,
                            block_features[b_idx],
                            constraints,
                            place_aliasing,
                            &has_view_length,
                            |p| lookup_active(&active, p).map(|(_, s, k)| (s, k)),
                        ) {
                            ok = false;
                            break;
                        }
                    }
                }

                if !ok {
                    active[i] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut places = Vec::new();
        let mut block_parameters = Vec::new();
        for (i, &(place, spec, kind)) in deduped.iter().enumerate() {
            if !active[i] {
                continue;
            }
            places.push((place, spec));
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
        places.sort_unstable_by_key(|&(place, _)| place);
        block_parameters.sort_unstable_by_key(|entry| (entry.source_block, entry.place));
        candidate_view_lengths
            .retain(|&(place, _)| places.binary_search_by_key(&place, |&(p, _)| p).is_ok());
        Self {
            places,
            block_parameters,
            view_lengths: candidate_view_lengths,
        }
    }
}

fn is_defining_mention(
    kind: CandidateKind,
    op: OperationId,
    place: PlaceId,
    place_aliasing: &PlaceAliasingFacts,
) -> bool {
    match kind {
        CandidateKind::PackedOp { def_op, .. }
        | CandidateKind::WrapperRecord { def_op, .. }
        | CandidateKind::WholeLeafCopy { def_op, .. }
        | CandidateKind::HomogeneousSplat { def_op, .. }
        | CandidateKind::Gpr64Pair { def_op, .. }
        | CandidateKind::ZeroedVector { def_op, .. }
        | CandidateKind::SharedRefAlias { def_op, .. } => op == def_op,
        CandidateKind::DeferredLocal { source_place, .. } => {
            place_aliasing.is_deferred_establish(op, place)
                || place_aliasing.is_deferred_store(op, place, source_place)
        }
        CandidateKind::BlockParameter { .. } | CandidateKind::EntryVector128 => false,
    }
}

fn packed_op_uses_zmm(kind: &LegalizedScalarInstructionKind, features: X86FeatureSet) -> bool {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FBin, PackedFloatTernaryOperation as FTern,
        PackedIntegerBinaryOperation as IBin, PackedIntegerTernaryOperation as ITern,
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only 512-bit packed operations require AVX-512"
    )]
    match kind {
        LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: FBin::AddF32x16 | FBin::MulF32x16,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatTernary {
            operation: FTern::FmaF32x16,
            ..
        } => features.contains(X86TargetFeature::Avx512f),
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            operation: ITern::UsdotAddU8I8x64ToI32x16,
            ..
        } => features.contains(X86TargetFeature::Avx512Vnni),
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only 512-bit packed integer binary operations require AVX-512"
            )]
            let req = match operation {
                IBin::WrappingAddU16x32
                | IBin::WrappingSubU16x32
                | IBin::WrappingMulU16x32
                | IBin::SaturatingAddU16x32
                | IBin::SaturatingSubU16x32
                | IBin::MinU16x32
                | IBin::MaxU16x32
                | IBin::WrappingAddI8x64
                | IBin::WrappingSubI8x64
                | IBin::SaturatingAddI8x64
                | IBin::SaturatingSubI8x64
                | IBin::MinI8x64
                | IBin::MaxI8x64 => Some(X86TargetFeature::Avx512bw),
                IBin::BitAndU16x32
                | IBin::BitOrU16x32
                | IBin::BitXorU16x32
                | IBin::BitAndI64x8
                | IBin::BitOrI64x8
                | IBin::BitXorI64x8
                | IBin::WrappingAddI64x8
                | IBin::WrappingSubI64x8
                | IBin::BitAndI8x64
                | IBin::BitOrI8x64
                | IBin::BitXorI8x64 => Some(X86TargetFeature::Avx512f),
                _ => None,
            };
            req.is_some_and(|feature| features.contains(feature))
        }
        _ => false,
    }
}

fn supports_materialize_zero(chunk_bytes: u32, constraints: &SelectedConstraintKeys) -> bool {
    let semantic = match chunk_bytes {
        16 => MachineSemanticKind::PackedMaterializeZero,
        32 => MachineSemanticKind::PackedMaterializeZero256,
        64 => MachineSemanticKind::PackedMaterializeZero512,
        _ => return false,
    };
    constraints.for_semantic(semantic).is_some()
}

fn supports_broadcast_gpr(
    chunk_bytes: u32,
    lane_bytes: u8,
    features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
) -> bool {
    match chunk_bytes {
        16 => constraints
            .for_semantic(MachineSemanticKind::PackedBroadcastGpr)
            .is_some(),
        32 => {
            features.contains(X86TargetFeature::Avx2)
                && constraints
                    .for_semantic(MachineSemanticKind::PackedBroadcastGpr256)
                    .is_some()
        }
        64 => {
            features.contains(X86TargetFeature::Avx512f)
                && (lane_bytes >= 4 || features.contains(X86TargetFeature::Avx512bw))
                && constraints
                    .for_semantic(MachineSemanticKind::PackedBroadcastGpr512)
                    .is_some()
        }
        _ => false,
    }
}

pub(super) fn argument_projects_vector_whole_zero(
    source: &NativeFunction<'_>,
    arg: &terminal_psi::StructuralArgument,
    expected_bytes: u32,
) -> bool {
    if argument_projects_whole_zero(source, arg, expected_bytes) {
        return true;
    }
    if matches!(
        arg.path.as_slice(),
        [terminal_psi::StructuralPathSegment::Referent]
    ) && let Some(root) =
        crate::instruction_selection::selection::reference_input::root_type(source, arg.place)
        && let Ok(decl) = source.geometry().declaration(root)
        && let terminal_psi::StructuralTypeShape::Reference {
            referent,
            access: StructuralAccess::SharedBorrow,
            ..
        } = decl.shape
        && source
            .geometry()
            .shape(referent)
            .is_ok_and(|s| s.byte_size == expected_bytes)
    {
        return true;
    }
    false
}

pub(super) fn argument_projects_whole_zero(
    source: &NativeFunction<'_>,
    arg: &terminal_psi::StructuralArgument,
    expected_bytes: u32,
) -> bool {
    let Some(root) =
        crate::instruction_selection::selection::reference_input::root_type(source, arg.place)
    else {
        return false;
    };
    let Some(geom) = crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
        root,
        crate::instruction_selection::selection::arrival_parameter_input::parameter(source, arg.place),
        &arg.path,
        source.geometry(),
    ) else {
        return false;
    };
    if !geom.readable
        || geom.byte_offset != 0
        || !geom.pointer_slots.is_empty()
        || !geom.elements.is_empty()
    {
        return false;
    }
    let Some((_, selected)) =
        terminal_semantics::canonical_static_projection(source.geometry().iter(), root, &arg.path)
    else {
        return false;
    };
    source
        .geometry()
        .shape(selected.id)
        .is_ok_and(|s| s.byte_size == expected_bytes)
}

fn terminator_structural_successors(
    terminator: &LegalizedScalarTerminator,
) -> Vec<&legalized_operations::LegalizedScalarSuccessor> {
    match terminator {
        LegalizedScalarTerminator::Jump { successor, .. } => vec![successor],
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![when_true, when_false],
        LegalizedScalarTerminator::StructuralCase { .. }
        | LegalizedScalarTerminator::Return(_)
        | LegalizedScalarTerminator::ReturnCleanup { .. }
        | LegalizedScalarTerminator::InvokeNoNormal { .. }
        | LegalizedScalarTerminator::ExternalCompletion { .. }
        | LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. } => Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn terminator_admits_vector_place(
    source: &NativeFunction<'_>,
    target_env: NativeTarget,
    terminator: &LegalizedScalarTerminator,
    place: PlaceId,
    spec: VectorSsaSpec,
    block_features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
    lookup: impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> bool {
    match terminator {
        LegalizedScalarTerminator::Jump { successor, .. } => {
            if !successor.cleanup_calls.is_empty() {
                return false;
            }
            successor_admits_vector_place(source, successor, place, spec, &lookup)
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            if !when_true.cleanup_calls.is_empty() || !when_false.cleanup_calls.is_empty() {
                return false;
            }
            successor_admits_vector_place(source, when_true, place, spec, &lookup)
                && successor_admits_vector_place(source, when_false, place, spec, &lookup)
        }
        LegalizedScalarTerminator::Return(ret) => {
            let legalized_operations::LegalizedScalarReturnValue::Structural {
                source: ref return_source,
                ..
            } = ret.value
            else {
                return false;
            };
            if return_source.place() != place {
                return false;
            }
            let Some(placement) = source.call_plan.result.as_ref() else {
                return false;
            };
            if placement.shape.byte_size != spec.total_bytes {
                return false;
            }
            if crate::instruction_selection::selection::aggregate_result_input::indirect_result(
                placement,
            )
            .is_some()
            {
                return true;
            }
            if placement.shape.class == calling_conventions::ValueClass::Vector128 {
                return spec.chunk_bytes == 16
                    && !placement.locations.is_empty()
                    && placement.locations.iter().all(|location| {
                        matches!(
                            location,
                            calling_conventions::ValueLocation::Register {
                                value_byte_offset,
                                byte_size: 16,
                                ..
                            } if value_byte_offset % 16 == 0
                                && value_byte_offset.checked_add(16).is_some_and(|end| end <= spec.total_bytes)
                        )
                    });
            }
            let supports_gpr_extract = constraints.packed_to_gpr64.is_some()
                && constraints.packed_high_to_gpr64.is_some()
                && (target_env.architecture != Architecture::X86_64
                    || block_features.contains(X86TargetFeature::Avx));
            supports_gpr_extract
                && spec.chunk_bytes == 16
                && !placement.locations.is_empty()
                && placement.locations.iter().all(|location| {
                    matches!(
                        location,
                        calling_conventions::ValueLocation::Register {
                            value_byte_offset,
                            byte_size: 8,
                            ..
                        } if value_byte_offset % 8 == 0
                            && value_byte_offset.checked_add(8).is_some_and(|end| end <= spec.total_bytes)
                    )
                })
        }
        LegalizedScalarTerminator::ReturnCleanup { .. }
        | LegalizedScalarTerminator::StructuralCase { .. }
        | LegalizedScalarTerminator::InvokeNoNormal { .. }
        | LegalizedScalarTerminator::ExternalCompletion { .. }
        | LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. } => false,
    }
}

fn successor_admits_vector_place(
    source: &NativeFunction<'_>,
    successor: &legalized_operations::LegalizedScalarSuccessor,
    place: PlaceId,
    spec: VectorSsaSpec,
    lookup: &impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> bool {
    for binding in &successor.structural_bindings {
        if binding.semantic.argument.place != place {
            continue;
        }
        if !binding.indices.is_empty()
            || !argument_projects_whole_zero(source, &binding.semantic.argument, spec.total_bytes)
        {
            return false;
        }
        let Some((param_spec, CandidateKind::BlockParameter { .. })) =
            lookup(binding.semantic.parameter)
        else {
            return false;
        };
        if param_spec != spec {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn instruction_admits_vector_place(
    source: &NativeFunction<'_>,
    target_env: NativeTarget,
    inst: &LegalizedScalarInstruction,
    place: PlaceId,
    spec: VectorSsaSpec,
    block_features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
    place_aliasing: &PlaceAliasingFacts,
    has_view_length: &impl Fn(PlaceId) -> bool,
    lookup: impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "fail closed on all other legalized instruction consumers"
    )]
    match &inst.kind {
        LegalizedScalarInstructionKind::ReleaseReference { .. }
        | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. } => true,

        LegalizedScalarInstructionKind::ElementViewLength {
            source: src,
            length_byte_offset,
            ..
        }
        | LegalizedScalarInstructionKind::ByteSequenceLength {
            source: src,
            length_byte_offset,
            ..
        } => {
            *length_byte_offset == 8
                && src.path.is_empty()
                && src.place == place
                && has_view_length(place)
        }

        LegalizedScalarInstructionKind::EstablishReference { result, .. }
        | LegalizedScalarInstructionKind::EstablishElementView { result, .. }
        | LegalizedScalarInstructionKind::ElementViewSubslice { result, .. }
        | LegalizedScalarInstructionKind::ByteSequenceSubslice { result, .. }
        | LegalizedScalarInstructionKind::ElementViewFixedArray { result, .. } => {
            if let Some((res_spec, CandidateKind::SharedRefAlias { source_place, .. })) =
                lookup(result.place)
            {
                source_place == place && res_spec == spec
            } else {
                false
            }
        }

        LegalizedScalarInstructionKind::EstablishRecord {
            result,
            fields,
            shape,
            ..
        } => {
            if result.place == place {
                return false;
            }
            if fields.len() != 1 || shape.byte_size != spec.total_bytes {
                return false;
            }
            let Some(record_fields) =
                crate::instruction_selection::selection::record_input::fields(source, inst)
            else {
                return false;
            };
            let [(offset, field_shape, _)] = record_fields.as_slice() else {
                return false;
            };
            if *offset != 0 || field_shape.byte_size != spec.total_bytes {
                return false;
            }
            lookup(result.place).is_some_and(|(res_spec, _)| res_spec == spec)
                && matches!(
                    &fields[0].value,
                    RecordFieldValue::Structural(arg)
                        if arg.place == place
                            && arg.access == StructuralAccess::Owned
                            && arg.path.is_empty()
                )
        }

        LegalizedScalarInstructionKind::StructuralLeafCopy {
            result,
            source: src,
            byte_offset,
            shape,
            indices,
            path,
            ..
        } => {
            result.place != place
                && *src == place
                && *byte_offset == 0
                && indices.is_empty()
                && lookup(result.place).is_some_and(|(res_spec, res_kind)| {
                    res_spec == spec
                        && (shape.byte_size == spec.total_bytes
                            || matches!(
                                res_kind,
                                CandidateKind::SharedRefAlias { source_place, .. }
                                    if source_place == place
                            ))
                })
                && matches!(
                    path,
                    operation_operands::structural_stores::StructuralCopyPath::Ordinary(p)
                        if p.is_empty()
                            || p.iter()
                                .all(|seg| matches!(seg, terminal_psi::StructuralPathSegment::Field(_)))
                )
        }

        LegalizedScalarInstructionKind::StoreStructuralField {
            streaming,
            destination,
            value,
            shape,
            indices,
            ..
        } => {
            if *streaming || *value != place || destination.place() == place {
                return false;
            }
            if shape.byte_size != spec.total_bytes {
                return false;
            }
            if place_aliasing.is_deferred_store(inst.operation, destination.place(), place) {
                return indices.is_empty()
                    && lookup(destination.place()).is_some_and(|(dst_spec, _)| dst_spec == spec);
            }
            // Non-deferred store into a memory-backed place / slice (`store_slice` / `store`):
            // allowed as long as `destination` is NOT itself a promoted vector SSA place.
            lookup(destination.place()).is_none()
        }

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
            result.place != place
                && packed_op_admits_vector_input(
                    source,
                    target_env,
                    inst,
                    input,
                    place,
                    spec,
                    block_features,
                    constraints,
                )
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
                && (left.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        left,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (right.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        right,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
        }

        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result, a, b, c, ..
        }
        | LegalizedScalarInstructionKind::PackedFloatTernary {
            result, a, b, c, ..
        } => {
            result.place != place
                && (a.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        a,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (b.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        b,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (c.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        c,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
        }

        LegalizedScalarInstructionKind::Call(call) => {
            if spec.total_bytes != 16 || spec.chunk_bytes != 16 {
                return false;
            }
            if call
                .structural_result
                .as_ref()
                .is_some_and(|result| result.place == place)
            {
                return false;
            }
            if call.descriptor_origins.iter().any(|origin| match origin {
                target_vocabulary::LegalizedDescriptorOrigin::Argument {
                    source: origin_argument,
                    ..
                } => origin_argument.place == place,
                target_vocabulary::LegalizedDescriptorOrigin::Literal {
                    place: origin_place,
                    ..
                } => *origin_place == place,
                target_vocabulary::LegalizedDescriptorOrigin::Empty
                | target_vocabulary::LegalizedDescriptorOrigin::Opaque => false,
            }) {
                return false;
            }
            let mut matched_argument = false;
            for (argument_index, argument) in call.arguments.iter().enumerate() {
                let target_vocabulary::LegalizedScalarArgument::Structural {
                    semantic,
                    target,
                    indices,
                } = argument
                else {
                    continue;
                };
                if semantic.place != place && target.place != place {
                    continue;
                }
                matched_argument = true;
                if semantic.place != place
                    || target.place != place
                    || semantic.access != StructuralAccess::Owned
                    || target.access != StructuralAccess::Owned
                    || !semantic.path.is_empty()
                    || !target.path.is_empty()
                    || !indices.is_empty()
                    || target.source_byte_offset != 0
                    || target.shape.byte_size != 16
                    || target.destination.shape.byte_size != 16
                    || target.destination.shape.class != calling_conventions::ValueClass::Vector128
                    || target.shape.alignment != target.destination.shape.alignment
                    || !matches!(
                        target.source,
                        target_vocabulary::TargetStructuralArgumentSource::StructuralHome { .. }
                            | target_vocabulary::TargetStructuralArgumentSource::BlockParameter { .. }
                            | target_vocabulary::TargetStructuralArgumentSource::Placement(_)
                    )
                    || !matches!(
                        target.destination.locations.as_slice(),
                        [calling_conventions::ValueLocation::Register {
                            value_byte_offset: 0,
                            byte_size: 16,
                            ..
                        }]
                    )
                    || call.access_bindings.iter().any(|binding| {
                        usize::try_from(binding.argument_index) == Ok(argument_index)
                    })
                {
                    return false;
                }
            }
            matched_argument
        }

        // Fail closed on every other consumer (calls, mutable borrows, partial reads,
        // element projections, foreign calls, atomics, etc.).
        LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
        | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. } => {
            let Some((read_place, byte_offset, pointer_slots)) =
                crate::instruction_selection::selection::primitive_local_input::read_geometry(
                    source, inst,
                )
            else {
                return false;
            };
            let indices_empty =
                if let LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. } =
                    &inst.kind
                {
                    indices.is_empty()
                } else {
                    true
                };
            let Some(def) = inst.result else {
                return false;
            };
            let Some(shape) =
                calling_conventions::terminal_layout::register_storage_shape(def.scalar_type)
            else {
                return false;
            };
            let Some(codec) =
                crate::instruction_selection::selection::primitive_local_input::read_storage_codec(
                    source, inst,
                )
            else {
                return false;
            };
            let Some(canonical) =
                runtime_abi::ScalarStorageCodec::from_scalar(def.scalar_type.as_checking())
            else {
                return false;
            };
            if codec != canonical || matches!(codec.byte_size(), 3 | 5 | 6 | 7) {
                return false;
            }
            let chunk_index = byte_offset / spec.chunk_bytes;
            let offset_in_chunk = byte_offset % spec.chunk_bytes;
            let has_store = match spec.chunk_bytes {
                16 => constraints.packed_store_128.is_some(),
                32 => constraints.packed_store_256.is_some(),
                64 => constraints.packed_store_512.is_some(),
                _ => false,
            };
            read_place == place
                && pointer_slots.is_empty()
                && indices_empty
                && has_store
                && usize::try_from(chunk_index).is_ok_and(|idx| idx < spec.chunk_count())
                && offset_in_chunk
                    .checked_add(shape.byte_size)
                    .is_some_and(|end| end <= spec.chunk_bytes)
                && crate::instruction_selection::selection::scalar_call_abi::load_transfer(
                    constraints,
                    shape.byte_size,
                    offset_in_chunk,
                )
                .and_then(|(_, key)| key)
                .is_some()
        }

        _ => false,
    }
}

fn packed_op_admits_vector_input(
    source: &NativeFunction<'_>,
    target_env: NativeTarget,
    inst: &LegalizedScalarInstruction,
    arg: &terminal_psi::StructuralArgument,
    place: PlaceId,
    spec: VectorSsaSpec,
    block_features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
) -> bool {
    if arg.place != place || arg.access != StructuralAccess::SharedBorrow {
        return false;
    }
    if !argument_projects_vector_whole_zero(source, arg, spec.total_bytes) {
        return false;
    }
    if is_int256_op(&inst.kind) {
        // 64B ZMM ops expect 64B chunks; AVX2 ops expect 32B chunks except
        // 16B-input widen/concat/f16 ops (16B chunks), MovemaskU8x32 (32B when
        // `packed_movemask_u8x32_reg` is present, else 16B), and memory-only ops.
        let uses_zmm = packed_op_uses_zmm(&inst.kind, block_features);
        if uses_zmm {
            return spec.chunk_bytes == 64;
        }
        if constraints.packed_load_256.is_some() {
            return avx2_packed_input_chunk_bytes(
                &inst.kind,
                constraints.packed_movemask_u8x32_reg.is_some(),
            ) == Some(spec.chunk_bytes);
        }
        let has_widen_high_u8x16 = constraints
            .for_semantic(MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg)
            .is_some();
        if matches!(
            inst.kind,
            LegalizedScalarInstructionKind::PackedIntegerUnary {
                operation: semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x8ToI32x8,
                ..
            } | LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: semantic_vocabulary::PackedIntegerBinaryOperation::PermuteVarI32x8
                    | semantic_vocabulary::PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16,
                ..
            }
        ) || (!has_widen_high_u8x16
            && matches!(
                inst.kind,
                LegalizedScalarInstructionKind::PackedIntegerUnary {
                    operation: semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x16ToI16x16
                        | semantic_vocabulary::PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16
                        | semantic_vocabulary::PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16,
                    ..
                }
            ))
            || (matches!(
                inst.kind,
                LegalizedScalarInstructionKind::PackedFloatUnary {
                    operation: semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x8ToF32x8,
                    ..
                }
            ) && constraints
                .for_semantic(MachineSemanticKind::PackedConvertF16x8ToF32x8Reg)
                .is_none())
        {
            return false;
        }
        return spec.chunk_bytes == 16;
    }
    if is_f32x8_op(&inst.kind) {
        let uses_zmm = packed_op_uses_zmm(&inst.kind, block_features);
        if uses_zmm {
            return spec.chunk_bytes == 64;
        }
        if constraints.packed_load_256.is_some() {
            return avx2_packed_input_chunk_bytes(
                &inst.kind,
                constraints.packed_movemask_u8x32_reg.is_some(),
            ) == Some(spec.chunk_bytes);
        }
        return spec.chunk_bytes == 16
            && !matches!(
                inst.kind,
                LegalizedScalarInstructionKind::PackedFloatUnary {
                    operation: semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8
                        | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8,
                    ..
                }
            );
    }
    // 128-bit packed op in `packed_integer.rs`:
    spec.total_bytes == 16
        && spec.chunk_bytes == 16
        && super::scalars::packed_primitive_map::packed_consumer_admits_vector(
            source,
            inst,
            place,
            16,
            constraints,
            target_env,
        )
}

pub(crate) fn vector_scalar_type(chunk_bytes: u32) -> Result<ScalarType, SelectedInstructionError> {
    let bits = u16::try_from(chunk_bytes.saturating_mul(8))
        .map_err(|_| SelectedInstructionError::custody())?;
    let int_ty = IntegerType::new(IntegerSign::Unsigned, bits)
        .map_err(|_| SelectedInstructionError::custody())?;
    Ok(ScalarType::Integer(int_ty))
}

pub(crate) fn alloc_vector_register(
    builder: &mut Builder<'_>,
    key: RegisterConstraintKey,
    operand_index: usize,
    width_bits: u16,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let instruction = selected_instructions::SelectedInstructionId(
        builder
            .instructions
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let constraint_row = builder
        .catalog
        .catalog()
        .constraint(key)
        .ok_or(SelectedInstructionError::MissingConstraint(key))?;
    let class = constraint_row
        .operands
        .get(operand_index)
        .ok_or_else(SelectedInstructionError::custody)?
        .class;
    let id = VirtualRegisterId(
        builder
            .registers
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let scalar_type = ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, width_bits)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let operand = u16::try_from(operand_index).map_err(|_| SelectedInstructionError::custody())?;
    builder.registers.push(VirtualRegister {
        id,
        scalar_type,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

pub(crate) fn emit_load_into_packed_vectors(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    prov: SelectedInstructionProvenance,
    from: CopyEnd<'_>,
    dest_place: PlaceId,
    spec: VectorSsaSpec,
) -> Result<(), SelectedInstructionError> {
    let (load_key, width_bits) = match spec.chunk_bytes {
        16 => (
            builder.constraints.packed_load_128.ok_or_else(invalid)?,
            128u16,
        ),
        32 => (
            builder.constraints.packed_load_256.ok_or_else(invalid)?,
            256u16,
        ),
        64 => (
            builder.constraints.packed_load_512.ok_or_else(invalid)?,
            512u16,
        ),
        _ => return Err(invalid()),
    };
    for chunk_idx in 0..spec.chunk_count() {
        let cursor = (chunk_idx as u32) * spec.chunk_bytes;
        let offset = from
            .byte_offset
            .checked_add(cursor)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (input, displacement) = if admits_memory_displacement(builder, offset, spec.chunk_bytes)
        {
            (from.pointer, offset)
        } else {
            displaced_memory_pointer(
                builder,
                from.place,
                from.pointer,
                offset,
                spec.chunk_bytes,
                prov.clone(),
            )?
        };
        let value = alloc_vector_register(builder, load_key, 1, width_bits)?;
        record_copy_end_memory(builder, origin, &from, cursor, spec.chunk_bytes, false)?;
        let load_kind = match spec.chunk_bytes {
            16 => SelectedInstructionKind::PackedLoad128 {
                byte_offset: displacement,
            },
            32 => SelectedInstructionKind::PackedLoad256 {
                byte_offset: displacement,
            },
            64 => SelectedInstructionKind::PackedLoad512 {
                byte_offset: displacement,
            },
            _ => return Err(invalid()),
        };
        builder.emit(load_kind, load_key, &[input, value], prov.clone())?;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, spec.chunk_bytes, value);
    }
    Ok(())
}

pub(crate) fn emit_store_from_packed_vectors(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    prov: SelectedInstructionProvenance,
    src_place: PlaceId,
    to: &CopyEnd<'_>,
    byte_size: u32,
) -> Result<bool, SelectedInstructionError> {
    let mut chunks = [PackedVectorChunk {
        place: src_place,
        byte_offset: 0,
        byte_width: 0,
        register: VirtualRegisterId(0),
    }; MAX_VECTOR_CHUNKS];
    let mut chunk_len = 0usize;
    for &chunk in &builder.transport.packed_vectors {
        if chunk.place == src_place {
            if chunk_len >= MAX_VECTOR_CHUNKS {
                return Err(invalid());
            }
            chunks[chunk_len] = chunk;
            chunk_len += 1;
        }
    }
    if chunk_len == 0 {
        return Ok(false);
    }
    chunks[..chunk_len].sort_unstable_by_key(|c| c.byte_offset);
    let mut covered = 0u32;
    for chunk in &chunks[..chunk_len] {
        if chunk.byte_offset != covered {
            return Err(invalid());
        }
        covered = covered.checked_add(chunk.byte_width).ok_or_else(invalid)?;
    }
    if covered != byte_size {
        return Err(invalid());
    }
    for chunk in &chunks[..chunk_len] {
        let store_key = match chunk.byte_width {
            16 => builder.constraints.packed_store_128.ok_or_else(invalid)?,
            32 => builder.constraints.packed_store_256.ok_or_else(invalid)?,
            64 => builder.constraints.packed_store_512.ok_or_else(invalid)?,
            _ => return Err(invalid()),
        };
        let offset = to
            .byte_offset
            .checked_add(chunk.byte_offset)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (output, displacement) =
            if admits_memory_displacement(builder, offset, chunk.byte_width) {
                (to.pointer, offset)
            } else {
                displaced_memory_pointer(
                    builder,
                    to.place,
                    to.pointer,
                    offset,
                    chunk.byte_width,
                    prov.clone(),
                )?
            };
        record_copy_end_memory(
            builder,
            origin,
            to,
            chunk.byte_offset,
            chunk.byte_width,
            true,
        )?;
        let store_kind = match chunk.byte_width {
            16 => SelectedInstructionKind::PackedStore128 {
                byte_offset: displacement,
            },
            32 => SelectedInstructionKind::PackedStore256 {
                byte_offset: displacement,
            },
            64 => SelectedInstructionKind::PackedStore512 {
                byte_offset: displacement,
            },
            _ => return Err(invalid()),
        };
        builder.emit(
            store_kind,
            store_key,
            &[output, chunk.register],
            prov.clone(),
        )?;
    }
    Ok(true)
}

pub(crate) fn emit_splat_into_packed_vectors(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    dest_place: PlaceId,
    spec: VectorSsaSpec,
    element_value: ValueId,
    expected_element: semantic_vocabulary::ClosedScalarType,
    lane_bytes: u8,
) -> Result<bool, SelectedInstructionError> {
    let Some((_, gpr_vreg, _, actual_element)) =
        builder.resolve_or_materialize_gpr(element_value)?
    else {
        return Ok(false);
    };
    if actual_element != expected_element {
        return Err(SelectedInstructionError::custody());
    }
    let (semantic, kind, width_bits) = match spec.chunk_bytes {
        16 => (
            MachineSemanticKind::PackedBroadcastGpr,
            SelectedInstructionKind::PackedBroadcastGpr {
                lane_bytes,
                half_width: false,
            },
            128u16,
        ),
        32 => (
            MachineSemanticKind::PackedBroadcastGpr256,
            SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes },
            256u16,
        ),
        64 => (
            MachineSemanticKind::PackedBroadcastGpr512,
            SelectedInstructionKind::PackedBroadcastGpr512 { lane_bytes },
            512u16,
        ),
        _ => return Err(invalid()),
    };
    let Some(bcast_key) = builder.constraints.for_semantic(semantic) else {
        return Ok(false);
    };
    let value = alloc_vector_register(builder, bcast_key, 1, width_bits)?;
    builder.emit(kind, bcast_key, &[gpr_vreg, value], provenance(row))?;
    for chunk_idx in 0..spec.chunk_count() {
        let cursor = (chunk_idx as u32) * spec.chunk_bytes;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, spec.chunk_bytes, value);
    }
    Ok(true)
}

pub(crate) fn emit_splat_into_stack_slot(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    destination_place: PlaceId,
    destination_pointer: VirtualRegisterId,
    storage: calling_conventions::terminal_layout::ScalarArrayStorage,
    elements: &[ValueId],
) -> Result<bool, SelectedInstructionError> {
    if !builder.allow_vector128_copy
        || !matches!(
            builder.environment.target().architecture,
            Architecture::Aarch64 | Architecture::X86_64
        )
    {
        return Ok(false);
    }
    let shape = storage.shape();
    if elements.len() < 2 || !elements.iter().all(|&element| element == elements[0]) {
        return Ok(false);
    }
    let Some((0, lane_bytes)) = storage.element_offset(0) else {
        return Ok(false);
    };
    let half_width = match (shape.byte_size, lane_bytes) {
        (8, 1 | 2) => true,
        (16 | 32 | 64, 1 | 2 | 4 | 8) => false,
        _ => return Ok(false),
    };
    if u32::try_from(elements.len())
        .ok()
        .and_then(|count| count.checked_mul(u32::from(lane_bytes)))
        != Some(shape.byte_size)
        || !(0..elements.len()).all(|ordinal| {
            storage.element_offset(ordinal)
                == Some(((ordinal as u32) * u32::from(lane_bytes), lane_bytes))
        })
    {
        return Ok(false);
    }
    let element_value = elements[0];
    if builder.resolve_wide(element_value).is_some() {
        return Ok(false);
    }
    let Some(broadcast_key) = builder
        .constraints
        .for_semantic(MachineSemanticKind::PackedBroadcastGpr)
    else {
        return Ok(false);
    };
    let (chunk_bytes, store_key) = if half_width {
        let Some(store_key) = builder.constraints.packed_store_64 else {
            return Ok(false);
        };
        (8u32, store_key)
    } else {
        let Some(store_key) = builder.constraints.packed_store_128 else {
            return Ok(false);
        };
        (16u32, store_key)
    };
    let Some((_, gpr_register, _, actual_element)) =
        builder.resolve_or_materialize_gpr(element_value)?
    else {
        return Ok(false);
    };
    if actual_element != storage.element() {
        return Err(SelectedInstructionError::custody());
    }
    let broadcast_register = alloc_vector_register(builder, broadcast_key, 1, 128)?;
    builder.emit(
        SelectedInstructionKind::PackedBroadcastGpr {
            lane_bytes,
            half_width,
        },
        broadcast_key,
        &[gpr_register, broadcast_register],
        super::operation_provenance(row, vec![element_value]),
    )?;
    let mut chunk_offset = 0u32;
    while chunk_offset < shape.byte_size {
        let (store_pointer, displacement) =
            if admits_memory_displacement(builder, chunk_offset, chunk_bytes) {
                (destination_pointer, chunk_offset)
            } else {
                displaced_memory_pointer(
                    builder,
                    destination_place,
                    destination_pointer,
                    chunk_offset,
                    chunk_bytes,
                    SelectedInstructionProvenance::default(),
                )?
            };
        super::memory(
            builder,
            row,
            destination_place,
            chunk_offset,
            chunk_bytes,
            SelectedMemoryAccessRole::WritePlace,
        )?;
        let store_kind = if half_width {
            SelectedInstructionKind::PackedStore64 {
                byte_offset: displacement,
            }
        } else {
            SelectedInstructionKind::PackedStore128 {
                byte_offset: displacement,
            }
        };
        builder.emit(
            store_kind,
            store_key,
            &[store_pointer, broadcast_register],
            SelectedInstructionProvenance::default(),
        )?;
        chunk_offset += chunk_bytes;
    }
    Ok(true)
}

pub(crate) fn emit_gpr64_pair_into_packed_vectors(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    dest_place: PlaceId,
    spec: VectorSsaSpec,
    elements: &[ValueId],
) -> Result<bool, SelectedInstructionError> {
    let chunk_count = spec.chunk_count();
    if spec.chunk_bytes != 16 || elements.len() != chunk_count * 2 {
        return Ok(false);
    }
    let Some(pair_key) = builder.constraints.packed_from_gpr64_pair else {
        return Ok(false);
    };
    let zext_key = builder.constraints.packed_from_gpr64_zero_extend;
    let mut gpr_pairs = [(VirtualRegisterId(0), VirtualRegisterId(0)); MAX_VECTOR_CHUNKS];
    for (chunk_idx, pair) in gpr_pairs.iter_mut().take(chunk_count).enumerate() {
        let Some((_, lo_vreg, _, _)) =
            builder.resolve_or_materialize_gpr(elements[chunk_idx * 2])?
        else {
            return Ok(false);
        };
        let Some((_, hi_vreg, _, _)) =
            builder.resolve_or_materialize_gpr(elements[chunk_idx * 2 + 1])?
        else {
            return Ok(false);
        };
        *pair = (lo_vreg, hi_vreg);
    }
    for (chunk_idx, &(lo_vreg, hi_vreg)) in gpr_pairs.iter().take(chunk_count).enumerate() {
        let prov = if chunk_idx == 0 {
            provenance(row)
        } else {
            SelectedInstructionProvenance::default()
        };
        let hi_is_const_zero = zext_key.is_some()
            && builder
                .registers
                .get(hi_vreg.0 as usize)
                .is_some_and(|reg| {
                    !reg.origin.is_entry_defined()
                        && !matches!(
                            reg.origin,
                            selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
                        )
                })
            && builder.instructions.iter().rev().any(|inst| {
                inst.operands.len() == 1
                    && inst.operands[0].virtual_register == hi_vreg
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(0)
                                | semantic_vocabulary::IntegerValue::Signed(0),
                        }
                    )
            });
        let value = if let Some(zkey) = zext_key
            && hi_is_const_zero
        {
            let dst = alloc_vector_register(builder, zkey, 1, 128)?;
            builder.emit(
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                zkey,
                &[lo_vreg, dst],
                prov,
            )?;
            dst
        } else {
            let dst = alloc_vector_register(builder, pair_key, 2, 128)?;
            builder.emit(
                SelectedInstructionKind::PackedFromGpr64Pair,
                pair_key,
                &[lo_vreg, hi_vreg, dst],
                prov,
            )?;
            dst
        };
        let cursor = (chunk_idx as u32) * 16;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, 16, value);
    }
    Ok(true)
}

pub(crate) fn emit_zero_into_packed_vectors(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    dest_place: PlaceId,
    spec: VectorSsaSpec,
) -> Result<bool, SelectedInstructionError> {
    let (semantic, kind, width_bits) = match spec.chunk_bytes {
        16 => (
            MachineSemanticKind::PackedMaterializeZero,
            SelectedInstructionKind::PackedMaterializeZero,
            128u16,
        ),
        32 => (
            MachineSemanticKind::PackedMaterializeZero256,
            SelectedInstructionKind::PackedMaterializeZero256,
            256u16,
        ),
        64 => (
            MachineSemanticKind::PackedMaterializeZero512,
            SelectedInstructionKind::PackedMaterializeZero512,
            512u16,
        ),
        _ => return Err(invalid()),
    };
    let Some(zero_key) = builder.constraints.for_semantic(semantic) else {
        return Ok(false);
    };
    let value = alloc_vector_register(builder, zero_key, 0, width_bits)?;
    builder.emit(kind, zero_key, &[value], provenance(row))?;
    for chunk_idx in 0..spec.chunk_count() {
        let cursor = (chunk_idx as u32) * spec.chunk_bytes;
        builder
            .transport
            .push_packed_vector(dest_place, cursor, spec.chunk_bytes, value);
    }
    Ok(true)
}

pub(crate) fn load_chunks_from_memory(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    prov: SelectedInstructionProvenance,
    src_place: PlaceId,
    pointer: VirtualRegisterId,
    base_offset: u32,
    spec: VectorSsaSpec,
) -> Result<[VirtualRegisterId; MAX_VECTOR_CHUNKS], SelectedInstructionError> {
    let (load_key, width_bits) = match spec.chunk_bytes {
        16 => (
            builder.constraints.packed_load_128.ok_or_else(invalid)?,
            128u16,
        ),
        32 => (
            builder.constraints.packed_load_256.ok_or_else(invalid)?,
            256u16,
        ),
        64 => (
            builder.constraints.packed_load_512.ok_or_else(invalid)?,
            512u16,
        ),
        _ => return Err(invalid()),
    };
    let mut regs = [VirtualRegisterId(0); MAX_VECTOR_CHUNKS];
    for (chunk_idx, slot) in regs.iter_mut().take(spec.chunk_count()).enumerate() {
        let cursor = (chunk_idx as u32) * spec.chunk_bytes;
        let offset = base_offset
            .checked_add(cursor)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (input, displacement) = if admits_memory_displacement(builder, offset, spec.chunk_bytes)
        {
            (pointer, offset)
        } else {
            displaced_memory_pointer(
                builder,
                src_place,
                pointer,
                offset,
                spec.chunk_bytes,
                prov.clone(),
            )?
        };
        let value = alloc_vector_register(builder, load_key, 1, width_bits)?;
        super::memory_at_origin(
            builder,
            origin,
            src_place,
            offset,
            spec.chunk_bytes,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        let load_kind = match spec.chunk_bytes {
            16 => SelectedInstructionKind::PackedLoad128 {
                byte_offset: displacement,
            },
            32 => SelectedInstructionKind::PackedLoad256 {
                byte_offset: displacement,
            },
            64 => SelectedInstructionKind::PackedLoad512 {
                byte_offset: displacement,
            },
            _ => return Err(invalid()),
        };
        builder.emit(load_kind, load_key, &[input, value], prov.clone())?;
        *slot = value;
    }
    Ok(regs)
}

fn avx2_packed_input_chunk_bytes(
    kind: &LegalizedScalarInstructionKind,
    has_movemask_u8x32_reg: bool,
) -> Option<u32> {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FloatBinary, PackedFloatUnaryOperation as FloatUnary,
        PackedIntegerBinaryOperation as IntBinary, PackedIntegerUnaryOperation as IntUnary,
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "callers guard with is_int256_op or is_f32x8_op and None fails closed"
    )]
    match kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            operation: IntBinary::BroadcastPairI16x4ToI16x16,
            ..
        }
        | LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntUnary::WidenU8x8ToI32x8,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: FloatUnary::SplatF32x8,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: FloatBinary::ConcatPairF32x4ToF32x8,
            ..
        } => None,
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: FloatUnary::ConvertF16x8ToF32x8,
            ..
        }
        | LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntUnary::WidenU8x16ToI16x16 | IntUnary::WidenI16x8ToI32x8,
            ..
        }
        | LegalizedScalarInstructionKind::PackedIntegerBinary {
            operation:
                IntBinary::ConcatPairI16x8ToI16x16
                | IntBinary::ConcatPairU8x16ToU8x32
                | IntBinary::ConcatPairI32x4ToI32x8,
            ..
        } => Some(16),
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntUnary::MovemaskU8x32,
            ..
        } => Some(if has_movemask_u8x32_reg { 32 } else { 16 }),
        LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
        | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
        | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
        | LegalizedScalarInstructionKind::PackedFloatTernary { .. } => Some(32),
        _ => None,
    }
}

fn record_copy_end_memory(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    end: &CopyEnd<'_>,
    cursor: u32,
    width: u32,
    write: bool,
) -> Result<(), SelectedInstructionError> {
    let offset = end
        .byte_offset
        .checked_add(cursor)
        .ok_or_else(SelectedInstructionError::custody)?;
    footprint_at_origin(
        builder,
        origin,
        end.place,
        offset,
        width,
        end.elements,
        if write {
            Written::Structural
        } else {
            Written::None
        },
    )
}

#[cfg(test)]
mod tests {
    use super::avx2_packed_input_chunk_bytes;
    use legalized_operations::LegalizedScalarInstructionKind;
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FloatBinary, PackedFloatUnaryOperation as FloatUnary,
        PackedIntegerBinaryOperation as IntBinary, PackedIntegerUnaryOperation as IntUnary,
        PlaceId, StructuralTypeId,
    };
    use terminal_psi::{
        StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
    };

    fn dummy_arg() -> StructuralArgument {
        StructuralArgument {
            place: PlaceId::new(1).expect("nonzero place"),
            access: StructuralAccess::SharedBorrow,
            path: Vec::new(),
        }
    }

    fn dummy_result() -> StructuralOperationResult {
        StructuralOperationResult {
            place: PlaceId::new(2).expect("nonzero place"),
            structural_type: StructuralTypeId::new(1).expect("nonzero type"),
            multiplicity: StructuralMultiplicity::Unrestricted,
            claims: Vec::new(),
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
        }
    }

    #[test]
    fn avx2_packed_input_chunk_bytes_matches_consumer_width() {
        let bit_and_i64x4 = LegalizedScalarInstructionKind::PackedIntegerBinary {
            result: dummy_result(),
            operation: IntBinary::BitAndI64x4,
            left: dummy_arg(),
            right: dummy_arg(),
        };
        assert_eq!(
            avx2_packed_input_chunk_bytes(&bit_and_i64x4, true),
            Some(32)
        );
        assert_ne!(
            avx2_packed_input_chunk_bytes(&bit_and_i64x4, true),
            Some(16)
        );

        let widen_u8x16 = LegalizedScalarInstructionKind::PackedIntegerUnary {
            result: dummy_result(),
            operation: IntUnary::WidenU8x16ToI16x16,
            source: dummy_arg(),
        };
        assert_eq!(avx2_packed_input_chunk_bytes(&widen_u8x16, true), Some(16));

        let concat_u8 = LegalizedScalarInstructionKind::PackedIntegerBinary {
            result: dummy_result(),
            operation: IntBinary::ConcatPairU8x16ToU8x32,
            left: dummy_arg(),
            right: dummy_arg(),
        };
        assert_eq!(avx2_packed_input_chunk_bytes(&concat_u8, true), Some(16));

        let f16_to_f32 = LegalizedScalarInstructionKind::PackedFloatUnary {
            result: dummy_result(),
            operation: FloatUnary::ConvertF16x8ToF32x8,
            source: dummy_arg(),
        };
        assert_eq!(avx2_packed_input_chunk_bytes(&f16_to_f32, true), Some(16));

        let movemask = LegalizedScalarInstructionKind::PackedIntegerUnary {
            result: dummy_result(),
            operation: IntUnary::MovemaskU8x32,
            source: dummy_arg(),
        };
        assert_eq!(avx2_packed_input_chunk_bytes(&movemask, true), Some(32));
        assert_eq!(avx2_packed_input_chunk_bytes(&movemask, false), Some(16));

        for memory_only in [
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                result: dummy_result(),
                operation: IntBinary::BroadcastPairI16x4ToI16x16,
                left: dummy_arg(),
                right: dummy_arg(),
            },
            LegalizedScalarInstructionKind::PackedIntegerUnary {
                result: dummy_result(),
                operation: IntUnary::WidenU8x8ToI32x8,
                source: dummy_arg(),
            },
            LegalizedScalarInstructionKind::PackedFloatUnary {
                result: dummy_result(),
                operation: FloatUnary::SplatF32x8,
                source: dummy_arg(),
            },
            LegalizedScalarInstructionKind::PackedFloatBinary {
                result: dummy_result(),
                operation: FloatBinary::ConcatPairF32x4ToF32x8,
                left: dummy_arg(),
                right: dummy_arg(),
            },
        ] {
            assert_eq!(avx2_packed_input_chunk_bytes(&memory_only, true), None);
        }
    }
}
