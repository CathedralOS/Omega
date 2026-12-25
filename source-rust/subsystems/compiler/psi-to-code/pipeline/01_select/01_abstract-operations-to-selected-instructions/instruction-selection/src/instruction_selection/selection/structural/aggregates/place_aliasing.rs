// Conservative immutable aggregate place-aliasing analysis for Stage 05 instruction selection,
// identifying places that can reuse existing pointers, live in register fragments, skip dead zero-fills,
// or construct directly into an indirect return buffer.

use crate::instruction_selection::native_geometry::NativeFunction;
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstruction,
    LegalizedScalarInstructionKind as Kind, LegalizedScalarTerminator,
};
use semantic_vocabulary::{OperationId, PlaceId, StructuralTypeId};
use terminal_psi::{
    RecordFieldValue, StructuralAccess, StructuralMultiplicity, StructuralOperationResult,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DeferredLocalAlias {
    dest: PlaceId,             // Structural local whose sole write is `store_op`.
    establish_op: OperationId, // `EstablishStructuralLocal` / `EstablishZeroedStructural` skipped at lowering.
    store_op: OperationId, // Full-extent `StoreStructuralField` that binds `dest` to `source`'s pointer.
    source: PlaceId,       // Immutable pointer-backed place whose address `dest` aliases.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DirectZeroStore {
    zeroed_place: PlaceId, // All-zero temporary place whose stack home is elided.
    establish_op: OperationId, // `EstablishZeroedStructural` or empty `EstablishRecord` skipped at lowering.
    store_op: OperationId, // Sole same-block `StoreStructuralField` that zeroes its destination directly.
}

// Sentinel `inst_idx` in `PlaceMentionIndex` so terminator mentions sort after all real instruction indices in a block.
pub(crate) const TERMINATOR_MENTION_SITE: u32 = u32::MAX;

#[derive(Debug, Default)]
struct PlaceMentionIndex {
    entries: Vec<(PlaceId, u32, u32)>, // Sorted, deduped `(place, block_idx, inst_idx)` mentions; `TERMINATOR_MENTION_SITE` marks terminators.
    opaque_sites: Vec<(u32, u32)>, // `(block_idx, inst_idx)` for instructions whose mentioned places are not enumerated and conservatively alias all places.
}

impl PlaceMentionIndex {
    fn build(source: &NativeFunction<'_>) -> Self {
        let mut entries: Vec<(PlaceId, u32, u32)> = Vec::new();
        let mut opaque_sites: Vec<(u32, u32)> = Vec::new();
        for (block_index, block) in source.blocks.iter().enumerate() {
            let block_u32 = block_index as u32;
            for (inst_index, row) in block.instructions.iter().enumerate() {
                let inst_u32 = inst_index as u32;
                let exact = for_each_instruction_place(row, |place| {
                    entries.push((place, block_u32, inst_u32));
                });
                if !exact {
                    opaque_sites.push((block_u32, inst_u32));
                }
            }
            for_each_terminator_place(&block.terminator, |place| {
                entries.push((place, block_u32, TERMINATOR_MENTION_SITE));
            });
        }
        if entries.len() > 1 {
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
        }
        Self {
            entries,
            opaque_sites,
        }
    }

    fn mentions_of(&self, place: PlaceId) -> &[(PlaceId, u32, u32)] {
        let start = self
            .entries
            .partition_point(|&(entry_place, _, _)| entry_place < place);
        let len =
            self.entries[start..].partition_point(|&(entry_place, _, _)| entry_place == place);
        &self.entries[start..start + len]
    }
}

#[derive(Debug, Default)]
pub(crate) struct PlaceAliasingFacts {
    /// Places that may be mutated, mutably borrowed, carry claims/qualifications,
    /// or participate in block-parameter/foreign-call/opaque-storage operations.
    mutated: Vec<PlaceId>,
    /// Places that have at least one use requiring a memory address (borrowed call,
    /// `EstablishReference`, `StructuralCase`, indirect return, sub-field path read,
    /// or `deferred_locals` source/destination) and therefore cannot live solely in
    /// `Transport.fragments`.
    needs_memory_home: Vec<PlaceId>,
    /// Structural locals established in a block whose sole write across the entire
    /// function is a full-extent `StoreStructuralField` from an immutable
    /// pointer-backed source in the same block, with no intervening mentions.
    deferred_locals: Vec<DeferredLocalAlias>,
    /// `(establish_op, dest)` pairs for `EstablishStructuralLocal` /
    /// `EstablishZeroedStructural` whose entire byte range is unconditionally
    /// overwritten by a full-extent `StoreStructuralField` before any mention of
    /// `dest` along straight-line single-predecessor blocks, so pre-store zero-fill
    /// is dead.
    overwritten_before_read: Vec<(OperationId, PlaceId)>,
    /// Single-use all-zero temporary homes (`EstablishZeroedStructural` or empty
    /// `EstablishRecord`) consumed exclusively by one non-streaming same-block
    /// `StoreStructuralField`, allowing the store to zero its destination directly
    /// in place with zero stack temporary.
    direct_zero_stores: Vec<DirectZeroStore>,
    /// `(establish_op, result_place)` pairs for `EstablishRecord` /
    /// `EstablishZeroedStructural` whose value flows exclusively (optionally
    /// through deferred-local stores) into an indirect `Return`, so it can
    /// construct directly into `result_pointer` without a local stack copy.
    direct_indirect_return_records: Vec<(OperationId, PlaceId)>,
    /// `(copy_op, result_place)` pairs for `StructuralLeafCopy` whose unmutated
    /// result never escapes its defining block and has no memory-mutating
    /// instruction or call strictly between the copy and its last use in that
    /// block, so it can alias the source projection address directly.
    same_block_unmutated_leaf_copies: Vec<(OperationId, PlaceId)>,
    /// Flat sorted mention index retained for O(mentions) packed vector queries.
    mention_index: PlaceMentionIndex,
    /// True when `mention_index` was built and retained for downstream queries.
    has_mention_index: bool,
    /// Incoming CFG edge count per block, computed once when needed by deferred
    /// locals or multi-block packed vector chains.
    pred_counts: Vec<u32>,
}

impl PlaceAliasingFacts {
    pub(crate) fn analyze(source: &NativeFunction<'_>) -> Self {
        let mut mutated: Vec<PlaceId> = Vec::new();
        let mut needs_memory_home: Vec<PlaceId> = Vec::new();
        let mut pointer_backed: Vec<(PlaceId, StructuralTypeId)> = Vec::new();
        let mut stored_places: Vec<PlaceId> = Vec::new();
        let mut other_mutated: Vec<PlaceId> = Vec::new();
        let mut has_local_establish = false;
        let mut has_establish_zeroed = false;
        let mut has_establish_record = false;
        let mut has_empty_record = false;
        let mut has_leaf_copy = false;
        let mut has_packed_op = false;
        let mut has_homogeneous_vector_splat = false;

        let mark = |list: &mut Vec<PlaceId>, place: PlaceId| {
            list.push(place);
        };

        // 1. Function structural parameters: `SharedBorrow` parameters are always
        //    immutable, and unrestricted/affine non-descriptor `Owned` parameters
        //    are immutable unless mutated or mutably borrowed in the body.
        if let Some(structural) = source.structural.as_ref() {
            for parameter in &structural.parameters {
                match parameter.semantic.access {
                    StructuralAccess::SharedBorrow => {
                        pointer_backed
                            .push((parameter.semantic.place, parameter.semantic.structural_type));
                    }
                    StructuralAccess::Owned
                        if matches!(
                            parameter.semantic.multiplicity,
                            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                        ) && !is_view_descriptor(source, parameter.semantic.structural_type) => {}
                    StructuralAccess::Owned
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow => {
                        mark(&mut mutated, parameter.semantic.place);
                        mark(&mut other_mutated, parameter.semantic.place);
                    }
                }
            }
        }

        // 2. Block structural parameters may be overwritten by loop backedges.
        for block in &source.blocks {
            for parameter in block.structural_parameters.iter() {
                mark(&mut mutated, parameter.place);
                mark(&mut other_mutated, parameter.place);
            }
        }

        let mark_result_if_restricted =
            |result: &StructuralOperationResult,
             mutated: &mut Vec<PlaceId>,
             other_mutated: &mut Vec<PlaceId>| {
                if !result.claims.is_empty()
                    || !result.qualification_establishments.is_empty()
                    || !matches!(
                        result.multiplicity,
                        StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                    )
                {
                    mutated.push(result.place);
                    other_mutated.push(result.place);
                }
            };

        let mark_call = |call: &LegalizedScalarCall,
                         allow_owned_readonly: bool,
                         mutated: &mut Vec<PlaceId>,
                         other_mutated: &mut Vec<PlaceId>,
                         needs_memory_home: &mut Vec<PlaceId>| {
            for arg in &call.arguments {
                if let LegalizedScalarArgument::Structural {
                    semantic,
                    target,
                    indices,
                } = arg
                {
                    let readonly = semantic.access == StructuralAccess::SharedBorrow
                        || (allow_owned_readonly && semantic.access == StructuralAccess::Owned);
                    if !readonly {
                        mutated.push(semantic.place);
                        other_mutated.push(semantic.place);
                    }
                    if !allow_owned_readonly
                        || semantic.access != StructuralAccess::Owned
                        || !semantic.path.is_empty()
                        || !indices.is_empty()
                        || target.source_byte_offset != 0
                        || !fragment_compatible_call_argument(target)
                    {
                        needs_memory_home.push(semantic.place);
                    }
                }
            }
            for binding in &call.access_bindings {
                if let Some(LegalizedScalarArgument::Structural { semantic, .. }) =
                    call.arguments.get(binding.argument_index as usize)
                {
                    mutated.push(semantic.place);
                    other_mutated.push(semantic.place);
                    needs_memory_home.push(semantic.place);
                }
            }
            if let Some(result) = &call.structural_result {
                mark_result_if_restricted(result, mutated, other_mutated);
            }
        };

        let is_shared_reference_type = |ty: StructuralTypeId| -> bool {
            source.structural.as_ref().is_some_and(|_| {
                source.geometry().declaration(ty).is_ok_and(|decl| {
                    matches!(
                        decl.shape,
                        terminal_psi::StructuralTypeShape::Reference {
                            access: StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
                })
            })
        };

        // 3. Scan every instruction and terminator exhaustively.
        for block in &source.blocks {
            for row in &block.instructions {
                match &row.kind {
                    Kind::PackedIntegerUnary {
                        source: source_place,
                        result,
                        ..
                    }
                    | Kind::PackedFloatUnary {
                        source: source_place,
                        result,
                        ..
                    } => {
                        has_packed_op = true;
                        needs_memory_home.push(source_place.place);
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::PackedIntegerBinary {
                        left,
                        right,
                        result,
                        ..
                    }
                    | Kind::PackedFloatBinary {
                        left,
                        right,
                        result,
                        ..
                    } => {
                        has_packed_op = true;
                        needs_memory_home.push(left.place);
                        needs_memory_home.push(right.place);
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::PackedIntegerTernary {
                        a: first_operand,
                        b: second_operand,
                        c: third_operand,
                        result,
                        ..
                    }
                    | Kind::PackedFloatTernary {
                        a: first_operand,
                        b: second_operand,
                        c: third_operand,
                        result,
                        ..
                    } => {
                        has_packed_op = true;
                        needs_memory_home.push(first_operand.place);
                        needs_memory_home.push(second_operand.place);
                        needs_memory_home.push(third_operand.place);
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishRecord { result, fields, .. } => {
                        has_establish_record = true;
                        if fields.is_empty() {
                            has_empty_record = true;
                        }
                        for field in fields {
                            if let RecordFieldValue::Structural(arg) = &field.value
                                && (arg.access != StructuralAccess::Owned || !arg.path.is_empty())
                            {
                                needs_memory_home.push(arg.place);
                            }
                        }
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishStructuralArray {
                        result, elements, ..
                    } => {
                        for arg in elements {
                            needs_memory_home.push(arg.place);
                        }
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::StructuralLeafCopy {
                        result,
                        source: source_place,
                        byte_offset,
                        indices,
                        path,
                        ..
                    } => {
                        has_leaf_copy = true;
                        let whole = matches!(
                            path,
                            operation_operands::structural_stores::StructuralCopyPath::Ordinary(copy_path)
                                if copy_path.is_empty()
                        );
                        if !whole || *byte_offset != 0 || !indices.is_empty() {
                            needs_memory_home.push(*source_place);
                        }
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishScalarArray {
                        result,
                        elements,
                        storage,
                    } => {
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                        if matches!(storage.shape().byte_size, 16 | 32 | 64)
                            && elements.len() >= 2
                            && elements.iter().all(|&element| element == elements[0])
                        {
                            has_homogeneous_vector_splat = true;
                        }
                    }
                    Kind::EstablishZeroedStructural { result, .. } => {
                        has_local_establish = true;
                        has_establish_zeroed = true;
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishStructuralLocal { result, .. } => {
                        has_local_establish = true;
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishCase { result, fields, .. } => {
                        for field in fields {
                            if let RecordFieldValue::Structural(arg) = &field.value
                                && (arg.access != StructuralAccess::Owned || !arg.path.is_empty())
                            {
                                needs_memory_home.push(arg.place);
                            }
                        }
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::StoreStructuralField { destination, .. } => {
                        let dest = destination.place();
                        mutated.push(dest);
                        needs_memory_home.push(dest);
                        stored_places.push(dest);
                    }
                    Kind::StructuralScalarFieldStore { destination, .. }
                    | Kind::WriteOnlyPrimitiveStore { destination, .. } => {
                        mutated.push(destination.place());
                        other_mutated.push(destination.place());
                    }
                    Kind::PrimitiveLocalStore { destination, .. } => {
                        mutated.push(*destination);
                        other_mutated.push(*destination);
                    }
                    Kind::ByteSequenceStore {
                        destination,
                        source: source_place,
                        ..
                    } => {
                        mutated.push(*destination);
                        other_mutated.push(*destination);
                        needs_memory_home.push(*source_place);
                    }
                    Kind::EstablishPrimitiveLocal { result, .. } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                    }
                    Kind::StructuralByteSequenceFieldStore {
                        destination,
                        source: source_place,
                        ..
                    } => {
                        mutated.push(destination.place);
                        other_mutated.push(destination.place);
                        needs_memory_home.push(*source_place);
                    }
                    Kind::StructuralByteViewFieldStore { destination, .. }
                    | Kind::StructuralByteSequenceFieldByteStore { destination, .. }
                    | Kind::ByteSequenceWrite { destination, .. }
                    | Kind::ElementViewWrite { destination, .. } => {
                        mutated.push(destination.place);
                        other_mutated.push(destination.place);
                    }
                    Kind::EstablishReference {
                        result,
                        source: source_place,
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        needs_memory_home.push(source_place.place);
                        if !is_shared_reference_type(result.structural_type) {
                            mutated.push(source_place.place);
                            other_mutated.push(source_place.place);
                        }
                    }
                    Kind::EstablishAccessReference {
                        result,
                        source: source_place,
                        ..
                    }
                    | Kind::ElementViewFixedArray {
                        result,
                        source: source_place,
                        ..
                    }
                    | Kind::UpgradeMutability {
                        result,
                        source: source_place,
                        ..
                    }
                    | Kind::ByteSequenceSubslice {
                        result,
                        source: source_place,
                        ..
                    }
                    | Kind::ElementViewSubslice {
                        result,
                        source: source_place,
                        ..
                    }
                    | Kind::SplitActivationClaim {
                        result,
                        source: source_place,
                        ..
                    }
                    | Kind::CoreResidentStore {
                        result,
                        value:
                            target_vocabulary::CoreResidentValueSource::Structural {
                                source: source_place,
                                ..
                            },
                        ..
                    }
                    | Kind::CoreResidentProject {
                        result,
                        address_source:
                            target_vocabulary::CoreResidentAddressSource::PinnedField {
                                source: source_place,
                                ..
                            }
                            | target_vocabulary::CoreResidentAddressSource::PlaceAddress {
                                source: source_place,
                                ..
                            },
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        mutated.push(source_place.place);
                        other_mutated.push(source_place.place);
                    }
                    Kind::CoreResidentStore {
                        result,
                        value:
                            target_vocabulary::CoreResidentValueSource::Scalar { .. }
                            | target_vocabulary::CoreResidentValueSource::ZeroBytes { .. }
                            | target_vocabulary::CoreResidentValueSource::CopyBytes { .. },
                        ..
                    }
                    | Kind::CoreResidentLoad { result, .. }
                    | Kind::CoreResidentProject {
                        result,
                        address_source:
                            target_vocabulary::CoreResidentAddressSource::ScalarAddress(_)
                            | target_vocabulary::CoreResidentAddressSource::Slice { .. },
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                    }
                    Kind::EstablishElementView {
                        result,
                        destination,
                        source: source_place,
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        mutated.push(*destination);
                        other_mutated.push(*destination);
                        mutated.push(source_place.place);
                        other_mutated.push(source_place.place);
                    }
                    Kind::BorrowAt { result, .. }
                    | Kind::EstablishActivationClaim { result, .. }
                    | Kind::EstablishNativeCodeLayout { result, .. }
                    | Kind::IeeeFloatClassify { result, .. } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                    }
                    Kind::EstablishByteSequenceConcatenation {
                        result,
                        left,
                        right,
                        ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        needs_memory_home.push(left.source());
                        needs_memory_home.push(right.source());
                    }
                    Kind::MergeActivationClaim {
                        result,
                        lower,
                        upper,
                        ..
                    } => {
                        for place in [result.place, lower.place, upper.place] {
                            mutated.push(place);
                            other_mutated.push(place);
                        }
                    }
                    Kind::ReleaseActivationClaim {
                        source: source_place,
                        ..
                    } => {
                        mutated.push(source_place.place);
                        other_mutated.push(source_place.place);
                    }
                    Kind::ReleaseReference {
                        source: source_place,
                        ..
                    }
                    | Kind::ObserveStorageLocation {
                        source: source_place,
                        ..
                    }
                    | Kind::GlobalDescriptorTable {
                        source: source_place,
                        ..
                    }
                    | Kind::FxState {
                        source: source_place,
                        ..
                    } => {
                        mutated.push(*source_place);
                        other_mutated.push(*source_place);
                    }
                    Kind::DecomposeStructuralValue { subject } => {
                        mutated.push(subject.place);
                        other_mutated.push(subject.place);
                    }
                    Kind::EstablishTrivialAffineLocal { place, .. }
                    | Kind::EstablishByteSequenceLiteral {
                        destination: place, ..
                    } => {
                        mutated.push(place.id);
                        other_mutated.push(place.id);
                    }
                    Kind::InstallStaticInterrupt {
                        arguments, calls, ..
                    } => {
                        for arg in arguments {
                            mutated.push(arg.place);
                            other_mutated.push(arg.place);
                        }
                        for call in calls {
                            mark_call(
                                call,
                                false,
                                &mut mutated,
                                &mut other_mutated,
                                &mut needs_memory_home,
                            );
                        }
                    }
                    Kind::StaticInterrupt { token, result, .. } => {
                        mutated.push(token.place);
                        other_mutated.push(token.place);
                        if let Some(result_place) = result {
                            mutated.push(result_place.place);
                            other_mutated.push(result_place.place);
                        }
                    }
                    Kind::AccessLifecycle {
                        operands, result, ..
                    } => {
                        mutated.push(result.place);
                        other_mutated.push(result.place);
                        use operation_operands::access_lifecycles::AccessLifecycleOperands;
                        match operands {
                            AccessLifecycleOperands::View { storage, profile } => {
                                for place in [storage.place, profile.place] {
                                    mutated.push(place);
                                    other_mutated.push(place);
                                }
                            }
                        }
                    }
                    Kind::ActivateTaskRegister {
                        gdt,
                        task_state,
                        scratch,
                        ..
                    } => {
                        for place in [gdt.place, task_state.place, scratch.place] {
                            mutated.push(place);
                            other_mutated.push(place);
                        }
                    }
                    Kind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                        for place in [gdt.place, scratch.place] {
                            mutated.push(place);
                            other_mutated.push(place);
                        }
                    }
                    Kind::AccessorScalarAccess {
                        location, transfer, ..
                    } => {
                        mutated.push(location.place);
                        other_mutated.push(location.place);
                        if let target_vocabulary::storage::AccessorTransfer::Structural {
                            replacement: Some((arg, _)),
                            ..
                        } = transfer
                        {
                            needs_memory_home.push(arg.place);
                        }
                    }
                    Kind::AtomicAccess {
                        location, outcome, ..
                    } => {
                        mutated.push(location.place);
                        other_mutated.push(location.place);
                        if let Some((result_place, _)) = outcome {
                            mutated.push(result_place.place);
                            other_mutated.push(result_place.place);
                        }
                    }
                    Kind::Call(call) => {
                        mark_call(
                            call,
                            true,
                            &mut mutated,
                            &mut other_mutated,
                            &mut needs_memory_home,
                        );
                    }
                    Kind::NormalizedForeignCall(call) => {
                        // Frame planning verifies the ABI result in its exact local
                        // slot, even when all later uses could consume fragments.
                        if let Some(home) = call.result.structural_home() {
                            needs_memory_home.push(home.place());
                        }
                        for arg in &call.structural_arguments {
                            mutated.push(arg.place);
                            other_mutated.push(arg.place);
                        }
                    }
                    Kind::StructuralScalarFieldRead { source: arg, .. } => {
                        let fragment_ok = direct_fragment_scalar_read_geometry(source, row)
                            .is_some_and(|(place, offset, size)| {
                                place == arg.place
                                    && size > 0
                                    && offset / 8 == (offset + size - 1) / 8
                            });
                        if !fragment_ok {
                            needs_memory_home.push(arg.place);
                        }
                    }
                    Kind::PrimitiveScalarRead {
                        source: source_place,
                        ..
                    } => {
                        let fragment_ok = direct_fragment_scalar_read_geometry(source, row)
                            .is_some_and(|(place, offset, size)| {
                                place == *source_place
                                    && size > 0
                                    && offset / 8 == (offset + size - 1) / 8
                            });
                        if !fragment_ok {
                            needs_memory_home.push(*source_place);
                        }
                    }
                    Kind::StructuralCaseMembership {
                        source: source_place,
                        ..
                    } => {
                        needs_memory_home.push(*source_place);
                    }
                    Kind::StructuralByteSequenceFieldRead { source: arg, .. }
                    | Kind::StructuralByteSequenceFieldLength { source: arg, .. }
                    | Kind::ByteSequenceRead { source: arg, .. }
                    | Kind::ByteSequenceLength { source: arg, .. }
                    | Kind::ElementViewRead { source: arg, .. }
                    | Kind::ElementViewLength { source: arg, .. } => {
                        needs_memory_home.push(arg.place);
                    }
                    Kind::ByteSequenceEqual { left, right } => {
                        needs_memory_home.push(left.source());
                        needs_memory_home.push(right.source());
                    }
                    Kind::ByteSequencePredicate { operand, .. } => {
                        needs_memory_home.push(operand.source());
                    }
                    // Scalar-only instructions never touch structural places.
                    Kind::ProgramImageAddress { .. }
                    | Kind::MachineAddress { .. }
                    | Kind::ReadSegmentSelector { .. }
                    | Kind::ReadTaskRegister { .. }
                    | Kind::RegisterAccess { .. }
                    | Kind::PortWrite { .. }
                    | Kind::AtomicFence { .. }
                    | Kind::SelectMachine { .. }
                    | Kind::FloatResultPolicy { .. }
                    | Kind::IeeeFloatCompare { .. }
                    | Kind::NearestIeeeFloatArithmetic { .. }
                    | Kind::HostedWriteByteI32 { .. }
                    | Kind::AlphaConsoleReadByte { .. }
                    | Kind::AlphaConsoleWriteByte { .. }
                    | Kind::BoundarySettlement(_)
                    | Kind::Constant(_)
                    | Kind::BooleanNot { .. }
                    | Kind::IntegerWiden { .. }
                    | Kind::ScalarRepresentationView { .. }
                    | Kind::IntegerExactCast { .. }
                    | Kind::SaturatingBinary { .. }
                    | Kind::TrappingBinary { .. }
                    | Kind::TrappingConvert { .. }
                    | Kind::WrappingRemainder { .. }
                    | Kind::WrappingDivide { .. }
                    | Kind::WrappingAdd { .. }
                    | Kind::WrappingSubtract { .. }
                    | Kind::WrappingMultiply { .. }
                    | Kind::WrappingShiftLeft { .. }
                    | Kind::WrappingShiftRight { .. }
                    | Kind::ExactShiftLeft { .. }
                    | Kind::ExactShiftRight { .. }
                    | Kind::ExactBinary { .. }
                    | Kind::BitwiseAnd { .. }
                    | Kind::BitwiseOr { .. }
                    | Kind::BitwiseXor { .. }
                    | Kind::BitwiseNot { .. }
                    | Kind::BitOp { .. }
                    | Kind::Compare { .. } => {}
                }
            }

            let mark_bindings =
                |bindings: &[legalized_operations::LegalizedStructuralBinding],
                 mutated: &mut Vec<PlaceId>,
                 other_mutated: &mut Vec<PlaceId>| {
                    for binding in bindings {
                        mutated.push(binding.semantic.argument.place);
                        other_mutated.push(binding.semantic.argument.place);
                        mutated.push(binding.semantic.parameter);
                        other_mutated.push(binding.semantic.parameter);
                    }
                };

            let mark_return = |returned: &legalized_operations::LegalizedScalarReturn,
                               needs_memory_home: &mut Vec<PlaceId>| {
                match &returned.value {
                    legalized_operations::LegalizedScalarReturnValue::Structural {
                        source:
                            legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                                result,
                                ..
                            },
                    } => {
                        if !return_placement_fragment_compatible(source.call_plan.result.as_ref()) {
                            needs_memory_home.push(result.place);
                        }
                    }
                    legalized_operations::LegalizedScalarReturnValue::SharedDescriptor {
                        place,
                    }
                    | legalized_operations::LegalizedScalarReturnValue::StructuralParameter {
                        place,
                    } => {
                        needs_memory_home.push(*place);
                    }
                    legalized_operations::LegalizedScalarReturnValue::Unit
                    | legalized_operations::LegalizedScalarReturnValue::Structural { .. }
                    | legalized_operations::LegalizedScalarReturnValue::Value { .. } => {}
                }
            };

            match &block.terminator {
                LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                    mark_call(
                        call,
                        false,
                        &mut mutated,
                        &mut other_mutated,
                        &mut needs_memory_home,
                    );
                }
                LegalizedScalarTerminator::ReturnCleanup {
                    returned, calls, ..
                } => {
                    mark_return(returned, &mut needs_memory_home);
                    for (_, call) in calls {
                        mark_call(
                            call,
                            false,
                            &mut mutated,
                            &mut other_mutated,
                            &mut needs_memory_home,
                        );
                    }
                }
                LegalizedScalarTerminator::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    for arg in structural_arguments {
                        needs_memory_home.push(arg.place);
                        if arg.access != StructuralAccess::SharedBorrow {
                            mutated.push(arg.place);
                            other_mutated.push(arg.place);
                        }
                    }
                }
                LegalizedScalarTerminator::Jump { successor, .. } => {
                    mark_bindings(
                        &successor.structural_bindings,
                        &mut mutated,
                        &mut other_mutated,
                    );
                    for (_, call) in &successor.cleanup_calls {
                        mark_call(
                            call,
                            false,
                            &mut mutated,
                            &mut other_mutated,
                            &mut needs_memory_home,
                        );
                    }
                }
                LegalizedScalarTerminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    mark_bindings(
                        &when_true.structural_bindings,
                        &mut mutated,
                        &mut other_mutated,
                    );
                    mark_bindings(
                        &when_false.structural_bindings,
                        &mut mutated,
                        &mut other_mutated,
                    );
                    for (_, call) in when_true
                        .cleanup_calls
                        .iter()
                        .chain(&when_false.cleanup_calls)
                    {
                        mark_call(
                            call,
                            false,
                            &mut mutated,
                            &mut other_mutated,
                            &mut needs_memory_home,
                        );
                    }
                }
                LegalizedScalarTerminator::StructuralCase {
                    source: subject,
                    cases,
                    ..
                } => {
                    match subject {
                        legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                            result,
                            ..
                        } => needs_memory_home.push(result.place),
                        legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                            declaration,
                            ..
                        }
                        | legalized_operations::LegalizedStructuralCaseSource::Parameter {
                            declaration,
                        }
                        | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                            declaration,
                        } => needs_memory_home.push(declaration.place),
                    }
                    for case in cases {
                        mark_bindings(&case.structural_bindings, &mut mutated, &mut other_mutated);
                        for (_, call) in &case.cleanup_calls {
                            mark_call(
                                call,
                                false,
                                &mut mutated,
                                &mut other_mutated,
                                &mut needs_memory_home,
                            );
                        }
                    }
                }
                LegalizedScalarTerminator::PrivilegeExit {
                    restored_registers: Some(regs),
                    ..
                } => {
                    needs_memory_home.push(regs.source);
                }
                LegalizedScalarTerminator::Return(returned) => {
                    mark_return(returned, &mut needs_memory_home);
                }
                LegalizedScalarTerminator::EliminateEmpty { .. }
                | LegalizedScalarTerminator::Crash { .. }
                | LegalizedScalarTerminator::PrivilegeExit {
                    restored_registers: None,
                    ..
                } => {}
            }
        }

        if !mutated.is_sorted() {
            mutated.sort_unstable();
        }
        mutated.dedup();
        if !other_mutated.is_sorted() {
            other_mutated.sort_unstable();
        }
        other_mutated.dedup();
        if !stored_places.is_sorted() {
            stored_places.sort_unstable();
        }
        if !pointer_backed.is_sorted_by_key(|(place, _)| *place) {
            pointer_backed.sort_unstable_by_key(|(place, _)| *place);
        }
        pointer_backed.dedup_by_key(|(place, _)| *place);

        // 4 & 5. Count incoming CFG edges and identify single-overwrite
        //    structural locals / dead pre-store zero-fills when both local
        //    establishments and structural field stores exist.
        let need_pred_counts = (has_local_establish && !stored_places.is_empty())
            || (has_packed_op && source.blocks.len() > 1);
        let pred_counts = if need_pred_counts {
            let block_count = source.blocks.len();
            let mut counts = vec![0u32; block_count];
            for block in &source.blocks {
                let mut bump = |target: semantic_vocabulary::BlockId| {
                    if let Some(block_index) = source.block_index(target) {
                        counts[block_index] = counts[block_index].saturating_add(1);
                    }
                };
                match &block.terminator {
                    LegalizedScalarTerminator::Jump { successor, .. } => bump(successor.target),
                    LegalizedScalarTerminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        bump(when_true.target);
                        bump(when_false.target);
                    }
                    LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                        for case in cases {
                            bump(case.target);
                        }
                    }
                    LegalizedScalarTerminator::EliminateEmpty { .. }
                    | LegalizedScalarTerminator::InvokeNoNormal { .. }
                    | LegalizedScalarTerminator::ExternalCompletion { .. }
                    | LegalizedScalarTerminator::Crash { .. }
                    | LegalizedScalarTerminator::PrivilegeExit { .. }
                    | LegalizedScalarTerminator::Return(_)
                    | LegalizedScalarTerminator::ReturnCleanup { .. } => {}
                }
            }
            counts
        } else {
            Vec::new()
        };
        let mut deferred_locals = Vec::new();
        let mut overwritten_before_read = Vec::new();
        if has_local_establish && !stored_places.is_empty() {
            let block_count = source.blocks.len();

            let has_sole_store = |dest: PlaceId| -> bool {
                let entry_index = stored_places.partition_point(|&place| place < dest);
                stored_places.get(entry_index) == Some(&dest)
                    && stored_places.get(entry_index + 1) != Some(&dest)
            };
            let mut visited_stamp: Vec<u32> = Vec::new();
            let mut walk_stamp: u32 = 0;
            for (start_block, block) in source.blocks.iter().enumerate() {
                for (inst_index, row) in block.instructions.iter().enumerate() {
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                    )]
                    let (result, dest_shape) = match &row.kind {
                        Kind::EstablishStructuralLocal { result, shape }
                        | Kind::EstablishZeroedStructural { result, shape } => (result, *shape),
                        _ => continue,
                    };
                    let dest = result.place;
                    if dest_shape.byte_size == 0 || stored_places.binary_search(&dest).is_err() {
                        continue;
                    }
                    let deferred_eligible = result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && matches!(
                            result.multiplicity,
                            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                        )
                        && !is_view_descriptor(source, result.structural_type)
                        && other_mutated.binary_search(&dest).is_err()
                        && has_sole_store(dest);
                    // Walk straight-line single-predecessor blocks after `(start_block, i)`
                    // until the first full-extent `StoreStructuralField` of `dest` or an
                    // intervening mention of `dest`.
                    let mut found_deferred = None;
                    let mut found_full_overwrite = false;
                    let mut cur_block = start_block;
                    let mut start_idx = inst_index + 1;
                    let mut crossed_jump = false;
                    'walk: loop {
                        for later in &source.blocks[cur_block].instructions[start_idx..] {
                            if let Kind::StoreStructuralField {
                                streaming,
                                destination,
                                path,
                                field,
                                value,
                                byte_offset,
                                shape: store_shape,
                                indices,
                            } = &later.kind
                                && destination.place() == dest
                            {
                                let is_full_overwrite = matches!(
                                    destination,
                                    operation_operands::structural_stores::StructuralWindowRoot::OwnedResult { .. }
                                ) && path.is_empty()
                                    && field.is_none()
                                    && indices.is_empty()
                                    && *byte_offset == 0
                                    && store_shape.byte_size == dest_shape.byte_size
                                    && *value != dest;
                                if is_full_overwrite {
                                    found_full_overwrite = true;
                                    if !streaming
                                        && deferred_eligible
                                        && store_shape.alignment >= dest_shape.alignment
                                        && mutated.binary_search(value).is_err()
                                    {
                                        let src_shape_ok = source.structural.is_some()
                                            && source
                                                .geometry()
                                                .declaration(destination.structural_type())
                                                .is_ok()
                                            && pointer_backed
                                                .binary_search_by_key(value, |(place, _)| *place)
                                                .ok()
                                                .map(|entry_index| pointer_backed[entry_index].1)
                                                .and_then(|src_ty| {
                                                    source.geometry().shape(src_ty).ok()
                                                })
                                                .is_some_and(|src_shape| {
                                                    src_shape.byte_size >= dest_shape.byte_size
                                                        && src_shape.alignment
                                                            >= dest_shape.alignment
                                                });
                                        if src_shape_ok {
                                            found_deferred = Some((later.operation, *value));
                                        }
                                    }
                                }
                                break 'walk;
                            }
                            if instruction_mentions_place(later, dest) {
                                break 'walk;
                            }
                        }
                        let LegalizedScalarTerminator::Jump { successor, .. } =
                            &source.blocks[cur_block].terminator
                        else {
                            break 'walk;
                        };
                        if !successor.structural_bindings.is_empty()
                            || !successor.cleanup_calls.is_empty()
                        {
                            break 'walk;
                        }
                        let Some(next_block) = source.block_index(successor.target) else {
                            break 'walk;
                        };
                        if pred_counts[next_block] != 1
                            || source.blocks[next_block].id == source.entry_block
                            || !source.blocks[next_block].structural_parameters.is_empty()
                        {
                            break 'walk;
                        }
                        if !crossed_jump {
                            crossed_jump = true;
                            if visited_stamp.is_empty() {
                                visited_stamp.resize(block_count, 0);
                            }
                            walk_stamp = walk_stamp.wrapping_add(1);
                            if walk_stamp == 0 {
                                visited_stamp.fill(0);
                                walk_stamp = 1;
                            }
                            visited_stamp[start_block] = walk_stamp;
                        }
                        if visited_stamp[next_block] == walk_stamp {
                            break 'walk;
                        }
                        visited_stamp[next_block] = walk_stamp;
                        cur_block = next_block;
                        start_idx = 0;
                    }
                    if let Some((store_op, source_place)) = found_deferred {
                        deferred_locals.push(DeferredLocalAlias {
                            dest,
                            establish_op: row.operation,
                            store_op,
                            source: source_place,
                        });
                    } else if found_full_overwrite {
                        overwritten_before_read.push((row.operation, dest));
                    }
                }
            }
            if !deferred_locals.is_sorted_by_key(|entry| entry.dest) {
                deferred_locals.sort_unstable_by_key(|entry| entry.dest);
            }
            if !overwritten_before_read.is_sorted() {
                overwritten_before_read.sort_unstable();
            }
            for entry in &deferred_locals {
                needs_memory_home.push(entry.source);
                needs_memory_home.push(entry.dest);
            }
        }
        let mut deferred_sources: Vec<PlaceId> =
            deferred_locals.iter().map(|entry| entry.source).collect();
        if deferred_sources.len() > 1 {
            deferred_sources.sort_unstable();
            deferred_sources.dedup();
        }
        let mut deferred_store_ops: Vec<OperationId> =
            deferred_locals.iter().map(|entry| entry.store_op).collect();
        if deferred_store_ops.len() > 1 {
            deferred_store_ops.sort_unstable();
            deferred_store_ops.dedup();
        }
        if !needs_memory_home.is_sorted() {
            needs_memory_home.sort_unstable();
        }
        needs_memory_home.dedup();

        // Build one flat sorted mention index when any downstream step or packed
        // query inspects place mentions across blocks.
        let direct_zero_store_eligible =
            (has_establish_zeroed || has_empty_record) && !stored_places.is_empty();
        let indirect_return_eligible = (has_establish_record || has_establish_zeroed)
            && source
                .call_plan
                .result
                .as_ref()
                .is_some_and(|result_placement| {
                    result_placement.shape.byte_size > 0
                        && crate::instruction_selection::selection::aggregate_result_input::indirect_result(
                            result_placement,
                        )
                        .is_some()
                })
            && source
                .structural
                .as_ref()
                .and_then(|signature| signature.result.as_ref())
                .is_some();
        let has_vector128_entry_param = source.structural.as_ref().is_some_and(|structural| {
            structural.parameters.iter().any(|parameter| {
                parameter.target.placement.shape.class == calling_conventions::ValueClass::Vector128
                    && matches!(
                        parameter.target.placement.locations.as_slice(),
                        [calling_conventions::ValueLocation::Register {
                            value_byte_offset: 0,
                            byte_size: 16,
                            ..
                        }]
                    )
            })
        });
        let has_vector128_result = source.call_plan.result.as_ref().is_some_and(|placement| {
            placement.shape.class == calling_conventions::ValueClass::Vector128
                && matches!(
                    placement.locations.as_slice(),
                    [calling_conventions::ValueLocation::Register {
                        value_byte_offset: 0,
                        byte_size: 16,
                        ..
                    }]
                )
        });
        let retain_mention_index = has_packed_op
            || has_vector128_entry_param
            || has_vector128_result
            || has_homogeneous_vector_splat;
        let mention_index = if indirect_return_eligible
            || direct_zero_store_eligible
            || has_leaf_copy
            || retain_mention_index
        {
            PlaceMentionIndex::build(source)
        } else {
            PlaceMentionIndex::default()
        };

        // 5b. Identify single-use all-zero temporary homes (`EstablishZeroedStructural`
        //     or empty `EstablishRecord`) whose sole consumer across the entire function
        //     is one non-streaming same-block `StoreStructuralField` not already owned by
        //     `deferred_locals`, so the store can zero its destination directly in place.
        let mut direct_zero_stores = Vec::new();
        if direct_zero_store_eligible && mention_index.opaque_sites.is_empty() {
            let mut checked_zero_shapes: Vec<(StructuralTypeId, bool)> = Vec::new();
            for (block_idx, block) in source.blocks.iter().enumerate() {
                let block_u32 = block_idx as u32;
                for (inst_idx, row) in block.instructions.iter().enumerate() {
                    let (result, zero_shape) = if let Kind::EstablishZeroedStructural {
                        result,
                        shape,
                    } = &row.kind
                    {
                        if crate::instruction_selection::selection::zeroed_structural_input::home(
                            source, row,
                        )
                        .is_none()
                        {
                            continue;
                        }
                        (result, *shape)
                    } else if let Kind::EstablishRecord {
                        result,
                        fields,
                        shape,
                        ..
                    } = &row.kind
                    {
                        if !fields.is_empty() || source.structural.is_none() {
                            continue;
                        }
                        let is_zeroed = match checked_zero_shapes
                            .iter()
                            .find(|&&(ty, _)| ty == result.structural_type)
                        {
                            Some(&(_, ok)) => ok,
                            None => {
                                let ok = terminal_semantics::zeroed_structural_shape(
                                    source.geometry().iter(),
                                    result.structural_type,
                                );
                                checked_zero_shapes.push((result.structural_type, ok));
                                ok
                            }
                        };
                        if !is_zeroed {
                            continue;
                        }
                        (result, *shape)
                    } else {
                        continue;
                    };
                    let zeroed_place = result.place;
                    if zero_shape.byte_size == 0
                        || !result.claims.is_empty()
                        || !result.qualification_establishments.is_empty()
                        || !matches!(
                            result.multiplicity,
                            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                        )
                        || is_view_descriptor(source, result.structural_type)
                        || mutated.binary_search(&zeroed_place).is_ok()
                        || deferred_locals
                            .binary_search_by_key(&zeroed_place, |entry| entry.dest)
                            .is_ok()
                        || deferred_sources.binary_search(&zeroed_place).is_ok()
                        || overwritten_before_read
                            .binary_search(&(row.operation, zeroed_place))
                            .is_ok()
                    {
                        continue;
                    }
                    let inst_u32 = inst_idx as u32;
                    let mut sole_store_idx: Option<usize> = None;
                    let mut eligible = true;
                    for &(_, mention_block, mention_inst) in mention_index.mentions_of(zeroed_place)
                    {
                        if mention_block == block_u32 && mention_inst == inst_u32 {
                            continue;
                        }
                        if mention_block != block_u32
                            || mention_inst == TERMINATOR_MENTION_SITE
                            || mention_inst <= inst_u32
                            || sole_store_idx.is_some()
                        {
                            eligible = false;
                            break;
                        }
                        sole_store_idx = Some(mention_inst as usize);
                    }
                    if !eligible {
                        continue;
                    }
                    let Some(store_idx) = sole_store_idx else {
                        continue;
                    };
                    let store_row = &block.instructions[store_idx];
                    if let Kind::StoreStructuralField {
                        streaming: false,
                        destination,
                        value,
                        shape: store_shape,
                        ..
                    } = &store_row.kind
                        && *value == zeroed_place
                        && destination.place() != zeroed_place
                        && store_shape.byte_size == zero_shape.byte_size
                        && deferred_store_ops
                            .binary_search(&store_row.operation)
                            .is_err()
                    {
                        direct_zero_stores.push(DirectZeroStore {
                            zeroed_place,
                            establish_op: row.operation,
                            store_op: store_row.operation,
                        });
                    }
                }
            }
            if !direct_zero_stores.is_sorted_by_key(|entry| entry.zeroed_place) {
                direct_zero_stores.sort_unstable_by_key(|entry| entry.zeroed_place);
            }
        }

        // 6. Identify `EstablishRecord` / `EstablishZeroedStructural` operations that
        //    flow exclusively (optionally through deferred-local stores) into an
        //    indirect `Return`, allowing direct construction into the caller-supplied
        //    return buffer.
        let mut direct_indirect_return_records = Vec::new();
        if indirect_return_eligible && let Some(result_placement) = source.call_plan.result.as_ref()
        {
            for (block_idx, block) in source.blocks.iter().enumerate() {
                let LegalizedScalarTerminator::Return(returned) = &block.terminator else {
                    continue;
                };
                let legalized_operations::LegalizedScalarReturnValue::Structural {
                    source:
                        legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                            operation: return_producer,
                            result: return_result,
                        },
                } = &returned.value
                else {
                    continue;
                };
                let owner_block_u32 = block_idx as u32;
                for row in &block.instructions {
                    let (result, shape) = if let Kind::EstablishRecord { result, shape, .. } =
                        &row.kind
                    {
                        (result, *shape)
                    } else if let Kind::EstablishZeroedStructural { result, shape } = &row.kind {
                        if crate::instruction_selection::selection::zeroed_structural_input::home(
                            source, row,
                        )
                        .is_none()
                        {
                            continue;
                        }
                        (result, *shape)
                    } else {
                        continue;
                    };
                    if shape != result_placement.shape
                        || !result.claims.is_empty()
                        || !result.qualification_establishments.is_empty()
                        || !matches!(
                            result.multiplicity,
                            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                        )
                        || is_view_descriptor(source, result.structural_type)
                        || mutated.binary_search(&result.place).is_ok()
                        || direct_zero_stores
                            .binary_search_by_key(&result.place, |entry| entry.zeroed_place)
                            .is_ok()
                    {
                        continue;
                    }
                    let mut current_producer = row.operation;
                    let mut current_store_op = row.operation;
                    let mut current_place = result.place;
                    let mut reaches_return = false;
                    for _ in 0..5 {
                        let mut next_hop: Option<(OperationId, OperationId, PlaceId)> = None;
                        let mut sole_use_ok = true;
                        let mut owner_term_mentions = false;
                        // Conservative opaque instructions mention every place.
                        for &(opaque_block, opaque_inst) in &mention_index.opaque_sites {
                            let check_row = &source.blocks[opaque_block as usize].instructions
                                [opaque_inst as usize];
                            if check_row.operation == current_producer
                                || check_row.operation == current_store_op
                            {
                                continue;
                            }
                            sole_use_ok = false;
                            break;
                        }
                        if sole_use_ok {
                            for &(_, mention_block, mention_inst) in
                                mention_index.mentions_of(current_place)
                            {
                                if mention_inst == TERMINATOR_MENTION_SITE {
                                    if mention_block == owner_block_u32 {
                                        owner_term_mentions = true;
                                    } else {
                                        sole_use_ok = false;
                                        break;
                                    }
                                    continue;
                                }
                                let check_row = &source.blocks[mention_block as usize].instructions
                                    [mention_inst as usize];
                                if check_row.operation == current_producer
                                    || check_row.operation == current_store_op
                                {
                                    continue;
                                }
                                if mention_block != owner_block_u32 || next_hop.is_some() {
                                    sole_use_ok = false;
                                    break;
                                }
                                if let Kind::StoreStructuralField {
                                    destination, value, ..
                                } = &check_row.kind
                                    && *value == current_place
                                    && let Ok(entry_index) = deferred_locals
                                        .binary_search_by_key(&destination.place(), |entry| {
                                            entry.dest
                                        })
                                    && deferred_locals[entry_index].store_op == check_row.operation
                                    && deferred_locals[entry_index].source == current_place
                                {
                                    next_hop = Some((
                                        deferred_locals[entry_index].establish_op,
                                        deferred_locals[entry_index].store_op,
                                        destination.place(),
                                    ));
                                } else {
                                    sole_use_ok = false;
                                    break;
                                }
                            }
                        }
                        if !sole_use_ok {
                            break;
                        }
                        if let Some((hop_producer, hop_store, hop_place)) = next_hop {
                            if owner_term_mentions {
                                break;
                            }
                            current_producer = hop_producer;
                            current_store_op = hop_store;
                            current_place = hop_place;
                            continue;
                        }
                        if current_producer == *return_producer
                            && current_place == return_result.place
                        {
                            reaches_return = true;
                        }
                        break;
                    }
                    if reaches_return {
                        direct_indirect_return_records.push((row.operation, result.place));
                    }
                }
            }
        }
        if !direct_indirect_return_records.is_sorted() {
            direct_indirect_return_records.sort_unstable();
        }
        direct_indirect_return_records.dedup();

        // 7. Identify same-block `StructuralLeafCopy` operations whose unmutated
        //    result never escapes its defining block and has no memory-mutating
        //    instruction or call strictly before its last use in that block.
        let mut same_block_unmutated_leaf_copies = Vec::new();
        if has_leaf_copy {
            let opaque_sites = &mention_index.opaque_sites;
            for (def_block_idx, block) in source.blocks.iter().enumerate() {
                let def_block_u32 = def_block_idx as u32;
                let opaque_escapes_block = opaque_sites
                    .first()
                    .is_some_and(|&(opaque_block, _)| opaque_block != def_block_u32)
                    || opaque_sites
                        .last()
                        .is_some_and(|&(opaque_block, _)| opaque_block != def_block_u32);
                let block_opaque_start =
                    opaque_sites.partition_point(|&(opaque_block, _)| opaque_block < def_block_u32);
                let block_opaque_len = opaque_sites[block_opaque_start..]
                    .partition_point(|&(opaque_block, _)| opaque_block == def_block_u32);
                let block_opaque =
                    &opaque_sites[block_opaque_start..block_opaque_start + block_opaque_len];

                for (def_inst_idx, row) in block.instructions.iter().enumerate() {
                    let Kind::StructuralLeafCopy {
                        result,
                        source: copy_src,
                        shape,
                        path,
                        ..
                    } = &row.kind
                    else {
                        continue;
                    };
                    if shape.byte_size == 0
                        || result.place == *copy_src
                        || !matches!(
                            path,
                            operation_operands::structural_stores::StructuralCopyPath::Ordinary(_)
                        )
                        || !result.claims.is_empty()
                        || !result.qualification_establishments.is_empty()
                        || !matches!(
                            result.multiplicity,
                            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                        )
                        || is_view_descriptor(source, result.structural_type)
                        || mutated.binary_search(&result.place).is_ok()
                        || deferred_sources.binary_search(&result.place).is_ok()
                        || opaque_escapes_block
                    {
                        continue;
                    }
                    let def_inst_u32 = def_inst_idx as u32;
                    let mut escapes_or_term_or_prior = false;
                    let mut last_use: Option<usize> = None;
                    for &(_, mention_block, mention_inst) in mention_index.mentions_of(result.place)
                    {
                        if mention_block != def_block_u32
                            || mention_inst == TERMINATOR_MENTION_SITE
                            || mention_inst < def_inst_u32
                        {
                            escapes_or_term_or_prior = true;
                            break;
                        }
                        if mention_inst > def_inst_u32 {
                            let use_idx = mention_inst as usize;
                            last_use = Some(last_use.map_or(use_idx, |prev| prev.max(use_idx)));
                        }
                    }
                    if escapes_or_term_or_prior {
                        continue;
                    }
                    if let Some(&(_, first_opaque)) = block_opaque.first()
                        && first_opaque < def_inst_u32
                    {
                        continue;
                    }
                    if let Some(&(_, last_opaque)) = block_opaque.last()
                        && last_opaque > def_inst_u32
                    {
                        let use_idx = last_opaque as usize;
                        last_use = Some(last_use.map_or(use_idx, |prev| prev.max(use_idx)));
                    }
                    let Some(last_use) = last_use else {
                        continue;
                    };
                    let intervening_mutation = block.instructions[(def_inst_idx + 1)..last_use]
                        .iter()
                        .any(instruction_may_mutate_existing_memory);
                    if intervening_mutation {
                        continue;
                    }
                    let last_row = &block.instructions[last_use];
                    let last_use_safe = if !instruction_may_mutate_existing_memory(last_row) {
                        true
                    } else if let Kind::Call(call) = &last_row.kind {
                        // `Owned` call arguments are copied into outgoing call storage
                        // or registers before the call executes, so aliasing `result`
                        // to `copy_src` remains valid even if the callee mutates memory.
                        let all_owned = call.arguments.iter().all(|arg| match arg {
                            LegalizedScalarArgument::Structural { semantic, .. }
                                if semantic.place == result.place =>
                            {
                                semantic.access == StructuralAccess::Owned
                            }
                            LegalizedScalarArgument::Scalar { .. }
                            | LegalizedScalarArgument::Structural { .. } => true,
                        });
                        let no_binding = !call.access_bindings.iter().any(|binding| {
                            matches!(
                                call.arguments.get(binding.argument_index as usize),
                                Some(LegalizedScalarArgument::Structural { semantic, .. })
                                    if semantic.place == result.place
                            )
                        });
                        all_owned && no_binding
                    } else {
                        false
                    };
                    if last_use_safe {
                        same_block_unmutated_leaf_copies.push((row.operation, result.place));
                    }
                }
            }
            if !same_block_unmutated_leaf_copies.is_sorted() {
                same_block_unmutated_leaf_copies.sort_unstable();
            }
            same_block_unmutated_leaf_copies.dedup();
        }

        Self {
            mutated,
            needs_memory_home,
            deferred_locals,
            overwritten_before_read,
            direct_zero_stores,
            direct_indirect_return_records,
            same_block_unmutated_leaf_copies,
            mention_index: if retain_mention_index {
                mention_index
            } else {
                PlaceMentionIndex::default()
            },
            has_mention_index: retain_mention_index,
            pred_counts: if retain_mention_index && source.blocks.len() > 1 {
                pred_counts
            } else {
                Vec::new()
            },
        }
    }

    pub(crate) fn is_direct_indirect_return_record(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> bool {
        self.direct_indirect_return_records
            .binary_search(&(operation, place))
            .is_ok()
    }

    pub(crate) fn is_same_block_unmutated_leaf_copy(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> bool {
        self.same_block_unmutated_leaf_copies
            .binary_search(&(operation, place))
            .is_ok()
    }

    pub(crate) fn is_overwritten_before_read(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> bool {
        self.overwritten_before_read
            .binary_search(&(operation, place))
            .is_ok()
    }

    pub(crate) fn is_immutable_result(&self, place: PlaceId) -> bool {
        self.mutated.binary_search(&place).is_err()
    }

    pub(crate) fn is_fragment_eligible(&self, place: PlaceId) -> bool {
        self.mutated.binary_search(&place).is_err()
            && self.needs_memory_home.binary_search(&place).is_err()
    }

    /// True when `place` is an immutable source of a same-block `deferred_locals`
    /// transfer whose destination is read exclusively by static same-block
    /// `StructuralScalarFieldRead`s (so the value can stay in `TransportFragment`
    /// with zero stack slot and zero memory store, e.g. `vpmovmskb` -> `out: [u32; 1]` -> `out[0]`).
    pub(crate) fn is_deferred_fragment_eligible(
        &self,
        source: &NativeFunction<'_>,
        def_op: OperationId,
        place: PlaceId,
    ) -> bool {
        if self.mutated.binary_search(&place).is_ok() || self.has_opaque_sites() {
            return false;
        }
        let mut matched: Option<DeferredLocalAlias> = None;
        for &entry in &self.deferred_locals {
            if entry.source == place {
                if matched.is_some() {
                    return false;
                }
                matched = Some(entry);
            }
        }
        let Some(entry) = matched else {
            return false;
        };
        let mut def_block: Option<u32> = None;
        for &(_, block_index, inst_index) in self.mentions_of(place) {
            if inst_index == TERMINATOR_MENTION_SITE {
                return false;
            }
            let inst = &source.blocks[block_index as usize].instructions[inst_index as usize];
            if inst.operation == def_op {
                def_block = Some(block_index);
            } else if inst.operation != entry.store_op {
                return false;
            }
        }
        let Some(def_block) = def_block else {
            return false;
        };
        for &(_, block_index, inst_index) in self.mentions_of(entry.dest) {
            if inst_index == TERMINATOR_MENTION_SITE || block_index != def_block {
                return false;
            }
            let inst = &source.blocks[block_index as usize].instructions[inst_index as usize];
            if inst.operation == entry.establish_op || inst.operation == entry.store_op {
                continue;
            }
            let Some((read_place, offset, size)) =
                direct_fragment_scalar_read_geometry(source, inst)
            else {
                return false;
            };
            if read_place != entry.dest || offset != 0 || size != 4 {
                return false;
            }
        }
        true
    }

    pub(crate) fn is_immutable_source(&self, place: PlaceId) -> bool {
        if self
            .same_block_unmutated_leaf_copies
            .iter()
            .any(|&(_, copy_place)| copy_place == place)
        {
            return false;
        }
        self.mutated.binary_search(&place).is_err()
            || self
                .deferred_locals
                .binary_search_by_key(&place, |entry| entry.dest)
                .is_ok()
    }

    pub(crate) fn has_mention_index(&self) -> bool {
        self.has_mention_index
    }

    pub(crate) fn mentions_of(&self, place: PlaceId) -> &[(PlaceId, u32, u32)] {
        self.mention_index.mentions_of(place)
    }

    pub(crate) fn has_opaque_sites(&self) -> bool {
        !self.mention_index.opaque_sites.is_empty()
    }

    pub(crate) fn deferred_source_of(
        &self,
        dest: PlaceId,
    ) -> Option<(OperationId, OperationId, PlaceId)> {
        self.deferred_locals
            .binary_search_by_key(&dest, |entry| entry.dest)
            .ok()
            .map(|entry_index| {
                let entry = self.deferred_locals[entry_index];
                (entry.establish_op, entry.store_op, entry.source)
            })
    }

    pub(crate) fn is_deferred_establish(&self, operation: OperationId, place: PlaceId) -> bool {
        self.deferred_locals
            .binary_search_by_key(&place, |entry| entry.dest)
            .is_ok_and(|entry_index| self.deferred_locals[entry_index].establish_op == operation)
    }

    pub(crate) fn is_deferred_store(
        &self,
        operation: OperationId,
        dest: PlaceId,
        source_place: PlaceId,
    ) -> bool {
        self.deferred_locals
            .binary_search_by_key(&dest, |entry| entry.dest)
            .is_ok_and(|entry_index| {
                let entry = self.deferred_locals[entry_index];
                entry.store_op == operation && entry.source == source_place
            })
    }

    pub(crate) fn is_direct_zero_store_establish(
        &self,
        operation: OperationId,
        place: PlaceId,
    ) -> bool {
        self.direct_zero_stores
            .binary_search_by_key(&place, |entry| entry.zeroed_place)
            .is_ok_and(|entry_index| self.direct_zero_stores[entry_index].establish_op == operation)
    }

    pub(crate) fn is_direct_zero_store(&self, store_op: OperationId, value: PlaceId) -> bool {
        self.direct_zero_stores
            .binary_search_by_key(&value, |entry| entry.zeroed_place)
            .is_ok_and(|entry_index| self.direct_zero_stores[entry_index].store_op == store_op)
    }

    /// True when a 4-, 8-, or 16-byte packed result flows exclusively through
    /// optional deferred-local and single-field zero-offset wrapper forwarding
    /// into a direct GPR `ReturnAggregate`, so it can be extracted into GPR
    /// fragments without allocating a stack slot.
    pub(crate) fn packed_result_returns_in_gprs(
        &self,
        source: &NativeFunction<'_>,
        producer_op: OperationId,
        result_place: PlaceId,
        result_bytes: u32,
    ) -> bool {
        let Some(result_placement) = source.call_plan.result.as_ref() else {
            return false;
        };
        let is_gpr = |reg: &calling_conventions::MachineRegister| {
            !matches!(
                reg,
                calling_conventions::MachineRegister::Aarch64V(_)
                    | calling_conventions::MachineRegister::X86Xmm(_)
            )
        };
        let locations_match = match (result_bytes, result_placement.locations.as_slice()) {
            (
                16,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 8,
                    },
                    calling_conventions::ValueLocation::Register {
                        register: r1,
                        value_byte_offset: 8,
                        byte_size: 8,
                    },
                ],
            ) => is_gpr(r0) && is_gpr(r1),
            (
                8,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 8,
                    },
                ],
            ) => is_gpr(r0),
            (
                4,
                [
                    calling_conventions::ValueLocation::Register {
                        register: r0,
                        value_byte_offset: 0,
                        byte_size: 4,
                    },
                ],
            ) => is_gpr(r0),
            _ => false,
        };
        if result_placement.shape.byte_size != result_bytes
            || !locations_match
            || source.structural.is_none()
        {
            return false;
        }
        let mut current = result_place;
        let mut current_producer = producer_op;
        for _ in 0..5 {
            let mut next_hop: Option<(OperationId, PlaceId)> = None;
            let mut saw_return = false;
            for &(opaque_block, opaque_inst) in &self.mention_index.opaque_sites {
                let row = &source.blocks[opaque_block as usize].instructions[opaque_inst as usize];
                if row.operation != current_producer
                    && !self.is_deferred_establish(row.operation, current)
                {
                    return false;
                }
            }
            for &(_, mention_block, mention_inst) in self.mention_index.mentions_of(current) {
                let block = &source.blocks[mention_block as usize];
                if mention_inst == TERMINATOR_MENTION_SITE {
                    match &block.terminator {
                        LegalizedScalarTerminator::Return(_) => {
                            if next_hop.is_some() {
                                return false;
                            }
                            saw_return = true;
                        }
                        LegalizedScalarTerminator::Jump { .. }
                        | LegalizedScalarTerminator::Conditional { .. }
                        | LegalizedScalarTerminator::StructuralCase { .. }
                        | LegalizedScalarTerminator::ReturnCleanup { .. }
                        | LegalizedScalarTerminator::InvokeNoNormal { .. }
                        | LegalizedScalarTerminator::PrivilegeExit { .. } => return false,
                        LegalizedScalarTerminator::EliminateEmpty { .. }
                        | LegalizedScalarTerminator::ExternalCompletion { .. }
                        | LegalizedScalarTerminator::Crash { .. } => {}
                    }
                    continue;
                }
                let row = &block.instructions[mention_inst as usize];
                if row.operation == current_producer
                    || self.is_deferred_establish(row.operation, current)
                {
                    continue;
                }
                if next_hop.is_some() {
                    return false;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                match &row.kind {
                    Kind::StoreStructuralField {
                        destination, value, ..
                    } if *value == current
                        && self.is_deferred_store(
                            row.operation,
                            destination.place(),
                            current,
                        ) =>
                    {
                        next_hop = Some((row.operation, destination.place()));
                    }
                    Kind::StructuralLeafCopy {
                        result,
                        source: copy_src,
                        byte_offset,
                        shape,
                        indices,
                        path,
                        ..
                    } if *copy_src == current
                        && matches!(
                            path,
                            operation_operands::structural_stores::StructuralCopyPath::Ordinary(
                                segments
                            ) if segments.is_empty()
                        )
                        && *byte_offset == 0
                        && shape.byte_size == result_bytes
                        && indices.is_empty()
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && matches!(
                            result.multiplicity,
                            terminal_psi::StructuralMultiplicity::Unrestricted
                                | terminal_psi::StructuralMultiplicity::Affine
                        )
                        && !is_view_descriptor(source, result.structural_type)
                        && self.is_fragment_eligible(result.place)
                        && self.is_immutable_source(current) =>
                    {
                        next_hop = Some((row.operation, result.place));
                    }
                    Kind::EstablishRecord {
                        result,
                        fields: initializers,
                        shape,
                        ..
                    } if shape.byte_size == result_bytes
                        && result.claims.is_empty()
                        && result.qualification_establishments.is_empty()
                        && matches!(
                            result.multiplicity,
                            terminal_psi::StructuralMultiplicity::Unrestricted
                                | terminal_psi::StructuralMultiplicity::Affine
                        )
                        && !is_view_descriptor(source, result.structural_type)
                        && self.is_immutable_result(result.place)
                        && self.is_immutable_source(current)
                        && initializers.len() == 1
                        && matches!(
                            &initializers[0].value,
                            RecordFieldValue::Structural(arg)
                                if arg.place == current
                                    && arg.access == StructuralAccess::Owned
                                    && arg.path.is_empty()
                        )
                        && crate::instruction_selection::selection::record_input::fields(
                            source, row,
                        )
                        .is_some_and(|fields| {
                            matches!(
                                fields.as_slice(),
                                [(0, field_shape, _)]
                                    if field_shape.byte_size == shape.byte_size
                                        && field_shape.alignment >= shape.alignment
                            )
                        })
                        && crate::instruction_selection::selection::reference_input::root_type(
                            source, current,
                        )
                        .is_some_and(|root| {
                            !is_view_descriptor(source, root)
                                && source.geometry().shape(root).ok().is_some_and(|src_shape| {
                                    src_shape.byte_size >= shape.byte_size
                                        && src_shape.alignment >= shape.alignment
                                })
                                && crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
                                    root,
                                    crate::instruction_selection::selection::arrival_parameter_input::parameter(
                                        source, current,
                                    ),
                                    &[],
                                    source.geometry(),
                                )
                                .is_some_and(|geometry| {
                                    geometry.readable
                                        && geometry.byte_offset == 0
                                        && geometry.pointer_slots.is_empty()
                                        && geometry.elements.is_empty()
                                })
                        }) =>
                    {
                        next_hop = Some((row.operation, result.place));
                    }
                    _ => return false,
                }
            }
            if saw_return {
                return next_hop.is_none();
            }
            let Some((hop_op, hop_place)) = next_hop else {
                return false;
            };
            current_producer = hop_op;
            current = hop_place;
        }
        false
    }

    /// True when a 16-byte packed result flows (optionally through deferred
    /// local stores across straight-line single-predecessor blocks) exclusively
    /// to later packed vector consumers along that same straight-line chain,
    /// never escaping through other instructions, terminators, or other blocks.
    pub(crate) fn packed_result_is_local_vector_only(
        &self,
        source: &NativeFunction<'_>,
        producer_op: OperationId,
        result_place: PlaceId,
        consumer_admits: impl Fn(&LegalizedScalarInstruction, PlaceId) -> bool,
    ) -> bool {
        if source.structural.is_none() {
            return false;
        }
        let Some((def_block_idx, def_inst_idx)) = self
            .mention_index
            .mentions_of(result_place)
            .iter()
            .find_map(|&(_, b_u32, i_u32)| {
                if i_u32 == TERMINATOR_MENTION_SITE {
                    return None;
                }
                let b_idx = b_u32 as usize;
                let i_idx = i_u32 as usize;
                (source.blocks[b_idx].instructions[i_idx].operation == producer_op)
                    .then_some((b_idx, i_idx))
            })
        else {
            return false;
        };
        // Fast-path single-block chains without heap allocation when `def_block`
        // does not end in a plain ascending jump, reusing precomputed `pred_counts`.
        let first_ascending_target = match &source.blocks[def_block_idx].terminator {
            LegalizedScalarTerminator::Jump { successor, .. }
                if successor.structural_bindings.is_empty()
                    && successor.cleanup_calls.is_empty() =>
            {
                source.block_index(successor.target).filter(|&next_idx| {
                    next_idx > def_block_idx
                        && source.blocks[next_idx].id != source.entry_block
                        && source.blocks[next_idx].structural_parameters.is_empty()
                })
            }
            LegalizedScalarTerminator::EliminateEmpty { .. }
            | LegalizedScalarTerminator::InvokeNoNormal { .. }
            | LegalizedScalarTerminator::ExternalCompletion { .. }
            | LegalizedScalarTerminator::Crash { .. }
            | LegalizedScalarTerminator::PrivilegeExit { .. }
            | LegalizedScalarTerminator::StructuralCase { .. }
            | LegalizedScalarTerminator::Return(_)
            | LegalizedScalarTerminator::ReturnCleanup { .. }
            | LegalizedScalarTerminator::Jump { .. }
            | LegalizedScalarTerminator::Conditional { .. } => None,
        };
        let mut inline_chain = [def_block_idx; 8];
        let mut inline_chain_len = 1usize;
        let mut overflow_chain: Vec<usize> = Vec::new();
        if let Some(first_next) = first_ascending_target {
            let pred_counts = &self.pred_counts;
            // Build the straight-line single-predecessor block chain starting at
            // `def_block_idx` in strictly ascending block index order so lowering
            // always visits the producer before every consumer in the chain.
            if pred_counts.get(first_next).copied() == Some(1) {
                inline_chain[1] = first_next;
                inline_chain_len = 2;
                let mut cur_block = first_next;
                while let LegalizedScalarTerminator::Jump { successor, .. } =
                    &source.blocks[cur_block].terminator
                {
                    if !successor.structural_bindings.is_empty()
                        || !successor.cleanup_calls.is_empty()
                    {
                        break;
                    }
                    let Some(next_idx) = source.block_index(successor.target) else {
                        break;
                    };
                    if next_idx <= cur_block
                        || pred_counts.get(next_idx).copied() != Some(1)
                        || source.blocks[next_idx].id == source.entry_block
                        || !source.blocks[next_idx].structural_parameters.is_empty()
                    {
                        break;
                    }
                    if overflow_chain.is_empty() && inline_chain_len < inline_chain.len() {
                        inline_chain[inline_chain_len] = next_idx;
                        inline_chain_len += 1;
                    } else {
                        if overflow_chain.is_empty() {
                            overflow_chain.reserve(inline_chain_len + 4);
                            overflow_chain.extend_from_slice(&inline_chain[..inline_chain_len]);
                        }
                        overflow_chain.push(next_idx);
                    }
                    cur_block = next_idx;
                }
            }
        }
        let chain: &[usize] = if !overflow_chain.is_empty() {
            &overflow_chain
        } else {
            &inline_chain[..inline_chain_len]
        };
        let block_in_chain = |b_idx: usize| -> bool {
            if chain.len() == 1 {
                b_idx == def_block_idx
            } else {
                chain.binary_search(&b_idx).is_ok()
            }
        };
        let mut current = result_place;
        let mut current_pos = (def_block_idx, def_inst_idx);
        for _ in 0..4 {
            let mut next_hop: Option<((usize, usize), PlaceId)> = None;
            let mut packed_consumers = 0usize;
            for &(opaque_block, opaque_inst) in &self.mention_index.opaque_sites {
                let b_idx = opaque_block as usize;
                let i_idx = opaque_inst as usize;
                let inst = &source.blocks[b_idx].instructions[i_idx];
                if (b_idx, i_idx) == current_pos
                    || self.is_deferred_establish(inst.operation, current)
                {
                    continue;
                }
                if !block_in_chain(b_idx) || (b_idx, i_idx) < current_pos {
                    return false;
                }
                if next_hop.is_none() && consumer_admits(inst, current) {
                    packed_consumers += 1;
                } else {
                    return false;
                }
            }
            for &(_, mention_block, mention_inst) in self.mention_index.mentions_of(current) {
                if mention_inst == TERMINATOR_MENTION_SITE {
                    return false;
                }
                let b_idx = mention_block as usize;
                let i_idx = mention_inst as usize;
                let inst = &source.blocks[b_idx].instructions[i_idx];
                if (b_idx, i_idx) == current_pos
                    || self.is_deferred_establish(inst.operation, current)
                {
                    continue;
                }
                if !block_in_chain(b_idx) || (b_idx, i_idx) < current_pos {
                    return false;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                match &inst.kind {
                    Kind::StoreStructuralField {
                        destination, value, ..
                    } if *value == current
                        && self.is_deferred_store(inst.operation, destination.place(), current) =>
                    {
                        if next_hop.is_some() || packed_consumers > 0 {
                            return false;
                        }
                        next_hop = Some(((b_idx, i_idx), destination.place()));
                    }
                    _ if next_hop.is_none() && consumer_admits(inst, current) => {
                        packed_consumers += 1;
                    }
                    _ => return false,
                }
            }
            if let Some((hop_pos, hop_place)) = next_hop {
                current_pos = hop_pos;
                current = hop_place;
            } else {
                return packed_consumers > 0;
            }
        }
        false
    }
}

fn for_each_return_value_place(
    value: &legalized_operations::LegalizedScalarReturnValue,
    mut visit: impl FnMut(PlaceId),
) {
    match value {
        legalized_operations::LegalizedScalarReturnValue::SharedDescriptor { place }
        | legalized_operations::LegalizedScalarReturnValue::StructuralParameter { place } => {
            visit(*place);
        }
        legalized_operations::LegalizedScalarReturnValue::Structural { source } => match source {
            legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                result, ..
            } => visit(result.place),
            legalized_operations::LegalizedStructuralCaseSource::Parameter { declaration }
            | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                declaration,
            }
            | legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                declaration,
                ..
            } => visit(declaration.place),
        },
        legalized_operations::LegalizedScalarReturnValue::Unit
        | legalized_operations::LegalizedScalarReturnValue::Value { .. } => {}
    }
}

fn for_each_call_place(
    call: &legalized_operations::LegalizedScalarCall,
    mut visit: impl FnMut(PlaceId),
) {
    for arg in &call.arguments {
        if let legalized_operations::LegalizedScalarArgument::Structural { semantic, .. } = arg {
            visit(semantic.place);
        }
    }
}

fn for_each_successor_place(
    successor: &legalized_operations::LegalizedScalarSuccessor,
    mut visit: impl FnMut(PlaceId),
) {
    for binding in &successor.structural_bindings {
        visit(binding.semantic.argument.place);
    }
    for (_, call) in &successor.cleanup_calls {
        for_each_call_place(call, &mut visit);
    }
}

// :PlaceMentionParity — `for_each_instruction_place` and `instruction_mentions_place` must agree
// on which `Kind` variants have exact place sets vs. conservative wildcard mentions, or the
// mention index and straight-line intervening-mention walk will disagree on opaque ops.
fn for_each_instruction_place(
    row: &LegalizedScalarInstruction,
    mut visit: impl FnMut(PlaceId),
) -> bool {
    match &row.kind {
        Kind::PackedIntegerUnary { source, result, .. }
        | Kind::PackedFloatUnary { source, result, .. } => {
            visit(source.place);
            visit(result.place);
            true
        }
        Kind::PackedIntegerBinary {
            left,
            right,
            result,
            ..
        }
        | Kind::PackedFloatBinary {
            left,
            right,
            result,
            ..
        } => {
            visit(left.place);
            visit(right.place);
            visit(result.place);
            true
        }
        Kind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            result,
            ..
        }
        | Kind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            result,
            ..
        } => {
            visit(first_operand.place);
            visit(second_operand.place);
            visit(third_operand.place);
            visit(result.place);
            true
        }
        Kind::EstablishRecord { result, fields, .. }
        | Kind::EstablishCase { result, fields, .. } => {
            visit(result.place);
            for field in fields {
                if let RecordFieldValue::Structural(arg) = &field.value {
                    visit(arg.place);
                }
            }
            true
        }
        Kind::EstablishStructuralArray {
            result, elements, ..
        } => {
            visit(result.place);
            for arg in elements {
                visit(arg.place);
            }
            true
        }
        Kind::EstablishScalarArray { result, .. }
        | Kind::EstablishZeroedStructural { result, .. }
        | Kind::EstablishStructuralLocal { result, .. }
        | Kind::EstablishPrimitiveLocal { result, .. } => {
            visit(result.place);
            true
        }
        Kind::StructuralLeafCopy { result, source, .. } => {
            visit(result.place);
            visit(*source);
            true
        }
        Kind::StoreStructuralField {
            destination, value, ..
        } => {
            visit(destination.place());
            visit(*value);
            true
        }
        Kind::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. },
            ..
        } => {
            visit(*source);
            true
        }
        Kind::PrimitiveScalarRead { source, .. }
        | Kind::StructuralCaseMembership { source, .. } => {
            visit(*source);
            true
        }
        Kind::StructuralScalarFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. }
        | Kind::ByteSequenceRead { source, .. }
        | Kind::ByteSequenceLength { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::ElementViewLength { source, .. } => {
            visit(source.place);
            true
        }
        Kind::ByteSequenceEqual { left, right } => {
            visit(left.source());
            visit(right.source());
            true
        }
        Kind::ByteSequencePredicate { operand, .. } => {
            visit(operand.source());
            true
        }
        Kind::EstablishByteSequenceConcatenation {
            result,
            left,
            right,
            ..
        } => {
            visit(result.place);
            visit(left.source());
            visit(right.source());
            true
        }
        Kind::StructuralScalarFieldStore { destination, .. }
        | Kind::WriteOnlyPrimitiveStore { destination, .. } => {
            visit(destination.place());
            true
        }
        Kind::PrimitiveLocalStore { destination, .. } => {
            visit(*destination);
            true
        }
        Kind::ByteSequenceStore {
            destination,
            source,
            ..
        } => {
            visit(*destination);
            visit(*source);
            true
        }
        Kind::StructuralByteSequenceFieldStore {
            destination,
            source,
            ..
        } => {
            visit(destination.place);
            visit(*source);
            true
        }
        Kind::StructuralByteViewFieldStore { destination, .. }
        | Kind::StructuralByteSequenceFieldByteStore { destination, .. }
        | Kind::ByteSequenceWrite { destination, .. }
        | Kind::ElementViewWrite { destination, .. } => {
            visit(destination.place);
            true
        }
        Kind::Call(call) => {
            for_each_call_place(call, &mut visit);
            if let Some(result) = &call.structural_result {
                visit(result.place);
            }
            true
        }
        Kind::NormalizedForeignCall(call) => {
            for arg in &call.structural_arguments {
                visit(arg.place);
            }
            true
        }
        Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::BoundarySettlement(_)
        | Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. } => true,
        Kind::ByteSequenceSubslice { result, source, .. }
        | Kind::ElementViewSubslice { result, source, .. }
        | Kind::ElementViewFixedArray { result, source, .. }
        | Kind::EstablishReference { result, source, .. }
        | Kind::EstablishAccessReference { result, source, .. }
        | Kind::UpgradeMutability { result, source, .. } => {
            visit(result.place);
            visit(source.place);
            true
        }
        Kind::EstablishElementView {
            result,
            destination,
            source,
            ..
        } => {
            visit(result.place);
            visit(*destination);
            visit(source.place);
            true
        }
        Kind::BorrowAt { result, .. }
        | Kind::EstablishNativeCodeLayout { result, .. }
        | Kind::EstablishActivationClaim { result, .. } => {
            visit(result.place);
            true
        }
        Kind::ReleaseReference { source, .. }
        | Kind::ObserveStorageLocation { source, .. }
        | Kind::GlobalDescriptorTable { source, .. }
        | Kind::FxState { source, .. } => {
            visit(*source);
            true
        }
        Kind::DecomposeStructuralValue { subject, .. } => {
            visit(subject.place);
            true
        }
        Kind::ReleaseActivationClaim { source, .. } => {
            visit(source.place);
            true
        }
        Kind::SplitActivationClaim { result, source, .. } => {
            visit(result.place);
            visit(source.place);
            true
        }
        Kind::MergeActivationClaim {
            result,
            lower,
            upper,
            ..
        } => {
            visit(result.place);
            visit(lower.place);
            visit(upper.place);
            true
        }
        Kind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => {
            visit(gdt.place);
            visit(task_state.place);
            visit(scratch.place);
            true
        }
        Kind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            visit(gdt.place);
            visit(scratch.place);
            true
        }
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicAccess { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::EstablishByteSequenceLiteral { .. } => false,
    }
}

fn for_each_terminator_place(
    terminator: &LegalizedScalarTerminator,
    mut visit: impl FnMut(PlaceId),
) {
    match terminator {
        LegalizedScalarTerminator::Return(returned) => {
            for_each_return_value_place(&returned.value, visit);
        }
        LegalizedScalarTerminator::ReturnCleanup {
            returned, calls, ..
        } => {
            for_each_return_value_place(&returned.value, &mut visit);
            for (_, call) in calls {
                for_each_call_place(call, &mut visit);
            }
        }
        LegalizedScalarTerminator::Jump { successor, .. } => {
            for_each_successor_place(successor, visit);
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            for_each_successor_place(when_true, &mut visit);
            for_each_successor_place(when_false, visit);
        }
        LegalizedScalarTerminator::StructuralCase {
            source: subject,
            cases,
            ..
        } => {
            let subject_place = match subject {
                legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                    result,
                    ..
                } => result.place,
                legalized_operations::LegalizedStructuralCaseSource::Parameter { declaration }
                | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                    declaration,
                }
                | legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                    declaration,
                    ..
                } => declaration.place,
            };
            visit(subject_place);
            for case in cases {
                for binding in &case.structural_bindings {
                    visit(binding.semantic.argument.place);
                }
                for (_, call) in &case.cleanup_calls {
                    for_each_call_place(call, &mut visit);
                }
            }
        }
        LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
            for_each_call_place(call, visit);
        }
        LegalizedScalarTerminator::ExternalCompletion {
            structural_arguments,
            ..
        } => {
            for arg in structural_arguments {
                visit(arg.place);
            }
        }
        LegalizedScalarTerminator::PrivilegeExit {
            restored_registers: Some(regs),
            ..
        } => {
            visit(regs.source);
        }
        LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit {
            restored_registers: None,
            ..
        } => {}
    }
}

fn call_mentions_place(call: &legalized_operations::LegalizedScalarCall, target: PlaceId) -> bool {
    call.arguments.iter().any(|arg| {
        matches!(
            arg,
            legalized_operations::LegalizedScalarArgument::Structural { semantic, .. }
                if semantic.place == target
        )
    })
}

pub(crate) fn is_view_descriptor(source: &NativeFunction<'_>, ty: StructuralTypeId) -> bool {
    source.structural.as_ref().is_some_and(|_| {
        source
            .geometry()
            .declaration(ty)
            .is_ok_and(|decl| decl.shape.is_view_descriptor())
    })
}

/// Returns `(place, byte_offset, byte_size)` when `row` is a direct,
/// canonical, non-fragmented 1/2/4/8-byte scalar read (`StructuralScalarFieldRead`
/// or `PrimitiveScalarRead`) with no runtime indices and no pointer indirections.
pub(crate) fn direct_fragment_scalar_read_geometry(
    source: &NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
) -> Option<(PlaceId, u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let expected_place = match &row.kind {
        Kind::StructuralScalarFieldRead {
            source: argument,
            case: None,
            ..
        } if argument.path.is_empty() => argument.place,
        Kind::PrimitiveScalarRead {
            source: place,
            indices,
            ..
        } if indices.is_empty() => *place,
        _ => return None,
    };
    let definition = row.result?;
    let (place, byte_offset, pointer_slots) =
        crate::instruction_selection::selection::primitive_local_input::read_geometry(source, row)?;
    if place != expected_place || !pointer_slots.is_empty() {
        return None;
    }
    if crate::instruction_selection::selection::primitive_local_input::read_storage_fragments(
        source, row,
    )
    .is_some()
    {
        return None;
    }
    let codec = crate::instruction_selection::selection::primitive_local_input::read_storage_codec(
        source, row,
    )?;
    let canonical =
        runtime_abi::ScalarStorageCodec::from_scalar(definition.scalar_type.as_checking())?;
    if codec != canonical || !matches!(codec.byte_size(), 1 | 2 | 4 | 8) {
        return None;
    }
    let shape =
        calling_conventions::terminal_layout::register_storage_shape(definition.scalar_type)?;
    if shape.byte_size != u32::from(codec.byte_size()) {
        return None;
    }
    Some((place, byte_offset, shape.byte_size))
}

fn fragment_compatible_call_argument(target: &target_vocabulary::TargetStructuralArgument) -> bool {
    if target.shape.byte_size == 0 || target.shape.byte_size > 16 {
        return false;
    }
    if crate::instruction_selection::selection::aggregate_result_input::indirect_argument(
        &target.destination,
    )
    .is_some()
    {
        return true;
    }
    target
        .destination
        .locations
        .iter()
        .all(|location| match location {
            calling_conventions::ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            }
            | calling_conventions::ValueLocation::Stack {
                value_byte_offset,
                byte_size,
                ..
            } => {
                *byte_size > 0
                    && value_byte_offset
                        .checked_add(*byte_size)
                        .is_some_and(|end| {
                            end <= target.shape.byte_size && *value_byte_offset / 8 == (end - 1) / 8
                        })
            }
            _ => false,
        })
}

fn return_placement_fragment_compatible(
    placement: Option<&calling_conventions::ValuePlacement>,
) -> bool {
    let Some(placement) = placement else {
        return false;
    };
    if !crate::instruction_selection::selection::aggregate_result_input::direct_fragments(placement)
        || crate::instruction_selection::selection::aggregate_result_input::indirect_result(
            placement,
        )
        .is_some()
    {
        return false;
    }
    let total = placement.shape.byte_size;
    if total == 0 || total > 16 {
        return false;
    }
    placement.locations.iter().all(|location| match location {
        calling_conventions::ValueLocation::Register {
            value_byte_offset,
            byte_size,
            ..
        } => {
            (*value_byte_offset == 0 && *byte_size == total.min(8))
                || (*value_byte_offset == 8 && total > 8 && *byte_size == total - 8)
        }
        calling_conventions::ValueLocation::Stack { .. }
        | calling_conventions::ValueLocation::Indirect { .. } => false,
    })
}

// :PlaceMentionParity
fn instruction_mentions_place(row: &LegalizedScalarInstruction, target: PlaceId) -> bool {
    !instruction_is_disjoint_from_place(row, target)
}

fn instruction_is_disjoint_from_place(row: &LegalizedScalarInstruction, target: PlaceId) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only explicitly proved disjoint or non-matching variants return true; all other instructions conservatively stop intervening-mention scans"
    )]
    match &row.kind {
        Kind::PackedIntegerUnary { source, result, .. }
        | Kind::PackedFloatUnary { source, result, .. } => {
            source.place != target && result.place != target
        }
        Kind::PackedIntegerBinary {
            left,
            right,
            result,
            ..
        }
        | Kind::PackedFloatBinary {
            left,
            right,
            result,
            ..
        } => left.place != target && right.place != target && result.place != target,
        Kind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            result,
            ..
        }
        | Kind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            result,
            ..
        } => {
            first_operand.place != target
                && second_operand.place != target
                && third_operand.place != target
                && result.place != target
        }
        Kind::EstablishRecord { result, fields, .. }
        | Kind::EstablishCase { result, fields, .. } => {
            result.place != target
                && !fields.iter().any(|field| match &field.value {
                    RecordFieldValue::Structural(arg) => arg.place == target,
                    RecordFieldValue::Uninitialized
                    | RecordFieldValue::PendingScalar { .. }
                    | RecordFieldValue::Scalar { .. } => false,
                })
        }
        Kind::EstablishStructuralArray {
            result, elements, ..
        } => result.place != target && !elements.iter().any(|arg| arg.place == target),
        Kind::EstablishScalarArray { result, .. }
        | Kind::EstablishZeroedStructural { result, .. }
        | Kind::EstablishStructuralLocal { result, .. }
        | Kind::EstablishPrimitiveLocal { result, .. } => result.place != target,
        Kind::StructuralLeafCopy { result, source, .. } => {
            result.place != target && *source != target
        }
        Kind::StoreStructuralField {
            destination, value, ..
        } => destination.place() != target && *value != target,
        Kind::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. },
            ..
        } => *source != target,
        Kind::PrimitiveScalarRead { source, .. }
        | Kind::StructuralCaseMembership { source, .. } => *source != target,
        Kind::StructuralScalarFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. }
        | Kind::ByteSequenceRead { source, .. }
        | Kind::ByteSequenceLength { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::ElementViewLength { source, .. } => source.place != target,
        Kind::ByteSequenceEqual { left, right } => {
            left.source() != target && right.source() != target
        }
        Kind::ByteSequencePredicate { operand, .. } => operand.source() != target,
        Kind::EstablishByteSequenceConcatenation {
            result,
            left,
            right,
            ..
        } => result.place != target && left.source() != target && right.source() != target,
        Kind::StructuralScalarFieldStore { destination, .. }
        | Kind::WriteOnlyPrimitiveStore { destination, .. } => destination.place() != target,
        Kind::PrimitiveLocalStore { destination, .. } => *destination != target,
        Kind::ByteSequenceStore {
            destination,
            source,
            ..
        } => *destination != target && *source != target,
        Kind::StructuralByteSequenceFieldStore {
            destination,
            source,
            ..
        } => destination.place != target && *source != target,
        Kind::StructuralByteViewFieldStore { destination, .. }
        | Kind::StructuralByteSequenceFieldByteStore { destination, .. }
        | Kind::ByteSequenceWrite { destination, .. }
        | Kind::ElementViewWrite { destination, .. } => destination.place != target,
        Kind::Call(call) => {
            !call_mentions_place(call, target)
                && !call
                    .structural_result
                    .as_ref()
                    .is_some_and(|result| result.place == target)
        }
        Kind::NormalizedForeignCall(call) => !call
            .structural_arguments
            .iter()
            .any(|arg| arg.place == target),
        // Scalar-only instructions never touch structural places.
        Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::BoundarySettlement(_)
        | Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. } => true,
        // Any other instruction conservatively stops intervening-mention scans.
        _ => false,
    }
}

/// Conservative check for whether `row` can write to pre-existing memory or invoke
/// a callee that may mutate pre-existing memory. Exhaustive over `Kind` so newly
/// added instructions must be explicitly classified.
fn instruction_may_mutate_existing_memory(row: &LegalizedScalarInstruction) -> bool {
    match &row.kind {
        // Pure scalar operations and read-only queries never write memory.
        Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::BoundarySettlement(_)
        | Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. }
        | Kind::StructuralScalarFieldRead { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ByteSequenceEqual { .. }
        | Kind::ByteSequencePredicate { .. }
        | Kind::ElementViewRead { .. }
        | Kind::ElementViewLength { .. }
        // Fresh structural initializations only write their own newly established place.
        | Kind::StructuralLeafCopy { .. }
        | Kind::EstablishRecord { .. }
        | Kind::EstablishCase { .. }
        | Kind::EstablishStructuralArray { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::EstablishByteSequenceConcatenation { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatTernary { .. } => false,
        // Calls, stores, descriptor mutations, atomics, and host/machine effects may
        // mutate existing memory.
        Kind::Call(_)
        | Kind::NormalizedForeignCall(_)
        | Kind::StoreStructuralField { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::StructuralByteSequenceFieldStore { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::StructuralByteSequenceFieldByteStore { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::EstablishReference { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::EstablishElementView { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishActivationClaim { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::ReleaseReference { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicAccess { .. }
        | Kind::AtomicFence { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. } => true,
    }
}

#[cfg(test)]
mod tests;
