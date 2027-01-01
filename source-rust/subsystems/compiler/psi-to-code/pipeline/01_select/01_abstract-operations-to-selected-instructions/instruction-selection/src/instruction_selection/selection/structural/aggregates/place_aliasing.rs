// Conservative immutable aggregate place-aliasing analysis for Stage 05 instruction selection,
// identifying places that can reuse existing pointers, live in register fragments, skip dead zero-fills,
// or construct directly into an indirect return buffer.

use crate::instruction_selection::native_geometry::NativeFunction;
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstructionKind as Kind,
    LegalizedScalarTerminator,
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
}

impl PlaceMentionIndex {
    fn build(source: &NativeFunction<'_>) -> Self {
        let mut entries: Vec<(PlaceId, u32, u32)> = Vec::new();
        for (block_index, block) in source.blocks.iter().enumerate() {
            let block_u32 = block_index as u32;
            for (instruction_index, row) in block.instructions.iter().enumerate() {
                let inst_u32 = instruction_index as u32;
                for_each_instruction_place(row, |place| {
                    entries.push((place, block_u32, inst_u32));
                });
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
        Self { entries }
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
    /// Flat sorted mention index retained for local register transport queries.
    mention_index: PlaceMentionIndex,
    /// True when `mention_index` was built and retained for downstream queries.
    has_mention_index: bool,
    /// Incoming CFG edge count per block, computed once when needed by deferred
    /// locals or multi-block packed vector chains.
    pred_counts: Vec<u32>,
}

impl PlaceAliasingFacts {
    #[cfg(test)]
    pub(crate) fn analyze(
        source: &NativeFunction<'_>,
        has_non_escaping_vector_places: bool,
    ) -> Self {
        Self::analyze_in(
            source,
            has_non_escaping_vector_places,
            &mut Default::default(),
            &mut Default::default(),
        )
    }

    pub(crate) fn recycle(self) -> (Vec<PlaceId>, Vec<PlaceId>) {
        (self.mutated, self.needs_memory_home)
    }

    pub(crate) fn analyze_in(
        source: &NativeFunction<'_>,
        has_non_escaping_vector_places: bool,
        mutations: &mut Vec<PlaceId>,
        homes: &mut Vec<PlaceId>,
    ) -> Self {
        let mut mutated = std::mem::take(mutations);
        let mut needs_memory_home = std::mem::take(homes);
        if source.structural.is_none() {
            return Self {
                mutated,
                needs_memory_home,
                ..Self::default()
            };
        }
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
        let mut has_small_scalar_array = false;
        let mut has_direct_scalar_read = false;

        let mark = |list: &mut Vec<PlaceId>, place: PlaceId| {
            list.push(place);
        };

        // 1. Function structural parameters: `SharedBorrow` parameters are always
        //    immutable, and unrestricted/affine non-descriptor `Owned` parameters
        //    are immutable unless mutated or mutably borrowed in the body.
        if let Some(structural) = source.structural.as_ref() {
            for parameter in structural.parameters.iter() {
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
            for argument in call.arguments.iter() {
                if let LegalizedScalarArgument::Structural {
                    semantic,
                    target,
                    indices,
                } = argument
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
            for binding in call.access_bindings.iter() {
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
        let scan_instructions = source.blocks.first().is_none_or(|block| {
            let slab = block.instructions.slab();
            slab.has_structural_ops()
                || !slab.cold_calls.is_empty()
                || !slab.cold_foreign_calls.is_empty()
        });
        for block in &source.blocks {
            if !scan_instructions {
                continue;
            }
            for row in block.instructions.iter() {
                if let Some(call) = row.call_ref() {
                    mark_call(
                        call,
                        true,
                        &mut mutated,
                        &mut other_mutated,
                        &mut needs_memory_home,
                    );
                    continue;
                }
                if let Some(call) = row.foreign_call() {
                    if let Some(home) = call.result.structural_home() {
                        needs_memory_home.push(home.place());
                    }
                    for arg in call.structural_arguments.iter() {
                        mutated.push(arg.place);
                        other_mutated.push(arg.place);
                    }
                    continue;
                }
                let Some(kind) = row.structural() else {
                    continue;
                };
                match kind {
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
                        for field in fields.iter() {
                            if let RecordFieldValue::Structural(argument) = &field.value
                                && (argument.access != StructuralAccess::Owned
                                    || !argument.path.is_empty())
                            {
                                needs_memory_home.push(argument.place);
                            }
                        }
                        pointer_backed.push((result.place, result.structural_type));
                        mark_result_if_restricted(result, &mut mutated, &mut other_mutated);
                    }
                    Kind::EstablishStructuralArray {
                        result, elements, ..
                    } => {
                        for argument in elements.iter() {
                            needs_memory_home.push(argument.place);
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
                        has_small_scalar_array |=
                            super::scalar_array::fragment_width(*storage).is_some();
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
                        for field in fields.iter() {
                            if let RecordFieldValue::Structural(argument) = &field.value
                                && (argument.access != StructuralAccess::Owned
                                    || !argument.path.is_empty())
                            {
                                needs_memory_home.push(argument.place);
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
                    }
                    | Kind::StructuralByteViewFieldStore {
                        destination,
                        source: source_place,
                        ..
                    } => {
                        mutated.push(destination.place);
                        other_mutated.push(destination.place);
                        needs_memory_home.push(*source_place);
                    }
                    Kind::StructuralByteSequenceFieldByteStore { destination, .. }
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
                        for argument in arguments.iter() {
                            mutated.push(argument.place);
                            other_mutated.push(argument.place);
                        }
                        for call in calls.iter() {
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
                            replacement: Some((argument, _)),
                            ..
                        } = transfer
                        {
                            needs_memory_home.push(argument.place);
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
                        for argument in call.structural_arguments.iter() {
                            mutated.push(argument.place);
                            other_mutated.push(argument.place);
                        }
                    }
                    Kind::StructuralScalarFieldRead {
                        source: argument, ..
                    } => {
                        let fragment_ok = direct_fragment_scalar_read_geometry(source, row)
                            .is_some_and(|(place, offset, size)| {
                                place == argument.place
                                    && size > 0
                                    && offset / 8 == (offset + size - 1) / 8
                            });
                        if !fragment_ok {
                            needs_memory_home.push(argument.place);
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
                        has_direct_scalar_read |= fragment_ok;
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
                    Kind::StructuralByteSequenceFieldRead {
                        source: argument, ..
                    }
                    | Kind::StructuralByteSequenceFieldLength {
                        source: argument, ..
                    }
                    | Kind::ByteSequenceRead {
                        source: argument, ..
                    }
                    | Kind::ByteSequenceLength {
                        source: argument, ..
                    }
                    | Kind::ElementViewRead {
                        source: argument, ..
                    }
                    | Kind::ElementViewLength {
                        source: argument, ..
                    } => {
                        needs_memory_home.push(argument.place);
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
                    | Kind::ScalarSelect { .. }
                    | Kind::ScalarClassify { .. }
                    | Kind::ScalarDeclassify { .. }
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
                    | Kind::WideIntegerConstant { .. }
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
                    for (_, call) in calls.iter() {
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
                    for argument in structural_arguments.iter() {
                        needs_memory_home.push(argument.place);
                        if argument.access != StructuralAccess::SharedBorrow {
                            mutated.push(argument.place);
                            other_mutated.push(argument.place);
                        }
                    }
                }
                LegalizedScalarTerminator::Jump { successor, .. } => {
                    mark_bindings(
                        &successor.structural_bindings,
                        &mut mutated,
                        &mut other_mutated,
                    );
                    for (_, call) in successor.cleanup_calls.iter() {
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
                        .chain(when_false.cleanup_calls.iter())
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
                    for case in cases.iter() {
                        mark_bindings(&case.structural_bindings, &mut mutated, &mut other_mutated);
                        for (_, call) in case.cleanup_calls.iter() {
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
        let may_read_array_fragments = has_small_scalar_array && has_direct_scalar_read;
        let need_pred_counts = (has_local_establish && !stored_places.is_empty())
            || ((has_packed_op || may_read_array_fragments) && source.blocks.len() > 1);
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
                        for case in cases.iter() {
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
                    let Some(kind) = row.structural() else {
                        continue;
                    };
                    let (result, dest_shape) = match kind {
                        Kind::EstablishStructuralLocal { result, shape }
                        | Kind::EstablishZeroedStructural { result, shape } => (result, *shape),
                        Kind::InstallStaticInterrupt { .. }
                        | Kind::StaticInterrupt { .. }
                        | Kind::AccessLifecycle { .. }
                        | Kind::EstablishActivationClaim { .. }
                        | Kind::ReleaseActivationClaim { .. }
                        | Kind::SplitActivationClaim { .. }
                        | Kind::MergeActivationClaim { .. }
                        | Kind::CoreResidentStore { .. }
                        | Kind::CoreResidentLoad { .. }
                        | Kind::CoreResidentProject { .. }
                        | Kind::EstablishNativeCodeLayout { .. }
                        | Kind::ProgramImageAddress { .. }
                        | Kind::MachineAddress { .. }
                        | Kind::ObserveStorageLocation { .. }
                        | Kind::ActivateTaskRegister { .. }
                        | Kind::ReloadSegmentDescriptors { .. }
                        | Kind::ReadSegmentSelector { .. }
                        | Kind::ReadTaskRegister { .. }
                        | Kind::GlobalDescriptorTable { .. }
                        | Kind::FxState { .. }
                        | Kind::RegisterAccess { .. }
                        | Kind::PortWrite { .. }
                        | Kind::AccessorScalarAccess { .. }
                        | Kind::AtomicFence { .. }
                        | Kind::SelectMachine { .. }
                        | Kind::FloatResultPolicy { .. }
                        | Kind::AtomicAccess { .. }
                        | Kind::IeeeFloatCompare { .. }
                        | Kind::IeeeFloatClassify { .. }
                        | Kind::NearestIeeeFloatArithmetic { .. }
                        | Kind::EstablishByteSequenceConcatenation { .. }
                        | Kind::PackedIntegerUnary { .. }
                        | Kind::PackedIntegerBinary { .. }
                        | Kind::PackedFloatUnary { .. }
                        | Kind::PackedFloatBinary { .. }
                        | Kind::PackedIntegerTernary { .. }
                        | Kind::PackedFloatTernary { .. }
                        | Kind::EstablishStructuralArray { .. }
                        | Kind::EstablishScalarArray { .. }
                        | Kind::EstablishRecord { .. }
                        | Kind::EstablishCase { .. }
                        | Kind::EstablishAccessReference { .. }
                        | Kind::ElementViewFixedArray { .. }
                        | Kind::BorrowAt { .. }
                        | Kind::UpgradeMutability { .. }
                        | Kind::EstablishReference { .. }
                        | Kind::ReleaseReference { .. }
                        | Kind::EstablishPrimitiveLocal { .. }
                        | Kind::PrimitiveLocalStore { .. }
                        | Kind::PrimitiveScalarRead { .. }
                        | Kind::StructuralScalarFieldRead { .. }
                        | Kind::StructuralByteSequenceFieldRead { .. }
                        | Kind::StructuralByteSequenceFieldLength { .. }
                        | Kind::ByteSequenceStore { .. }
                        | Kind::StructuralByteSequenceFieldStore { .. }
                        | Kind::StructuralByteViewFieldStore { .. }
                        | Kind::StructuralByteSequenceFieldByteStore { .. }
                        | Kind::StructuralCaseMembership { .. }
                        | Kind::StructuralLeafCopy { .. }
                        | Kind::StoreStructuralField { .. }
                        | Kind::DecomposeStructuralValue { .. }
                        | Kind::EstablishTrivialAffineLocal { .. }
                        | Kind::WriteOnlyPrimitiveStore { .. }
                        | Kind::HostedWriteByteI32 { .. }
                        | Kind::AlphaConsoleReadByte { .. }
                        | Kind::AlphaConsoleWriteByte { .. }
                        | Kind::StructuralScalarFieldStore { .. }
                        | Kind::EstablishByteSequenceLiteral { .. }
                        | Kind::ByteSequenceSubslice { .. }
                        | Kind::ByteSequenceWrite { .. }
                        | Kind::ByteSequenceRead { .. }
                        | Kind::ByteSequenceLength { .. }
                        | Kind::ByteSequencePredicate { .. }
                        | Kind::ByteSequenceEqual { .. }
                        | Kind::EstablishElementView { .. }
                        | Kind::ElementViewWrite { .. }
                        | Kind::ElementViewSubslice { .. }
                        | Kind::ElementViewRead { .. }
                        | Kind::ElementViewLength { .. }
                        | Kind::Constant(_)
                        | Kind::BooleanNot { .. }
                        | Kind::IntegerWiden { .. }
                        | Kind::ScalarRepresentationView { .. }
                        | Kind::ScalarSelect { .. }
                        | Kind::ScalarClassify { .. }
                        | Kind::ScalarDeclassify { .. }
                        | Kind::IntegerExactCast { .. }
                        | Kind::Call(_)
                        | Kind::BoundarySettlement(_)
                        | Kind::NormalizedForeignCall(_)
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
                        | Kind::WideIntegerConstant { .. }
                        | Kind::Compare { .. } => continue,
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
                    let mut start_index = inst_index + 1;
                    let mut crossed_jump = false;
                    'walk: loop {
                        for later in source.blocks[cur_block]
                            .instructions
                            .iter()
                            .skip(start_index)
                        {
                            if let Some(Kind::StoreStructuralField {
                                streaming,
                                destination,
                                path,
                                field,
                                value,
                                byte_offset,
                                shape: store_shape,
                                indices,
                            }) = later.structural()
                                && destination.place() == dest
                            {
                                let is_full_overwrite = matches!(
                                    destination,
                                    operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedResult { .. }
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
                                        let source_shape_ok = source.structural.is_some()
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
                                        if source_shape_ok {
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
                        start_index = 0;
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
            || may_read_array_fragments
            || has_vector128_entry_param
            || has_vector128_result
            || has_homogeneous_vector_splat
            || has_non_escaping_vector_places;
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
        if direct_zero_store_eligible {
            let mut checked_zero_shapes: Vec<(StructuralTypeId, bool)> = Vec::new();
            for (block_idx, block) in source.blocks.iter().enumerate() {
                let block_u32 = block_idx as u32;
                for (inst_idx, row) in block.instructions.iter().enumerate() {
                    let Some(kind) = row.structural() else {
                        continue;
                    };
                    let (result, zero_shape) = if let Kind::EstablishZeroedStructural {
                        result,
                        shape,
                    } = kind
                    {
                        if crate::instruction_selection::selection::zeroed_structural_input::home(
                            source,
                            row.structural(),
                            row.result,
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
                    } = kind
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
                    let mut sole_store_index: Option<usize> = None;
                    let mut eligible = true;
                    for &(_, mention_block, mention_inst) in mention_index.mentions_of(zeroed_place)
                    {
                        if mention_block == block_u32 && mention_inst == inst_u32 {
                            continue;
                        }
                        if mention_block != block_u32
                            || mention_inst == TERMINATOR_MENTION_SITE
                            || mention_inst <= inst_u32
                            || sole_store_index.is_some()
                        {
                            eligible = false;
                            break;
                        }
                        sole_store_index = Some(mention_inst as usize);
                    }
                    if !eligible {
                        continue;
                    }
                    let Some(store_idx) = sole_store_index else {
                        continue;
                    };
                    let store_row = block.instructions.at(store_idx);
                    if let Some(Kind::StoreStructuralField {
                        streaming: false,
                        destination,
                        value,
                        shape: store_shape,
                        ..
                    }) = store_row.structural()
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
                for row in block.instructions.iter() {
                    let Some(kind) = row.structural() else {
                        continue;
                    };
                    let (result, shape) = if let Kind::EstablishRecord { result, shape, .. } = kind
                    {
                        (result, *shape)
                    } else if let Kind::EstablishZeroedStructural { result, shape } = kind {
                        if crate::instruction_selection::selection::zeroed_structural_input::home(
                            source,
                            row.structural(),
                            row.result,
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
                            let check_row = source.blocks[mention_block as usize]
                                .instructions
                                .at(mention_inst as usize);
                            if check_row.operation == current_producer
                                || check_row.operation == current_store_op
                            {
                                continue;
                            }
                            if mention_block != owner_block_u32 || next_hop.is_some() {
                                sole_use_ok = false;
                                break;
                            }
                            if let Some(Kind::StoreStructuralField {
                                destination, value, ..
                            }) = check_row.structural()
                                && *value == current_place
                                && let Ok(entry_index) = deferred_locals
                                    .binary_search_by_key(&destination.place(), |entry| entry.dest)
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
            for (def_block_index, block) in source.blocks.iter().enumerate() {
                let def_block_u32 = def_block_index as u32;

                for (def_instruction_index, row) in block.instructions.iter().enumerate() {
                    let Some(Kind::StructuralLeafCopy {
                        result,
                        source: copy_src,
                        shape,
                        path,
                        ..
                    }) = row.structural()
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
                    {
                        continue;
                    }
                    let def_inst_u32 = def_instruction_index as u32;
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
                            let use_index = mention_inst as usize;
                            last_use = Some(last_use.map_or(use_index, |prev| prev.max(use_index)));
                        }
                    }
                    if escapes_or_term_or_prior {
                        continue;
                    }
                    let Some(last_use) = last_use else {
                        continue;
                    };
                    let intervening_mutation = block
                        .instructions
                        .slice((def_instruction_index + 1)..last_use)
                        .iter()
                        .any(instruction_may_mutate_existing_memory);
                    if intervening_mutation {
                        continue;
                    }
                    let last_row = block.instructions.at(last_use);
                    let last_use_safe = if !instruction_may_mutate_existing_memory(last_row) {
                        true
                    } else if let Some(call) = last_row.call_ref() {
                        // `Owned` call arguments are copied into outgoing call storage
                        // or registers before the call executes, so aliasing `result`
                        // to `copy_src` remains valid even if the callee mutates memory.
                        let all_owned = call.arguments.iter().all(|argument| match argument {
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
}

mod place_walkers;
mod queries;

pub(crate) use place_walkers::{direct_fragment_scalar_read_geometry, is_view_descriptor};
use place_walkers::{
    for_each_instruction_place, for_each_terminator_place, fragment_compatible_call_argument,
    instruction_may_mutate_existing_memory, instruction_mentions_place,
    return_placement_fragment_compatible,
};

#[cfg(test)]
mod tests;
