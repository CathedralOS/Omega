// Header-branch normalization, Stage-03 non-aliasing/disjointness proofs,
// memory-place resolution, and disjoint-array-field range checks.

use super::*;

pub(in crate::auto_vectorize) fn work_claims_own_edge(edge: &SelectedSuccessor) -> bool {
    edge.work.is_empty()
        || edge.psi_edge.is_some_and(|psi_edge| {
            edge.work.iter().all(|settlement| {
                settlement.units != 0
                    && settlement.site
                        == operation_evidence::provenance::PsiProvenance::Edge(psi_edge)
            })
        })
}

/// Normalize the branch to an unsigned index < exclusive limit test. A
/// greater-than branch reverses the two registers, never an immediate.
pub(in crate::auto_vectorize) fn match_header_branch(
    block: &SelectedBlock,
    reloads: usize,
) -> Option<(VirtualRegisterId, LoopLimit, &SelectedSuccessor)> {
    let (compare, setup) = block.instructions.get(reloads..)?.split_last()?;
    let (body, reversed) = match &block.terminator {
        SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_less, .. } => {
            (when_less, false)
        }
        SelectedTerminator::ConditionalBranchU64GreaterThan { when_greater, .. } => {
            (when_greater, true)
        }
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => return None,
    };
    let (index, limit) = match (compare.kind, compare.operands.as_slice()) {
        (SelectedInstructionKind::CompareI64, [left, right]) => {
            let (index, bound) = if reversed {
                (right, left)
            } else {
                (left, right)
            };
            let register = bound.virtual_register;
            let limit = match setup {
                [] => LoopLimit::Register(register),
                [constant] if constant.vreg_defs().eq([register]) => {
                    let SelectedInstructionKind::MaterializeI64 { value } = constant.kind else {
                        return None;
                    };
                    LoopLimit::unsigned(value)?
                }
                _ => return None,
            };
            (index.virtual_register, limit)
        }
        (SelectedInstructionKind::CompareI64Immediate { immediate }, [index])
            if !reversed && setup.is_empty() =>
        {
            (index.virtual_register, LoopLimit::unsigned(immediate)?)
        }
        _ => return None,
    };
    Some((index, limit, body))
}

pub use crate::loop_optimization::dependence::{
    has_exclusive_structural_parameter, parameter_is_exclusive, proves_stage03_disjointness,
};

/// Resolve the `PlaceId` associated with a memory instruction or its descriptor vreg
/// (following `CopyI64` / `Load64 { byte_offset: 0 }` forwarding chains in O(1) per hop).
pub(in crate::auto_vectorize) fn resolve_memory_place(
    function: &SelectedFunction,
    place_index: &MemoryPlaceIndex,
    inst_id: SelectedInstructionId,
    base: BasePointerSource,
) -> Option<PlaceId> {
    if let Some(access) = place_index.access(function, inst_id) {
        return Some(access.place);
    }
    // Cap forwarding hops at 8 so a cyclic copy chain terminates fail-closed.
    let mut current = base.root_vreg();
    for _ in 0..8 {
        if let Some(vreg) = function.virtual_register(current) {
            match vreg.origin {
                VirtualRegisterOrigin::StructuralParameter { place, .. }
                | VirtualRegisterOrigin::StructuralObservation { place, .. }
                | VirtualRegisterOrigin::AbiTransport { place, .. } => return Some(place),
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
                | VirtualRegisterOrigin::InstructionResult { .. } => {}
            }
        }
        let Some((def_inst_id, next)) = place_index.copy_or_load0_def(function, current) else {
            break;
        };
        if let Some(access) = place_index.access(function, def_inst_id) {
            return Some(access.place);
        }
        if next != current {
            current = next;
        } else {
            break;
        }
    }
    None
}

/// Maximum constant byte offset admitted for a multi-tap load `slice[i + k]`.
pub(in crate::auto_vectorize) const MAX_TAP_BYTES: u32 = 4096;

/// The selected memory opcode determines the bytes fetched. The arithmetic
/// width can differ after the load, including when selection folded a cast.
pub(in crate::auto_vectorize) fn unit_stride_load_bytes(
    kind: SelectedInstructionKind,
    _promoted: bool,
) -> Option<u8> {
    use SelectedInstructionKind as Kind;
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for unit-stride loads.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::Load8Indexed => Some(1),
        Kind::Load8 { byte_offset } if byte_offset <= MAX_TAP_BYTES => Some(1),
        Kind::Load16Indexed => Some(2),
        Kind::Load16 { byte_offset }
            if byte_offset <= MAX_TAP_BYTES && byte_offset.is_multiple_of(2) =>
        {
            Some(2)
        }
        Kind::Load32Indexed => Some(4),
        Kind::Load32 { byte_offset }
            if byte_offset <= MAX_TAP_BYTES && byte_offset.is_multiple_of(4) =>
        {
            Some(4)
        }
        Kind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            ..
        } if byte_offset >= 0 && byte_size == scale && matches!(byte_size, 1 | 2 | 4) => {
            Some(byte_size)
        }
        _ => None,
    }
}

pub(in crate::auto_vectorize) fn is_narrow_store(kind: SelectedInstructionKind) -> bool {
    matches!(kind, SelectedInstructionKind::StoreIndexed {
            byte_offset: 0, byte_size, scale
        } if matches!(byte_size, 1 | 2) && byte_size == scale)
}

pub(in crate::auto_vectorize) fn signed_lane_width(kind: SelectedInstructionKind) -> Option<u8> {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for sign-extend lane widths.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        SelectedInstructionKind::SignExtendI8 => Some(8),
        SelectedInstructionKind::SignExtendI16 => Some(16),
        SelectedInstructionKind::ExtendIntegerWord(extension)
            if extension.is_signed() && (1..32).contains(&extension.bits()) =>
        {
            Some(extension.bits())
        }
        _ => None,
    }
}

/// For an indexed array field the scalar instruction can already use a
/// projected pointer, or carry the displacement on the final store. Only
/// accept a projection defined on the sole incoming path, with the root
/// unchanged between that definition and the loop.
pub(in crate::auto_vectorize) fn field_root(
    base: BasePointerSource,
    byte_offset: u32,
    entry: &SelectedBlock,
) -> Option<VirtualRegisterId> {
    match base {
        BasePointerSource::Direct { ptr_vreg } if byte_offset == 0 => Some(ptr_vreg),
        BasePointerSource::Field {
            root,
            byte_offset: displacement,
        } if displacement == byte_offset => Some(root),
        BasePointerSource::Direct { ptr_vreg } => {
            let definition = entry
                .instructions
                .iter()
                .rposition(|inst| inst.vreg_defs().any(|id| id == ptr_vreg))?;
            let address = &entry.instructions[definition];
            if address.kind != (SelectedInstructionKind::AddressOffset { byte_offset }) {
                return None;
            }
            let [source, result] = address.operands.as_slice() else {
                return None;
            };
            let root = source.virtual_register;
            if result.virtual_register != ptr_vreg
                || root == ptr_vreg
                || entry.instructions[definition + 1..]
                    .iter()
                    .chain(std::iter::once(terminator_instruction(&entry.terminator)))
                    .any(|inst| inst.vreg_defs().any(|id| id == root || id == ptr_vreg))
            {
                return None;
            }
            Some(root)
        }
        BasePointerSource::Descriptor { .. } | BasePointerSource::Field { .. } => None,
    }
}

/// Distinct fields can share the same exclusive parameter. Require both
/// indexed access contracts to cover the entire fixed trip range, even
/// when the incoming index happens to skip a prefix.
pub(in crate::auto_vectorize) fn disjoint_array_fields(
    entry: &SelectedBlock,
    limit: LoopLimit,
    width: u8,
    read: (&SelectedMemoryAccess, BasePointerSource),
    write: (&SelectedMemoryAccess, BasePointerSource),
) -> bool {
    let LoopLimit::Constant(end) = limit else {
        return false;
    };
    let (load, source) = read;
    let (store, destination) = write;
    let SelectedMemoryAccessRole::ReadIndexedPrimitive {
        index,
        stride,
        extent: Some(source_len),
        ..
    } = load.role
    else {
        return false;
    };
    let SelectedMemoryAccessRole::WriteIndexedPrimitive {
        index: target_index,
        stride: target_stride,
        extent: Some(destination_len),
        ..
    } = store.role
    else {
        return false;
    };
    if load.place != store.place
        || index != target_index
        || stride != u32::from(width)
        || target_stride != stride
        || load.byte_count != stride
        || store.byte_count != stride
        || end > source_len.min(destination_len)
    {
        return false;
    }
    let Some(bytes) = end.checked_mul(u64::from(width)) else {
        return false;
    };
    // Both `[low, low + bytes)` and `[high, high + bytes)` must stay within
    // `u64` and be separated by at least `bytes` so no iteration overlaps.
    let low = u64::from(load.byte_offset.min(store.byte_offset));
    let high = u64::from(load.byte_offset.max(store.byte_offset));
    if high.checked_add(bytes).is_none() || high - low < bytes {
        return false;
    }
    let Some(root) = field_root(source, load.byte_offset, entry) else {
        return false;
    };
    field_root(destination, store.byte_offset, entry) == Some(root)
}

/// Return true when `structural` declares both a `BlockParameter` place and an
/// owned local place (`OperationResult` / `TrivialAffineLocal`), which happens
/// when an inlined loop binds borrowed array fields of a caller-owned local.
pub(in crate::auto_vectorize) fn has_inlined_loop_storage(
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
) -> bool {
    structural.is_some_and(|contract| {
        let mut has_block_param = false;
        let mut has_owned_local = false;
        for place in contract.structural_places.iter() {
            match place.kind {
                semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. } => {
                    has_block_param = true;
                }
                semantic_vocabulary::StructuralPlaceKind::OperationResult { .. }
                | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. } => {
                    has_owned_local = true;
                }
                semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
                | semantic_vocabulary::StructuralPlaceKind::Result
                | semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { .. }
                | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. } => {}
            }
            if has_block_param && has_owned_local {
                return true;
            }
        }
        false
    })
}

fn is_direct_owned_storage_type(
    structural: &target_vocabulary::LegalizedStructuralContract,
    structural_type: semantic_vocabulary::StructuralTypeId,
) -> bool {
    structural
        .structural_type(structural_type)
        .is_some_and(|declaration| {
            matches!(
                declaration.shape,
                terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::FixedArray { .. }
                    | terminal_psi::StructuralTypeShape::Sum { .. }
                    | terminal_psi::StructuralTypeShape::Mixed { .. }
                    | terminal_psi::StructuralTypeShape::TargetSum { .. }
                    | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                    | terminal_psi::StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                    )
            )
        })
}

fn root_place_is_exclusive_storage(
    structural: &target_vocabulary::LegalizedStructuralContract,
    place: PlaceId,
) -> bool {
    if structural.parameters.iter().any(|parameter| {
        parameter.semantic.place == place && parameter_is_exclusive(structural, parameter)
    }) {
        return true;
    }
    structural.structural_place(place).is_some_and(|decl| {
        matches!(
            decl.kind,
            semantic_vocabulary::StructuralPlaceKind::OperationResult {
                structural_type, ..
            } | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal {
                structural_type, ..
            } if is_direct_owned_storage_type(structural, structural_type)
        )
    })
}

fn root_place_is_distinct_known_storage(
    structural: &target_vocabulary::LegalizedStructuralContract,
    place: PlaceId,
) -> bool {
    if structural
        .parameters
        .iter()
        .any(|parameter| parameter.semantic.place == place)
    {
        return true;
    }
    structural.structural_place(place).is_some_and(|decl| {
        matches!(
            decl.kind,
            semantic_vocabulary::StructuralPlaceKind::OperationResult { .. }
                | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. }
                | semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { .. }
        )
    })
}

struct ForwardedBindingInfo {
    root_place: PlaceId,
    addr_base: selected_instructions::SelectedAddressBase,
    byte_offset: u32,
    byte_count: u32,
    access: terminal_psi::StructuralAccess,
}

fn forwarded_entry_binding(
    entry_edge: &SelectedSuccessor,
    bases: &reduction::ForwardedBases,
    place: PlaceId,
    base: BasePointerSource,
) -> Option<ForwardedBindingInfo> {
    let BasePointerSource::Direct { ptr_vreg } = base else {
        return None;
    };
    let slot = bases.slot_for_register(ptr_vreg)?;
    let mut matched = None;
    for binding in &entry_edge.structural_bindings {
        if binding.semantic.parameter != place {
            continue;
        }
        if matched.is_some() || !binding.source_indices.is_empty() {
            return None;
        }
        let selected_instructions::SelectedStructuralTransport::Address {
            base: addr_base,
            byte_offset,
            byte_count,
            destination,
        } = binding.transport
        else {
            return None;
        };
        if destination != slot {
            return None;
        }
        matched = Some(ForwardedBindingInfo {
            root_place: binding.semantic.argument.place,
            addr_base,
            byte_offset,
            byte_count,
            access: binding.semantic.argument.access,
        });
    }
    matched
}

pub(in crate::auto_vectorize) struct ForwardedMapDisjointness<'a> {
    pub(in crate::auto_vectorize) function: &'a SelectedFunction,
    pub(in crate::auto_vectorize) structural:
        Option<&'a target_vocabulary::LegalizedStructuralContract>,
    pub(in crate::auto_vectorize) entry_edge: &'a SelectedSuccessor,
    pub(in crate::auto_vectorize) bases: &'a reduction::ForwardedBases,
    pub(in crate::auto_vectorize) limit: LoopLimit,
    pub(in crate::auto_vectorize) elem_size: u8,
    pub(in crate::auto_vectorize) dst_place: PlaceId,
    pub(in crate::auto_vectorize) dst_base: BasePointerSource,
    pub(in crate::auto_vectorize) store_instruction: SelectedInstructionId,
    pub(in crate::auto_vectorize) dag: &'a [VecDagNode],
    pub(in crate::auto_vectorize) place_index: &'a MemoryPlaceIndex,
}

/// Prove Stage-03 non-aliasing for a map loop whose loop-header
/// `StructuralBlockParameter` base pointers are reloaded via `ForwardedBases`
/// and bound on the sole non-loop incoming edge `entry_edge`.
pub(in crate::auto_vectorize) fn proves_forwarded_block_parameter_disjointness(
    context: ForwardedMapDisjointness<'_>,
) -> bool {
    let ForwardedMapDisjointness {
        function,
        structural,
        entry_edge,
        bases,
        limit,
        elem_size,
        dst_place,
        dst_base,
        store_instruction,
        dag,
        place_index,
    } = context;
    let Some(structural) = structural else {
        return false;
    };
    let Some(dst) = forwarded_entry_binding(entry_edge, bases, dst_place, dst_base) else {
        return false;
    };
    if !matches!(
        dst.access,
        terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow
            | terminal_psi::StructuralAccess::Owned
    ) || !root_place_is_exclusive_storage(structural, dst.root_place)
    {
        return false;
    }
    let Some(dst_end) = u64::from(dst.byte_offset).checked_add(u64::from(dst.byte_count)) else {
        return false;
    };
    let Some(store_access) = place_index.access(function, store_instruction) else {
        return false;
    };
    let SelectedMemoryAccessRole::WriteIndexedPrimitive {
        stride: store_stride,
        extent: Some(store_extent),
        ..
    } = store_access.role
    else {
        return false;
    };
    if store_access.place != dst_place
        || store_stride != u32::from(elem_size)
        || store_access.byte_count != store_stride
    {
        return false;
    }
    let store_elems = match limit {
        LoopLimit::Constant(end) if end <= store_extent => end,
        LoopLimit::Constant(_) => return false,
        LoopLimit::Register(_) => store_extent,
    };
    let Some(store_bytes) = store_elems
        .checked_mul(u64::from(store_stride))
        .and_then(|bytes| bytes.checked_add(u64::from(store_access.byte_offset)))
    else {
        return false;
    };
    if store_bytes > u64::from(dst.byte_count) {
        return false;
    }

    let mut saw_load = false;
    for node in dag {
        let VecDagNode::Load {
            base,
            place,
            instruction,
            lane_bytes,
            tap_elements,
            ..
        } = *node
        else {
            continue;
        };
        saw_load = true;
        if let Some(src) = forwarded_entry_binding(entry_edge, bases, place, base) {
            if src.root_place != dst.root_place {
                if !root_place_is_distinct_known_storage(structural, src.root_place) {
                    return false;
                }
                continue;
            }
            if src.addr_base != dst.addr_base {
                return false;
            }
            let Some(src_end) = u64::from(src.byte_offset).checked_add(u64::from(src.byte_count))
            else {
                return false;
            };
            if !(src_end <= u64::from(dst.byte_offset) || dst_end <= u64::from(src.byte_offset)) {
                return false;
            }
            let Some(load_access) = place_index.access(function, instruction) else {
                return false;
            };
            let SelectedMemoryAccessRole::ReadIndexedPrimitive {
                stride: load_stride,
                extent: Some(load_extent),
                ..
            } = load_access.role
            else {
                return false;
            };
            if load_access.place != place
                || load_stride != u32::from(lane_bytes)
                || load_access.byte_count != load_stride
            {
                return false;
            }
            let load_elems = match limit {
                LoopLimit::Constant(end) => {
                    let Some(max_end) = end.checked_add(u64::from(tap_elements)) else {
                        return false;
                    };
                    if max_end > load_extent {
                        return false;
                    }
                    max_end
                }
                LoopLimit::Register(_) => load_extent,
            };
            let Some(load_bytes) = load_elems
                .checked_mul(u64::from(load_stride))
                .and_then(|bytes| bytes.checked_add(u64::from(load_access.byte_offset)))
            else {
                return false;
            };
            if load_bytes > u64::from(src.byte_count) {
                return false;
            }
        } else {
            if place == dst_place
                || place == dst.root_place
                || bases.slot_for_register(base.root_vreg()).is_some()
                || !root_place_is_distinct_known_storage(structural, place)
            {
                return false;
            }
        }
    }
    saw_load
}

#[cfg(test)]
mod tests {
    use super::*;
    use optimization_core::AcceptedObligationFactIdentity;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectedBlockId, SelectedBlockOrigin, SelectedInstruction, SelectedInstructionProvenance,
        SelectedMemoryAccessOrigin, SelectedOperand, SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, ObligationId, OperationId, ValueId};

    fn empty_entry(instructions: Vec<SelectedInstruction>) -> SelectedBlock {
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(99),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: RegisterConstraintKey::instruction(0),
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }
    }

    fn simple_inst(
        id: u32,
        kind: SelectedInstructionKind,
        src: VirtualRegisterId,
        dst: VirtualRegisterId,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: src,
                    access: RegisterOperandAccess::Use,
                    class: RegisterClassId(0),
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: dst,
                    access: RegisterOperandAccess::Def,
                    class: RegisterClassId(0),
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ]
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn access(
        place: u64,
        byte_offset: u32,
        byte_count: u32,
        role: SelectedMemoryAccessRole,
    ) -> SelectedMemoryAccess {
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(0),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place: PlaceId::new(place).unwrap(),
            byte_offset,
            byte_count,
            role,
        }
    }

    #[test]
    fn disjoint_array_fields_checks_range_overlap_overflow_and_entry_address_offset() {
        let root_vreg = VirtualRegisterId(1);
        let dst_ptr = VirtualRegisterId(2);
        let idx_vreg = VirtualRegisterId(3);
        let idx_val = ValueId::new(3).unwrap();
        let val_id = ValueId::new(4).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);
        let addr_inst = simple_inst(
            10,
            SelectedInstructionKind::AddressOffset { byte_offset: 32 },
            root_vreg,
            dst_ptr,
        );
        let entry = empty_entry(vec![addr_inst.clone()]);
        let read_acc = access(
            7,
            0,
            4,
            SelectedMemoryAccessRole::ReadIndexedPrimitive {
                index: idx_val,
                stride: 4,
                extent: Some(8),
                obligation,
                accepted_fact,
            },
        );
        let write_acc = access(
            7,
            32,
            4,
            SelectedMemoryAccessRole::WriteIndexedPrimitive {
                index: idx_val,
                value: val_id,
                stride: 4,
                extent: Some(8),
                obligation,
                accepted_fact,
            },
        );
        assert!(disjoint_array_fields(
            &entry,
            LoopLimit::Constant(8),
            4,
            (
                &read_acc,
                BasePointerSource::Direct {
                    ptr_vreg: root_vreg
                }
            ),
            (&write_acc, BasePointerSource::Direct { ptr_vreg: dst_ptr }),
        ));

        // Overlapping range (offset 28 < 8 * 4 = 32) is rejected.
        let overlap_write = access(
            7,
            28,
            4,
            SelectedMemoryAccessRole::WriteIndexedPrimitive {
                index: idx_val,
                value: val_id,
                stride: 4,
                extent: Some(8),
                obligation,
                accepted_fact,
            },
        );
        assert!(!disjoint_array_fields(
            &entry,
            LoopLimit::Constant(8),
            4,
            (
                &read_acc,
                BasePointerSource::Direct {
                    ptr_vreg: root_vreg
                }
            ),
            (
                &overlap_write,
                BasePointerSource::Field {
                    root: root_vreg,
                    byte_offset: 28,
                }
            ),
        ));

        // Clobbering `root_vreg` after `AddressOffset` invalidates `field_root`.
        let clobber_root = simple_inst(11, SelectedInstructionKind::CopyI64, idx_vreg, root_vreg);
        let clobbered_entry = empty_entry(vec![addr_inst, clobber_root]);
        assert!(!disjoint_array_fields(
            &clobbered_entry,
            LoopLimit::Constant(8),
            4,
            (
                &read_acc,
                BasePointerSource::Direct {
                    ptr_vreg: root_vreg
                }
            ),
            (&write_acc, BasePointerSource::Direct { ptr_vreg: dst_ptr }),
        ));
    }

    #[test]
    fn forwarded_block_parameter_disjointness_verifies_local_record_fields() {
        use operation_operands::values::AbstractStructuralBinding;
        use selected_instructions::{
            FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedStructuralBinding,
            SelectedStructuralTransport, SelectedSuccessorRole,
        };
        use semantic_vocabulary::{StructuralPlaceKind, StructuralTypeId};
        use target_vocabulary::LegalizedStructuralContract;
        use terminal_psi::{
            StructuralAccess, StructuralArgument, StructuralMultiplicity,
            StructuralPlaceDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
        };

        let block_id = BlockId::new(69).unwrap();
        let root_place = PlaceId::new(1).unwrap();
        let src_place = PlaceId::new(4).unwrap();
        let dst_place = PlaceId::new(5).unwrap();
        let src_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: block_id,
            place: src_place,
        };
        let dst_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: block_id,
            place: dst_place,
        };
        let root_vreg = VirtualRegisterId(5);
        let src_addr = VirtualRegisterId(26);
        let src_ptr = VirtualRegisterId(27);
        let dst_addr = VirtualRegisterId(28);
        let dst_ptr = VirtualRegisterId(29);

        let header = empty_entry(vec![
            SelectedInstruction {
                id: SelectedInstructionId(42),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(src_slot),
                    byte_offset: 0,
                },
                constraint: RegisterConstraintKey::instruction(0),
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: src_addr,
                    access: RegisterOperandAccess::Def,
                    class: RegisterClassId(0),
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            simple_inst(
                43,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                src_addr,
                src_ptr,
            ),
            SelectedInstruction {
                id: SelectedInstructionId(44),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(dst_slot),
                    byte_offset: 0,
                },
                constraint: RegisterConstraintKey::instruction(0),
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: dst_addr,
                    access: RegisterOperandAccess::Def,
                    class: RegisterClassId(0),
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            simple_inst(
                45,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                dst_addr,
                dst_ptr,
            ),
        ]);
        let bases = reduction::ForwardedBases::parse(&header).expect("valid forwarded bases");

        let (mut function, _, _, _) = crate::auto_vectorize::tests::build_loop_fixture(
            target::NativeTarget::linux_x64(),
            crate::auto_vectorize::tests::TestLoopKind::I32Copy,
        );
        let idx_val = ValueId::new(120).unwrap();
        let val_id = ValueId::new(132).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([2; 32]);
        let load_inst = SelectedInstructionId(48);
        let store_inst = SelectedInstructionId(51);
        function.memory_accesses = vec![
            SelectedMemoryAccess {
                instruction: load_inst,
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(135).unwrap()),
                place: src_place,
                byte_offset: 0,
                byte_count: 1,
                role: SelectedMemoryAccessRole::ReadIndexedPrimitive {
                    index: idx_val,
                    stride: 1,
                    extent: Some(173),
                    obligation,
                    accepted_fact,
                },
            },
            SelectedMemoryAccess {
                instruction: store_inst,
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(137).unwrap()),
                place: dst_place,
                byte_offset: 0,
                byte_count: 1,
                role: SelectedMemoryAccessRole::WriteIndexedPrimitive {
                    index: idx_val,
                    value: val_id,
                    stride: 1,
                    extent: Some(173),
                    obligation,
                    accepted_fact,
                },
            },
        ];
        let place_index = MemoryPlaceIndex::build(&function);

        let record_type = StructuralTypeId::new(8).unwrap();
        let ref_type = StructuralTypeId::new(9).unwrap();
        let make_contract = |root_type: StructuralTypeId| LegalizedStructuralContract {
            result: None,
            structural_types: vec![
                StructuralTypeDeclaration {
                    id: record_type,
                    declaration_identity: Default::default(),
                    identity: Default::default(),
                    shape: StructuralTypeShape::FixedArray {
                        element: record_type,
                        length: terminal_psi::ArrayExtent::Literal(3116),
                    },
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
                StructuralTypeDeclaration {
                    id: ref_type,
                    declaration_identity: Default::default(),
                    identity: Default::default(),
                    shape: StructuralTypeShape::Reference {
                        referent: record_type,
                        access: StructuralAccess::MutableBorrow,
                    },
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
            ]
            .into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: root_place,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(1).unwrap(),
                        structural_type: root_type,
                    },
                },
                StructuralPlaceDeclaration {
                    id: src_place,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: block_id,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: dst_place,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: block_id,
                        position: 1,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        };

        let make_edge =
            |src_offset: u32, dst_offset: u32, dst_bytes: u32, dst_access: StructuralAccess| {
                SelectedSuccessor {
                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                    psi_edge: Some(EdgeId::new(89).unwrap()),
                    block: SelectedBlockId(7),
                    source_target: block_id,
                    bindings: Vec::new(),
                    structural_bindings: vec![
                        SelectedStructuralBinding {
                            semantic: AbstractStructuralBinding {
                                parameter: src_place,
                                argument: StructuralArgument {
                                    place: root_place,
                                    path: Vec::new(),
                                    access: StructuralAccess::SharedBorrow,
                                },
                            },
                            transport: SelectedStructuralTransport::Address {
                                base: SelectedAddressBase::Register(root_vreg),
                                byte_offset: src_offset,
                                byte_count: 173,
                                destination: src_slot,
                            },
                            source_indices: Vec::new(),
                        },
                        SelectedStructuralBinding {
                            semantic: AbstractStructuralBinding {
                                parameter: dst_place,
                                argument: StructuralArgument {
                                    place: root_place,
                                    path: Vec::new(),
                                    access: dst_access,
                                },
                            },
                            transport: SelectedStructuralTransport::Address {
                                base: SelectedAddressBase::Register(root_vreg),
                                byte_offset: dst_offset,
                                byte_count: dst_bytes,
                                destination: dst_slot,
                            },
                            source_indices: Vec::new(),
                        },
                    ],
                    structural_case: None,
                    work: Vec::new(),
                }
            };

        let dag = vec![VecDagNode::Load {
            lane_bytes: 1,
            base: BasePointerSource::Direct { ptr_vreg: src_ptr },
            place: src_place,
            instruction: load_inst,
            tap_elements: 0,
            offset_exact: true,
        }];
        let check = |contract: &LegalizedStructuralContract, edge: &SelectedSuccessor| {
            proves_forwarded_block_parameter_disjointness(ForwardedMapDisjointness {
                function: &function,
                structural: Some(contract),
                entry_edge: edge,
                bases: &bases,
                limit: LoopLimit::Constant(172),
                elem_size: 1,
                dst_place,
                dst_base: BasePointerSource::Direct { ptr_vreg: dst_ptr },
                store_instruction: store_inst,
                dag: &dag,
                place_index: &place_index,
            })
        };

        let owned_contract = make_contract(record_type);
        assert!(has_inlined_loop_storage(Some(&owned_contract)));
        assert!(check(
            &owned_contract,
            &make_edge(1730, 2942, 173, StructuralAccess::MutableBorrow),
        ));
        // Overlapping byte intervals fail closed.
        assert!(!check(
            &owned_contract,
            &make_edge(1730, 1900, 173, StructuralAccess::MutableBorrow),
        ));
        // Destination byte_count smaller than loop trip range fails closed.
        assert!(!check(
            &owned_contract,
            &make_edge(1730, 2942, 100, StructuralAccess::MutableBorrow),
        ));
        // Non-exclusive destination access fails closed.
        assert!(!check(
            &owned_contract,
            &make_edge(1730, 2942, 173, StructuralAccess::SharedBorrow),
        ));
        // Indirect reference root local fails closed.
        let ref_contract = make_contract(ref_type);
        assert!(!check(
            &ref_contract,
            &make_edge(1730, 2942, 173, StructuralAccess::MutableBorrow),
        ));
    }
}
