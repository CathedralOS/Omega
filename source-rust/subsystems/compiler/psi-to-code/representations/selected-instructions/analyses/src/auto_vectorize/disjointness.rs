// Header-branch normalization, Stage-03 non-aliasing/disjointness proofs,
// memory-place resolution, and disjoint-array-field range checks.

use super::*;

/// Normalize the branch to an unsigned index < exclusive limit test. A
/// greater-than branch reverses the two registers, never an immediate.
pub(super) fn match_header_branch(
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

pub(super) fn parameter_is_exclusive(
    structural: &target_vocabulary::LegalizedStructuralContract,
    parameter: &target_vocabulary::LegalizedCallUnitParameter,
) -> bool {
    if matches!(
        parameter.semantic.access,
        StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
            | StructuralAccess::Owned
    ) {
        return true;
    }
    structural
        .structural_type(parameter.semantic.structural_type)
        .is_some_and(|decl| {
            matches!(
                decl.shape,
                terminal_psi::StructuralTypeShape::ElementView {
                    access: Some(
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ),
                    ..
                } | terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        ),
                    } | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        ),
                        ..
                    }
                )
            )
        })
}

pub(super) fn has_exclusive_structural_parameter(
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
) -> bool {
    structural.is_some_and(|contract| {
        contract
            .parameters
            .iter()
            .any(|parameter| parameter_is_exclusive(contract, parameter))
    })
}

/// Verify Stage-03 non-aliasing / disjointness between `dst_place` and all `src_places`.
pub fn proves_stage03_disjointness(
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    dst_place: PlaceId,
    src_places: &[PlaceId],
) -> bool {
    if src_places.is_empty() {
        return false;
    }
    // 1. Written place must be strictly distinct from every read place.
    if src_places.contains(&dst_place) {
        return false;
    }
    let Some(structural) = structural else {
        return false;
    };

    // 2. Written place must be a Stage-03 exclusively borrowed or owned parameter
    //    (either direct MutableBorrow/WriteOnlyBorrow/Owned access, or a mutable
    //    view descriptor whose structural type carries MutableBorrow/WriteOnlyBorrow).
    let dst_param = structural
        .parameters
        .iter()
        .find(|p| p.semantic.place == dst_place);
    let dst_is_exclusive_param = dst_param.is_some_and(|p| parameter_is_exclusive(structural, p));
    if !dst_is_exclusive_param {
        return false;
    }

    // 3. Every read place must be a distinct structural parameter (guaranteed
    //    non-aliasing with an ExclusiveBorrow/Owned parameter by Stage 03) or
    //    a distinct declared local place.
    for &src_place in src_places {
        let is_param = structural
            .parameters
            .iter()
            .any(|p| p.semantic.place == src_place);
        let is_local = structural
            .structural_places
            .iter()
            .any(|p| p.id == src_place);
        if !is_param && !is_local {
            return false;
        }
    }
    true
}

/// Resolve the `PlaceId` associated with a memory instruction or its descriptor vreg
/// (following `CopyI64` / `Load64 { byte_offset: 0 }` forwarding chains in O(1) per hop).
pub(super) fn resolve_memory_place(
    function: &SelectedFunction,
    place_index: &MemoryPlaceIndex,
    inst_id: SelectedInstructionId,
    base: BasePointerSource,
) -> Option<PlaceId> {
    if let Some(access) = place_index.access(function, inst_id) {
        return Some(access.place);
    }
    // Cap forwarding hops at 8 so a cyclic copy chain terminates fail-closed.
    let mut cur = base.root_vreg();
    for _ in 0..8 {
        if let Some(vreg) = function.virtual_register(cur) {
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
        let Some((def_inst_id, next)) = place_index.copy_or_load0_def(function, cur) else {
            break;
        };
        if let Some(access) = place_index.access(function, def_inst_id) {
            return Some(access.place);
        }
        if next != cur {
            cur = next;
        } else {
            break;
        }
    }
    None
}

/// The selected memory opcode determines the bytes fetched. The arithmetic
/// width can differ after the load, including when selection folded a cast.
pub(super) fn unit_stride_load_bytes(kind: SelectedInstructionKind, promoted: bool) -> Option<u8> {
    use SelectedInstructionKind as Kind;
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for unit-stride loads.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::Load8Indexed | Kind::Load8 { byte_offset: 0 } => Some(1),
        Kind::Load16Indexed | Kind::Load16 { byte_offset: 0 } => Some(2),
        Kind::Load32Indexed | Kind::Load32 { byte_offset: 0 } => Some(4),
        Kind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            ..
        } if (byte_offset == 0 || promoted && byte_offset > 0)
            && byte_size == scale
            && matches!(byte_size, 1 | 2 | 4) =>
        {
            Some(byte_size)
        }
        _ => None,
    }
}

pub(super) fn is_narrow_store(kind: SelectedInstructionKind) -> bool {
    matches!(kind, SelectedInstructionKind::StoreIndexed {
            byte_offset: 0, byte_size, scale
        } if matches!(byte_size, 1 | 2) && byte_size == scale)
}

pub(super) fn signed_lane_width(kind: SelectedInstructionKind) -> Option<u8> {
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
pub(super) fn field_root(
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
pub(super) fn disjoint_array_fields(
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
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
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
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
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
}
