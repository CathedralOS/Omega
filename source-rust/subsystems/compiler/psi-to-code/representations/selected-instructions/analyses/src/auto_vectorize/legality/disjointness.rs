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
                    LoopLimit::unsigned(value.into_integer_value())?
                }
                _ => return None,
            };
            (index.virtual_register, limit)
        }
        (SelectedInstructionKind::CompareI64Immediate { immediate }, [index])
            if !reversed && setup.is_empty() =>
        {
            (
                index.virtual_register,
                LoopLimit::unsigned(immediate.into_integer_value())?,
            )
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
    instruction_id: SelectedInstructionId,
    base: BasePointerSource,
) -> Option<PlaceId> {
    if let Some(access) = place_index.access(function, instruction_id) {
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
        let mut has_block_parameter = false;
        let mut has_owned_local = false;
        for place in contract.structural_places.iter() {
            match place.kind {
                semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. } => {
                    has_block_parameter = true;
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
            if has_block_parameter && has_owned_local {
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
    function: &SelectedFunction,
    entry_edge: &SelectedSuccessor,
    bases: &reduction::ForwardedBases,
    place: PlaceId,
    base: BasePointerSource,
) -> Option<ForwardedBindingInfo> {
    let (ptr_vreg, field_offset) = match base {
        BasePointerSource::Direct { ptr_vreg } => (ptr_vreg, 0u64),
        BasePointerSource::Field { root, byte_offset } => (root, u64::from(byte_offset)),
        BasePointerSource::Descriptor { .. } => return None,
    };
    let reloaded_slot = if field_offset == 0 {
        bases.slot_for_register(ptr_vreg)
    } else {
        None
    };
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
        let matches_binding = if let Some(slot) = reloaded_slot {
            destination == slot
        } else if bases.has_forwarded_slot(destination) {
            let (ptr_root, ptr_offset) =
                resolve_canonical_register_root(function, ptr_vreg, field_offset)?;
            let (binding_root, binding_base_offset) =
                resolve_address_base_root(function, addr_base)?;
            let binding_start = binding_base_offset.checked_add(u64::from(byte_offset))?;
            ptr_root == binding_root && ptr_offset == binding_start
        } else {
            false
        };
        if !matches_binding {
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum CanonicalAddressRoot {
    Local(selected_instructions::LocalStorageSlotId),
    Register(VirtualRegisterId),
}

fn resolve_canonical_register_root(
    function: &SelectedFunction,
    start_vreg: VirtualRegisterId,
    initial_offset: u64,
) -> Option<(CanonicalAddressRoot, u64)> {
    let mut current_vreg = start_vreg;
    let mut accumulated_offset = initial_offset;
    for _ in 0..4 {
        // If `current_vreg` is defined as a block parameter or by a terminator
        // edge binding / structural case payload, stop here at `Register(current_vreg)`
        // rather than walking through a non-unique or loop-carried definition.
        let is_block_param = function.virtual_register(current_vreg).is_some_and(|vreg| {
            matches!(vreg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        });
        if is_block_param {
            return Some((
                CanonicalAddressRoot::Register(current_vreg),
                accumulated_offset,
            ));
        }
        let mut unique_def: Option<&SelectedInstruction> = None;
        let mut ambiguous_or_edge_def = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                if inst.vreg_defs().any(|defined| defined == current_vreg) {
                    if unique_def.is_some() {
                        ambiguous_or_edge_def = true;
                        break;
                    }
                    unique_def = Some(inst);
                }
            }
            if ambiguous_or_edge_def {
                break;
            }
            if terminator_instruction(&block.terminator)
                .vreg_defs()
                .any(|defined| defined == current_vreg)
            {
                ambiguous_or_edge_def = true;
                break;
            }
            for edge in terminator_successors(&block.terminator) {
                if edge.bindings.iter().any(|binding| {
                    matches!(
                        binding.transport,
                        selected_instructions::SelectedValueTransport::Registers { parameter, .. }
                            if parameter == current_vreg
                    )
                }) {
                    ambiguous_or_edge_def = true;
                    break;
                }
                if let Some(case) = &edge.structural_case && case.payloads.iter().any(|payload| {
                    matches!(
                        payload.transport,
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            parameter,
                            ..
                        } | selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter
                        } if parameter == current_vreg
                    )
                }) {
                    ambiguous_or_edge_def = true;
                    break;
                }
            }
            if ambiguous_or_edge_def {
                break;
            }
        }
        if ambiguous_or_edge_def {
            return None;
        }
        let Some(def_inst) = unique_def else {
            return Some((
                CanonicalAddressRoot::Register(current_vreg),
                accumulated_offset,
            ));
        };
        if let SelectedInstructionKind::FrameAddress { slot, byte_offset } = def_inst.kind
            && let selected_instructions::FrameStorageSlotId::Local(local_slot) = slot.expand()
        {
            let total = accumulated_offset.checked_add(u64::from(byte_offset))?;
            return Some((CanonicalAddressRoot::Local(local_slot), total));
        } else if let SelectedInstructionKind::AddressOffset { byte_offset } = def_inst.kind {
            let [source, result] = def_inst.operands.as_slice() else {
                return None;
            };
            if result.virtual_register != current_vreg || source.virtual_register == current_vreg {
                return None;
            }
            accumulated_offset = accumulated_offset.checked_add(u64::from(byte_offset))?;
            current_vreg = source.virtual_register;
        } else if def_inst.kind == SelectedInstructionKind::CopyI64 {
            let [source, result] = def_inst.operands.as_slice() else {
                return None;
            };
            if result.virtual_register != current_vreg || source.virtual_register == current_vreg {
                return None;
            }
            current_vreg = source.virtual_register;
        } else {
            return Some((
                CanonicalAddressRoot::Register(current_vreg),
                accumulated_offset,
            ));
        }
    }
    None
}

fn resolve_address_base_root(
    function: &SelectedFunction,
    addr_base: selected_instructions::SelectedAddressBase,
) -> Option<(CanonicalAddressRoot, u64)> {
    match addr_base {
        selected_instructions::SelectedAddressBase::Local(local_slot) => {
            Some((CanonicalAddressRoot::Local(local_slot), 0))
        }
        selected_instructions::SelectedAddressBase::Register(register) => {
            resolve_canonical_register_root(function, register, 0)
        }
    }
}

fn direct_root_load_disjoint_from_forwarded_store(
    function: &SelectedFunction,
    entry_edge: &SelectedSuccessor,
    place_index: &MemoryPlaceIndex,
    limit: LoopLimit,
    dst: &ForwardedBindingInfo,
    load_place: PlaceId,
    load_base: BasePointerSource,
    load_instruction: SelectedInstructionId,
    lane_bytes: u8,
    tap_elements: u32,
) -> bool {
    let (dst_root, dst_base_offset) = match resolve_address_base_root(function, dst.addr_base) {
        Some(resolved) => resolved,
        None => return false,
    };
    let Some(dst_start) = dst_base_offset.checked_add(u64::from(dst.byte_offset)) else {
        return false;
    };
    let Some(dst_end) = dst_start.checked_add(u64::from(dst.byte_count)) else {
        return false;
    };
    let (start_vreg, field_offset) = match load_base {
        BasePointerSource::Direct { ptr_vreg } => (ptr_vreg, 0u64),
        BasePointerSource::Field { root, byte_offset } => (root, u64::from(byte_offset)),
        BasePointerSource::Descriptor { .. } => return false,
    };
    let Some((src_root, src_base_offset)) =
        resolve_canonical_register_root(function, start_vreg, field_offset)
    else {
        return false;
    };
    if src_root != dst_root {
        return false;
    }
    let Some(load_access) = place_index.access(function, load_instruction) else {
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
    if load_access.place != load_place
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
    let Some(load_bytes) = load_elems.checked_mul(u64::from(load_stride)) else {
        return false;
    };
    if load_place == dst.root_place {
        if u64::from(load_access.byte_offset) != src_base_offset {
            return false;
        }
        let Some(src_end) = src_base_offset.checked_add(load_bytes) else {
            return false;
        };
        return src_end <= dst_start || dst_end <= src_base_offset;
    }
    // Check if `load_place` is a `StructuralBlockParameter` on `entry_edge`
    // bound to `dst.root_place` whose reload slot was forwarded to a direct
    // base pointer (clearing or bypassing its `ForwardedBases` entry).
    let mut matched_binding = None;
    for binding in &entry_edge.structural_bindings {
        if binding.semantic.parameter != load_place {
            continue;
        }
        if matched_binding.is_some()
            || !binding.source_indices.is_empty()
            || binding.semantic.argument.place != dst.root_place
        {
            return false;
        }
        matched_binding = Some(binding);
    }
    let Some(binding) = matched_binding else {
        return false;
    };
    match binding.transport {
        selected_instructions::SelectedStructuralTransport::Unused => {
            let Some(src_start) = src_base_offset.checked_add(u64::from(load_access.byte_offset))
            else {
                return false;
            };
            let Some(src_end) = src_start.checked_add(load_bytes) else {
                return false;
            };
            src_end <= dst_start || dst_end <= src_start
        }
        selected_instructions::SelectedStructuralTransport::Address {
            base: binding_addr_base,
            byte_offset: binding_offset,
            byte_count: binding_count,
            ..
        } => {
            let Some((binding_root, binding_base_offset)) =
                resolve_address_base_root(function, binding_addr_base)
            else {
                return false;
            };
            let Some(binding_start) = binding_base_offset.checked_add(u64::from(binding_offset))
            else {
                return false;
            };
            if binding_root != dst_root || binding_start != src_base_offset {
                return false;
            }
            let Some(binding_end) = binding_start.checked_add(u64::from(binding_count)) else {
                return false;
            };
            let Some(accessed_bytes) = load_bytes.checked_add(u64::from(load_access.byte_offset))
            else {
                return false;
            };
            accessed_bytes <= u64::from(binding_count)
                && (binding_end <= dst_start || dst_end <= binding_start)
        }
        selected_instructions::SelectedStructuralTransport::ScalarReference { .. }
        | selected_instructions::SelectedStructuralTransport::WholeValue { .. } => false,
    }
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
    let Some(dst) = forwarded_entry_binding(function, entry_edge, bases, dst_place, dst_base)
    else {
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
        if let Some(src) = forwarded_entry_binding(function, entry_edge, bases, place, base) {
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
        } else if place != dst_place
            && bases.slot_for_register(base.root_vreg()).is_none()
            && direct_root_load_disjoint_from_forwarded_store(
                function,
                entry_edge,
                place_index,
                limit,
                &dst,
                place,
                base,
                instruction,
                lane_bytes,
                tap_elements,
            )
        {
            continue;
        } else {
            if place == dst_place
                || place == dst.root_place
                || bases.slot_for_register(base.root_vreg()).is_some()
                || entry_edge
                    .structural_bindings
                    .iter()
                    .any(|binding| binding.semantic.parameter == place)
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
        source_register: VirtualRegisterId,
        destination_register: VirtualRegisterId,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: source_register,
                    access: RegisterOperandAccess::Use,
                    class: RegisterClassId(0),
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: destination_register,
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
        let destination_pointer = VirtualRegisterId(2);
        let idx_vreg = VirtualRegisterId(3);
        let idx_val = ValueId::new(3).unwrap();
        let val_id = ValueId::new(4).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);
        let address_instruction = simple_inst(
            10,
            SelectedInstructionKind::AddressOffset { byte_offset: 32 },
            root_vreg,
            destination_pointer,
        );
        let entry = empty_entry(vec![address_instruction.clone()]);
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
            (
                &write_acc,
                BasePointerSource::Direct {
                    ptr_vreg: destination_pointer
                }
            ),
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
        let clobbered_entry = empty_entry(vec![address_instruction, clobber_root]);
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
            (
                &write_acc,
                BasePointerSource::Direct {
                    ptr_vreg: destination_pointer
                }
            ),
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
        let source_place = PlaceId::new(4).unwrap();
        let dst_place = PlaceId::new(5).unwrap();
        let source_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: block_id,
            place: source_place,
        };
        let destination_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: block_id,
            place: dst_place,
        };
        let root_vreg = VirtualRegisterId(5);
        let source_address = VirtualRegisterId(26);
        let source_pointer = VirtualRegisterId(27);
        let destination_address = VirtualRegisterId(28);
        let destination_pointer = VirtualRegisterId(29);

        let header = empty_entry(vec![
            SelectedInstruction {
                id: SelectedInstructionId(42),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(source_slot).into(),
                    byte_offset: 0,
                },
                constraint: RegisterConstraintKey::instruction(0),
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: source_address,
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
                source_address,
                source_pointer,
            ),
            SelectedInstruction {
                id: SelectedInstructionId(44),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(destination_slot).into(),
                    byte_offset: 0,
                },
                constraint: RegisterConstraintKey::instruction(0),
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: destination_address,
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
                destination_address,
                destination_pointer,
            ),
        ]);
        let (mut function, _, _, _) = crate::auto_vectorize::tests::build_loop_fixture(
            target::NativeTarget::linux_x64(),
            crate::auto_vectorize::tests::TestLoopKind::I32Copy,
        );
        let bases =
            reduction::ForwardedBases::parse(&function, &header).expect("valid forwarded bases");
        let idx_val = ValueId::new(120).unwrap();
        let val_id = ValueId::new(132).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([2; 32]);
        let load_instruction = SelectedInstructionId(48);
        let store_instruction = SelectedInstructionId(51);
        function.memory_accesses = vec![
            SelectedMemoryAccess {
                instruction: load_instruction,
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(135).unwrap()),
                place: source_place,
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
                instruction: store_instruction,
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
                    id: source_place,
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
                                parameter: source_place,
                                argument: StructuralArgument {
                                    place: root_place,
                                    path: Vec::new().into(),
                                    access: StructuralAccess::SharedBorrow,
                                },
                            },
                            transport: SelectedStructuralTransport::Address {
                                base: SelectedAddressBase::Register(root_vreg),
                                byte_offset: src_offset,
                                byte_count: 173,
                                destination: source_slot,
                            },
                            source_indices: Vec::new(),
                        },
                        SelectedStructuralBinding {
                            semantic: AbstractStructuralBinding {
                                parameter: dst_place,
                                argument: StructuralArgument {
                                    place: root_place,
                                    path: Vec::new().into(),
                                    access: dst_access,
                                },
                            },
                            transport: SelectedStructuralTransport::Address {
                                base: SelectedAddressBase::Register(root_vreg),
                                byte_offset: dst_offset,
                                byte_count: dst_bytes,
                                destination: destination_slot,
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
            base: BasePointerSource::Direct {
                ptr_vreg: source_pointer,
            },
            place: source_place,
            instruction: load_instruction,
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
                dst_base: BasePointerSource::Direct {
                    ptr_vreg: destination_pointer,
                },
                store_instruction,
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

    #[test]
    fn direct_root_load_from_cleared_block_parameter_proves_disjointness_and_fails_closed() {
        use operation_operands::values::AbstractStructuralBinding;
        use selected_instructions::{
            FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedBlockOrigin,
            SelectedStructuralBinding, SelectedStructuralTransport, SelectedSuccessorRole,
        };
        use semantic_vocabulary::{PlaceId, StructuralPlaceKind, StructuralTypeId};
        use target_vocabulary::LegalizedStructuralContract;
        use terminal_psi::{
            StructuralAccess, StructuralArgument, StructuralMultiplicity,
            StructuralPlaceDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
        };

        let block_id = BlockId::new(11).unwrap();
        let root_place = PlaceId::new(20).unwrap();
        let src_place = PlaceId::new(21).unwrap();
        let dst_place = PlaceId::new(22).unwrap();
        let root_slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: root_place,
        };
        let other_slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(2).unwrap(),
            place: PlaceId::new(99).unwrap(),
        };
        let dst_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: block_id,
            place: dst_place,
        };
        let src_direct_ptr = VirtualRegisterId(3);
        let dst_addr = VirtualRegisterId(10);
        let dst_ptr = VirtualRegisterId(11);
        let header = empty_entry(vec![
            SelectedInstruction {
                id: SelectedInstructionId(44),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(dst_slot).into(),
                    byte_offset: 0,
                },
                constraint: RegisterConstraintKey::instruction(0),
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: dst_addr,
                    class: RegisterClassId(0),
                    access: RegisterOperandAccess::Def,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }]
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

        let idx_val = ValueId::new(120).unwrap();
        let val_id = ValueId::new(132).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([7; 32]);
        let load_inst = SelectedInstructionId(48);
        let store_inst = SelectedInstructionId(51);

        let build_fn = |src_slot: LocalStorageSlotId, src_frame_offset: u32| {
            let (mut function, _, _, _) = crate::auto_vectorize::tests::build_loop_fixture(
                target::NativeTarget::linux_x64(),
                crate::auto_vectorize::tests::TestLoopKind::I32Copy,
            );
            function.blocks[0].instructions.insert(
                0,
                SelectedInstruction {
                    id: SelectedInstructionId(10),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(src_slot).into(),
                        byte_offset: src_frame_offset,
                    },
                    constraint: RegisterConstraintKey::instruction(0),
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: src_direct_ptr,
                        class: RegisterClassId(0),
                        access: RegisterOperandAccess::Def,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }]
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            );
            function.blocks[0].origin = SelectedBlockOrigin::Source(BlockId::new(1).unwrap());
            function.memory_accesses = vec![
                SelectedMemoryAccess {
                    instruction: load_inst,
                    origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(135).unwrap()),
                    place: src_place,
                    byte_offset: 0,
                    byte_count: 4,
                    role: SelectedMemoryAccessRole::ReadIndexedPrimitive {
                        index: idx_val,
                        stride: 4,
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
                    byte_count: 4,
                    role: SelectedMemoryAccessRole::WriteIndexedPrimitive {
                        index: idx_val,
                        value: val_id,
                        stride: 4,
                        extent: Some(173),
                        obligation,
                        accepted_fact,
                    },
                },
            ];
            let place_index = MemoryPlaceIndex::build(&function);
            (function, place_index)
        };

        let record_type = StructuralTypeId::new(8).unwrap();
        let contract = LegalizedStructuralContract {
            result: None,
            structural_types: vec![StructuralTypeDeclaration {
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
            }]
            .into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: root_place,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(1).unwrap(),
                        structural_type: record_type,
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

        let entry_edge = SelectedSuccessor {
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
                            path: Vec::new().into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                    },
                    transport: SelectedStructuralTransport::Unused,
                    source_indices: Vec::new(),
                },
                SelectedStructuralBinding {
                    semantic: AbstractStructuralBinding {
                        parameter: dst_place,
                        argument: StructuralArgument {
                            place: root_place,
                            path: Vec::new().into(),
                            access: StructuralAccess::MutableBorrow,
                        },
                    },
                    transport: SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(root_slot),
                        byte_offset: 1904,
                        byte_count: 692,
                        destination: dst_slot,
                    },
                    source_indices: Vec::new(),
                },
            ],
            structural_case: None,
            work: Vec::new(),
        };

        let dag = vec![VecDagNode::Load {
            lane_bytes: 4,
            base: BasePointerSource::Direct {
                ptr_vreg: src_direct_ptr,
            },
            place: src_place,
            instruction: load_inst,
            tap_elements: 0,
            offset_exact: true,
        }];
        let check = |src_slot: LocalStorageSlotId, src_frame_offset: u32| {
            let (function, place_index) = build_fn(src_slot, src_frame_offset);
            let bases = reduction::ForwardedBases::parse(&function, &header)
                .expect("valid forwarded bases");
            proves_forwarded_block_parameter_disjointness(ForwardedMapDisjointness {
                function: &function,
                structural: Some(&contract),
                entry_edge: &entry_edge,
                bases: &bases,
                limit: LoopLimit::Constant(172),
                elem_size: 4,
                dst_place,
                dst_base: BasePointerSource::Direct { ptr_vreg: dst_ptr },
                store_instruction: store_inst,
                dag: &dag,
                place_index: &place_index,
            })
        };

        // Positive: [0, 688) and [1904, 2596) in the same local slot are disjoint.
        assert!(check(root_slot, 0));
        // Negative: overlapping range [1500, 2188) vs [1904, 2596) fails closed.
        assert!(!check(root_slot, 1500));
        // Negative: mismatched local slot fails closed.
        assert!(!check(other_slot, 0));
    }

    #[test]
    fn forwarded_bases_parse_admits_dead_frame_address_and_rejects_live_unpaired_address() {
        let header_block = BlockId::new(71).unwrap();
        let source_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: header_block,
            place: PlaceId::new(6).unwrap(),
        };
        let destination_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: header_block,
            place: PlaceId::new(7).unwrap(),
        };
        let source_addr_reg = VirtualRegisterId(25);
        let destination_addr_reg = VirtualRegisterId(26);
        let dead_consumer_reg = VirtualRegisterId(27);
        let make_frame_address =
            |id: u32, slot: LocalStorageSlotId, reg: VirtualRegisterId| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                constraint: RegisterConstraintKey::instruction(0),
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: reg,
                    class: RegisterClassId(0),
                    access: RegisterOperandAccess::Def,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            };

        let header = empty_entry(vec![
            make_frame_address(52, source_slot, source_addr_reg),
            make_frame_address(53, destination_slot, destination_addr_reg),
        ]);
        let (mut function, _, _, _) = crate::auto_vectorize::tests::build_loop_fixture(
            target::NativeTarget::linux_x64(),
            crate::auto_vectorize::tests::TestLoopKind::I32Copy,
        );

        // Positive: dead orphaned FrameAddress rows left by local_slot_forwarding
        // count toward the header prefix and record forwarded slots without a reload register.
        let parsed = reduction::ForwardedBases::parse(&function, &header)
            .expect("dead forwarded FrameAddress prefix must parse");
        assert_eq!(parsed.instruction_count(), 2);
        assert!(parsed.has_forwarded_slot(source_slot));
        assert!(parsed.has_forwarded_slot(destination_slot));
        assert_eq!(parsed.slot_for_register(source_addr_reg), None);
        assert!(!parsed.forwards(source_slot, source_addr_reg));

        // Negative twin: if an unpaired FrameAddress register is still read anywhere
        // in the function, parsing must fail closed.
        function.blocks[0].instructions.push(simple_inst(
            99,
            SelectedInstructionKind::CopyI64,
            source_addr_reg,
            dead_consumer_reg,
        ));
        assert!(
            reduction::ForwardedBases::parse(&function, &header).is_none(),
            "live unpaired FrameAddress must fail closed"
        );
    }

    #[test]
    fn forwarded_direct_source_and_destination_bases_prove_disjointness_and_fail_closed() {
        use operation_operands::values::AbstractStructuralBinding;
        use selected_instructions::{
            FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedBlockOrigin,
            SelectedStructuralBinding, SelectedStructuralTransport, SelectedSuccessorRole,
        };
        use semantic_vocabulary::{PlaceId, StructuralPlaceKind, StructuralTypeId};
        use target_vocabulary::LegalizedStructuralContract;
        use terminal_psi::{
            StructuralAccess, StructuralArgument, StructuralMultiplicity,
            StructuralPlaceDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
        };

        let root_place = PlaceId::new(1).unwrap();
        let source_place = PlaceId::new(6).unwrap();
        let destination_place = PlaceId::new(7).unwrap();
        let root_slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: root_place,
        };
        let header_block = BlockId::new(71).unwrap();
        let source_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: header_block,
            place: source_place,
        };
        let destination_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: header_block,
            place: destination_place,
        };

        let root_type = StructuralTypeId::new(8).unwrap();
        let contract = LegalizedStructuralContract {
            result: None,
            structural_types: vec![StructuralTypeDeclaration {
                id: root_type,
                declaration_identity: Default::default(),
                identity: Default::default(),
                shape: StructuralTypeShape::FixedArray {
                    element: root_type,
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
            }]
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
                    id: source_place,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: header_block,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: destination_place,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: header_block,
                        position: 1,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        };

        let root_base_reg = VirtualRegisterId(4);
        let dead_source_addr_reg = VirtualRegisterId(25);
        let dead_destination_addr_reg = VirtualRegisterId(26);
        let source_direct_reg = VirtualRegisterId(95);
        let destination_direct_reg = VirtualRegisterId(97);

        let make_frame_address =
            |id: u32, slot: LocalStorageSlotId, reg: VirtualRegisterId| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                constraint: RegisterConstraintKey::instruction(0),
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: reg,
                    class: RegisterClassId(0),
                    access: RegisterOperandAccess::Def,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            };

        let header = empty_entry(vec![
            make_frame_address(52, source_slot, dead_source_addr_reg),
            make_frame_address(53, destination_slot, dead_destination_addr_reg),
        ]);

        let index_value = ValueId::new(133).unwrap();
        let stored_value = ValueId::new(134).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([9; 32]);
        let load_instruction = SelectedInstructionId(56);
        let store_instruction = SelectedInstructionId(59);

        let check = |entry_source_offset: u32,
                     actual_source_offset: u32,
                     include_header_slots: bool| {
            let (mut function, _, _, _) = crate::auto_vectorize::tests::build_loop_fixture(
                target::NativeTarget::linux_x64(),
                crate::auto_vectorize::tests::TestLoopKind::I32Copy,
            );
            function.blocks[0].origin = SelectedBlockOrigin::Source(BlockId::new(1).unwrap());
            function.blocks[0].instructions = vec![
                make_frame_address(10, root_slot, root_base_reg),
                simple_inst(
                    11,
                    SelectedInstructionKind::AddressOffset {
                        byte_offset: actual_source_offset,
                    },
                    root_base_reg,
                    source_direct_reg,
                ),
                simple_inst(
                    12,
                    SelectedInstructionKind::AddressOffset { byte_offset: 2942 },
                    root_base_reg,
                    destination_direct_reg,
                ),
            ];
            function.memory_accesses = vec![
                SelectedMemoryAccess {
                    instruction: load_instruction,
                    origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(135).unwrap()),
                    place: source_place,
                    byte_offset: 0,
                    byte_count: 1,
                    role: SelectedMemoryAccessRole::ReadIndexedPrimitive {
                        index: index_value,
                        stride: 1,
                        extent: Some(173),
                        obligation,
                        accepted_fact,
                    },
                },
                SelectedMemoryAccess {
                    instruction: store_instruction,
                    origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(137).unwrap()),
                    place: destination_place,
                    byte_offset: 0,
                    byte_count: 1,
                    role: SelectedMemoryAccessRole::WriteIndexedPrimitive {
                        index: index_value,
                        value: stored_value,
                        stride: 1,
                        extent: Some(173),
                        obligation,
                        accepted_fact,
                    },
                },
            ];
            let entry_edge = SelectedSuccessor {
                role: SelectedSuccessorRole::EdgeTransferContinuation,
                psi_edge: Some(EdgeId::new(91).unwrap()),
                block: SelectedBlockId(11),
                source_target: header_block,
                bindings: Vec::new(),
                structural_bindings: vec![
                    SelectedStructuralBinding {
                        semantic: AbstractStructuralBinding {
                            parameter: source_place,
                            argument: StructuralArgument {
                                place: root_place,
                                path: Vec::new().into(),
                                access: StructuralAccess::SharedBorrow,
                            },
                        },
                        transport: SelectedStructuralTransport::Address {
                            base: SelectedAddressBase::Register(root_base_reg),
                            byte_offset: entry_source_offset,
                            byte_count: 173,
                            destination: source_slot,
                        },
                        source_indices: Vec::new(),
                    },
                    SelectedStructuralBinding {
                        semantic: AbstractStructuralBinding {
                            parameter: destination_place,
                            argument: StructuralArgument {
                                place: root_place,
                                path: Vec::new().into(),
                                access: StructuralAccess::MutableBorrow,
                            },
                        },
                        transport: SelectedStructuralTransport::Address {
                            base: SelectedAddressBase::Register(root_base_reg),
                            byte_offset: 2942,
                            byte_count: 173,
                            destination: destination_slot,
                        },
                        source_indices: Vec::new(),
                    },
                ],
                structural_case: None,
                work: Vec::new(),
            };
            let used_header = if include_header_slots {
                header.clone()
            } else {
                empty_entry(Vec::new())
            };
            let bases = reduction::ForwardedBases::parse(&function, &used_header)
                .expect("valid forwarded bases");
            let place_index = MemoryPlaceIndex::build(&function);
            let dag = vec![VecDagNode::Load {
                lane_bytes: 1,
                base: BasePointerSource::Direct {
                    ptr_vreg: source_direct_reg,
                },
                place: source_place,
                instruction: load_instruction,
                tap_elements: 0,
                offset_exact: true,
            }];
            proves_forwarded_block_parameter_disjointness(ForwardedMapDisjointness {
                function: &function,
                structural: Some(&contract),
                entry_edge: &entry_edge,
                bases: &bases,
                limit: LoopLimit::Constant(172),
                elem_size: 1,
                dst_place: destination_place,
                dst_base: BasePointerSource::Direct {
                    ptr_vreg: destination_direct_reg,
                },
                store_instruction,
                dag: &dag,
                place_index: &place_index,
            })
        };

        // Positive: disjoint forwarded fields [1730, 1903) and [2942, 3115) in owned local slot.
        assert!(check(1730, 1730, true));
        // Negative: overlapping range [2900, 3073) vs [2942, 3115) fails closed.
        assert!(!check(2900, 2900, true));
        // Negative: actual direct pointer offset disagrees with entry binding fails closed.
        assert!(!check(1730, 2942, true));
        // Negative: missing forwarded header slot witness fails closed.
        assert!(!check(1730, 1730, false));
    }
}
