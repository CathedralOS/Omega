use super::*;
use crate::selected_rewrites::rewrites::window_hazards::{UnrosteredReach, unrostered_reach};
use calling_conventions::ValueLocation;
use selected_instructions::SelectedMemoryAccessOrigin;
use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};

const MAX_HOISTED_PER_LOOP: usize = 16;
const MAX_HOISTED_VEC_LOADS_PER_LOOP: usize = 16;
const MAX_HOISTED_SCALAR_LOADS_AARCH64: usize = 6;
const MAX_HOISTED_SCALAR_LOADS_X86_64: usize = 3;
const VEC_PRESSURE_RESERVE: usize = 4;
const GPR_PRESSURE_RESERVE: usize = 6;
const CHEAP_ADDRESS_OFFSET_EXTRA_RESERVE: usize = 2;

fn is_licm_hoistable_kind(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::PackedMaterializeZero
            | SelectedInstructionKind::PackedFromGpr64ZeroExtend
            | SelectedInstructionKind::PackedToGpr64
            | SelectedInstructionKind::PackedHighToGpr64
            | SelectedInstructionKind::Float64ToVector128
            | SelectedInstructionKind::Vector128ToFloat64
            | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            | SelectedInstructionKind::PackedFromGpr64Pair
            | SelectedInstructionKind::BitsToFloat32
            | SelectedInstructionKind::BitsToFloat64
            | SelectedInstructionKind::Float32ToBits
            | SelectedInstructionKind::Float64ToBits
            | SelectedInstructionKind::FrameAddress { .. }
            | SelectedInstructionKind::AddressOffset { .. }
    )
}

pub(super) fn is_obligation_read_role(role: &SelectedMemoryAccessRole) -> bool {
    matches!(
        role,
        SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
    )
}

/// Collects all `PlaceId`s whose declared structural type is a borrowed view
/// descriptor (`@[T]` / `@mutable [T]`, i.e., a 16-byte `(ptr, len)` header
/// whose backing elements live in a separate buffer).
pub(super) fn collect_borrowed_view_places(function: &SelectedFunction) -> Vec<PlaceId> {
    let mut places = Vec::new();
    let Some(structural) = function.structural.as_ref() else {
        return places;
    };
    let types = &structural.structural_types;
    let is_borrowed_descriptor_type = |ty_id| {
        types.iter().any(|decl| {
            decl.id == ty_id
                && matches!(
                    decl.shape,
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                        | StructuralTypeShape::ElementView {
                            access: Some(_),
                            ..
                        }
                )
        })
    };

    for param in &structural.parameters {
        if is_borrowed_descriptor_type(param.semantic.structural_type) {
            push_unique_place(&mut places, param.semantic.place);
        }
    }
    for (_, params) in &function.structural_block_parameters {
        for param in params.iter() {
            if is_borrowed_descriptor_type(param.structural_type) {
                push_unique_place(&mut places, param.place);
            }
        }
    }
    for decl in &structural.structural_places {
        match decl.kind {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } if is_borrowed_descriptor_type(structural_type) => {
                push_unique_place(&mut places, decl.id);
            }
            _ => {}
        }
    }
    places.sort_unstable();
    places
}

fn packed_vec_load_info(kind: &SelectedInstructionKind) -> Option<(u32, u32)> {
    match *kind {
        SelectedInstructionKind::PackedLoad128 { byte_offset } => Some((byte_offset, 16)),
        SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset } => Some((byte_offset, 8)),
        SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset } => Some((byte_offset, 4)),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum LicmPtrRoot {
    Local(LocalStorageSlotId),
    StructuralParam {
        place: PlaceId,
        access: StructuralAccess,
    },
    External(VirtualRegisterId),
}

pub(super) struct PtrOriginInfo {
    pub(super) origins: HashMap<VirtualRegisterId, (LicmPtrRoot, u32)>,
    pub(super) escaped_locals: HashSet<LocalStorageSlotId>,
    pub(super) escaped_owned_params: Vec<PlaceId>,
    /// Canonical function-level pointer register for each `StructuralParam` place
    /// (either its entry `StructuralParameter` vreg or its `Incoming` `Load64` vreg),
    /// paired with `Some(def_block_idx)` if defined by an instruction or `None` if entry-live.
    pub(super) param_root_vreg: Vec<(PlaceId, VirtualRegisterId, Option<usize>)>,
}

fn lookup_place_access(
    table: &[(PlaceId, StructuralAccess)],
    place: PlaceId,
) -> Option<StructuralAccess> {
    table
        .iter()
        .find_map(|&(p, access)| (p == place).then_some(access))
}

fn push_unique_place(places: &mut Vec<PlaceId>, place: PlaceId) {
    if !places.contains(&place) {
        places.push(place);
    }
}

pub(super) fn build_pointer_origins(
    function: &SelectedFunction,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> PtrOriginInfo {
    let mut param_access_by_place: Vec<(PlaceId, StructuralAccess)> = Vec::new();
    let mut stack_by_value_places: Vec<PlaceId> = Vec::new();
    if let Some(structural) = &function.structural {
        for p in &structural.parameters {
            if lookup_place_access(&param_access_by_place, p.semantic.place).is_none() {
                param_access_by_place.push((p.semantic.place, p.semantic.access));
            }
            if matches!(
                p.target.placement.locations.first(),
                Some(ValueLocation::Stack { .. })
            ) {
                push_unique_place(&mut stack_by_value_places, p.semantic.place);
            }
        }
    }
    for (_, params) in &function.structural_block_parameters {
        for p in params.iter() {
            if lookup_place_access(&param_access_by_place, p.place).is_none() {
                param_access_by_place.push((p.place, p.access));
            }
        }
    }

    let vreg_origins: HashMap<VirtualRegisterId, VirtualRegisterOrigin> = function
        .virtual_registers
        .iter()
        .map(|r| (r.id, r.origin))
        .collect();

    let mut origins: HashMap<VirtualRegisterId, (LicmPtrRoot, u32)> = HashMap::new();
    let mut param_root_vreg: Vec<(PlaceId, VirtualRegisterId, Option<usize>)> = Vec::new();
    for r in &function.virtual_registers {
        match r.origin {
            VirtualRegisterOrigin::StructuralParameter { place, .. } => {
                if let Some(access) = lookup_place_access(&param_access_by_place, place) {
                    origins.insert(r.id, (LicmPtrRoot::StructuralParam { place, access }, 0));
                    if !param_root_vreg.iter().any(|&(p, _, _)| p == place) {
                        param_root_vreg.push((place, r.id, None));
                    }
                }
            }
            VirtualRegisterOrigin::EntryParameter { .. } => {
                origins.insert(r.id, (LicmPtrRoot::External(r.id), 0));
            }
            _ => {}
        }
    }

    let mut incoming_addr_vregs: HashSet<VirtualRegisterId> = HashSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress { slot, byte_offset } = inst.kind
                && !inst.operands.is_empty()
            {
                let dst = inst.operands[0].virtual_register;
                if multi_def_vregs.contains(&dst) {
                    continue;
                }
                match slot {
                    FrameStorageSlotId::Local(s) => {
                        origins.insert(dst, (LicmPtrRoot::Local(s), byte_offset));
                    }
                    FrameStorageSlotId::Incoming { .. } => {
                        if byte_offset == 0 {
                            incoming_addr_vregs.insert(dst);
                        }
                        if let Some(VirtualRegisterOrigin::AbiTransport {
                            place,
                            byte_offset: 0,
                            ..
                        }) = vreg_origins.get(&dst).copied()
                            && stack_by_value_places.contains(&place)
                            && let Some(access) = lookup_place_access(&param_access_by_place, place)
                        {
                            origins.insert(
                                dst,
                                (LicmPtrRoot::StructuralParam { place, access }, byte_offset),
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    if !incoming_addr_vregs.is_empty() {
        for (b_idx, block) in function.blocks.iter().enumerate() {
            for inst in &block.instructions {
                if let SelectedInstructionKind::Load64 { byte_offset: 0 } = inst.kind
                    && inst.operands.len() == 2
                    && incoming_addr_vregs.contains(&inst.operands[0].virtual_register)
                {
                    let dst = inst.operands[1].virtual_register;
                    if !multi_def_vregs.contains(&dst)
                        && let Some(VirtualRegisterOrigin::AbiTransport {
                            place,
                            byte_offset: 0,
                            ..
                        }) = vreg_origins.get(&dst).copied()
                        && !stack_by_value_places.contains(&place)
                        && let Some(access) = lookup_place_access(&param_access_by_place, place)
                    {
                        origins.insert(dst, (LicmPtrRoot::StructuralParam { place, access }, 0));
                        if !param_root_vreg.iter().any(|&(p, _, _)| p == place) {
                            param_root_vreg.push((place, dst, Some(b_idx)));
                        }
                    }
                }
            }
        }
    }

    for _ in 0..4 {
        let prev_len = origins.len();
        for block in &function.blocks {
            for inst in &block.instructions {
                match inst.kind {
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&dst)
                            && let Some(&orig) = origins.get(&inst.operands[0].virtual_register)
                        {
                            origins.insert(dst, orig);
                        }
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&dst)
                            && let Some(&(root, off)) =
                                origins.get(&inst.operands[0].virtual_register)
                            && let Some(sum) = off.checked_add(byte_offset)
                        {
                            origins.insert(dst, (root, sum));
                        }
                    }
                    _ => {}
                }
            }
        }
        if origins.len() == prev_len {
            break;
        }
    }

    let mut escaped_locals: HashSet<LocalStorageSlotId> = HashSet::new();
    let mut escaped_owned_params: Vec<PlaceId> = Vec::new();
    let mark_escaped = |root: LicmPtrRoot,
                        escaped_locals: &mut HashSet<LocalStorageSlotId>,
                        escaped_owned_params: &mut Vec<PlaceId>| {
        match root {
            LicmPtrRoot::Local(s) => {
                escaped_locals.insert(s);
            }
            LicmPtrRoot::StructuralParam {
                place,
                access: StructuralAccess::Owned,
            } => {
                push_unique_place(escaped_owned_params, place);
            }
            LicmPtrRoot::StructuralParam { .. } | LicmPtrRoot::External(_) => {}
        }
    };

    for block in &function.blocks {
        for inst in &block.instructions {
            for (pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(root, _)) = origins.get(&op.virtual_register) else {
                    continue;
                };
                let safe_use = (pos == 0
                    && (matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::AddressOffset { .. }
                            | SelectedInstructionKind::CopyBytes
                            | SelectedInstructionKind::ZeroBytes
                            | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
                            | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
                            | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
                            | SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
                            | SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
                    ) || pointer_access(&inst.kind).is_some()))
                    || (pos == 1 && matches!(inst.kind, SelectedInstructionKind::CopyBytes))
                    || packed_op_spec(&inst.kind).is_some_and(|spec| pos <= spec.in_count);
                if !safe_use {
                    mark_escaped(root, &mut escaped_locals, &mut escaped_owned_params);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if let Some(&(root, _)) = origins.get(&op.virtual_register) {
                mark_escaped(root, &mut escaped_locals, &mut escaped_owned_params);
            }
        }
    }

    PtrOriginInfo {
        origins,
        escaped_locals,
        escaped_owned_params,
        param_root_vreg,
    }
}

struct LoopWriteSummary {
    has_any_write: bool,
    has_unknown_write: bool,
    written_locals: HashSet<LocalStorageSlotId>,
    written_places: Vec<PlaceId>,
    written_descriptor_places: Vec<PlaceId>,
}

fn analyze_loop_writes(
    function: &SelectedFunction,
    loop_blocks: &HashSet<usize>,
    loop_ptr_origins: &HashMap<VirtualRegisterId, (LicmPtrRoot, u32)>,
) -> LoopWriteSummary {
    let mut summary = LoopWriteSummary {
        has_any_write: false,
        has_unknown_write: false,
        written_locals: HashSet::new(),
        written_places: Vec::new(),
        written_descriptor_places: Vec::new(),
    };
    let mut loop_inst_ids: HashSet<SelectedInstructionId> = HashSet::new();

    let record_ptr_write = |ptr: VirtualRegisterId, summary: &mut LoopWriteSummary| {
        summary.has_any_write = true;
        if let Some(&(root, _)) = loop_ptr_origins.get(&ptr) {
            match root {
                LicmPtrRoot::Local(s) => {
                    summary.written_locals.insert(s);
                }
                LicmPtrRoot::StructuralParam { place, .. } => {
                    push_unique_place(&mut summary.written_places, place);
                    push_unique_place(&mut summary.written_descriptor_places, place);
                }
                LicmPtrRoot::External(_) => {}
            }
        }
    };

    for &b in loop_blocks {
        for inst in &function.blocks[b].instructions {
            loop_inst_ids.insert(inst.id);
            match inst.kind {
                SelectedInstructionKind::Store64 { slot, .. } => {
                    summary.has_any_write = true;
                    if let FrameStorageSlotId::Local(s) = slot {
                        summary.written_locals.insert(s);
                    } else {
                        summary.has_unknown_write = true;
                    }
                }
                SelectedInstructionKind::CopyBytes => {
                    summary.has_any_write = true;
                    if let Some(dst) = inst.operands.get(1) {
                        record_ptr_write(dst.virtual_register, &mut summary);
                    } else {
                        summary.has_unknown_write = true;
                    }
                }
                SelectedInstructionKind::ZeroBytes
                | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
                | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
                | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
                | SelectedInstructionKind::StorePacked { .. }
                | SelectedInstructionKind::StoreEncodedScalar => {
                    summary.has_any_write = true;
                    if let Some(dst) = inst.operands.first() {
                        record_ptr_write(dst.virtual_register, &mut summary);
                    } else {
                        summary.has_unknown_write = true;
                    }
                }
                _ if pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes) => {
                    summary.has_any_write = true;
                    if let Some(dst) = inst.operands.first() {
                        record_ptr_write(dst.virtual_register, &mut summary);
                    } else {
                        summary.has_unknown_write = true;
                    }
                }
                _ if packed_op_spec(&inst.kind).is_some() => {
                    let spec = packed_op_spec(&inst.kind).unwrap();
                    summary.has_any_write = true;
                    if let Some(dst) = inst.operands.get(spec.in_count) {
                        record_ptr_write(dst.virtual_register, &mut summary);
                    } else {
                        summary.has_unknown_write = true;
                    }
                }
                _ => match unrostered_reach(inst) {
                    UnrosteredReach::Private => {}
                    UnrosteredReach::Store | UnrosteredReach::Unaccounted => {
                        summary.has_any_write = true;
                        summary.has_unknown_write = true;
                    }
                },
            }
        }
    }

    for access in &function.memory_accesses {
        if !loop_inst_ids.contains(&access.instruction) {
            continue;
        }
        match access.role {
            SelectedMemoryAccessRole::WriteLocal { slot } => {
                summary.has_any_write = true;
                summary.written_locals.insert(slot);
                push_unique_place(&mut summary.written_places, access.place);
                push_unique_place(&mut summary.written_descriptor_places, access.place);
            }
            SelectedMemoryAccessRole::WritePlace => {
                summary.has_any_write = true;
                push_unique_place(&mut summary.written_places, access.place);
                push_unique_place(&mut summary.written_descriptor_places, access.place);
            }
            SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. } => {
                summary.has_any_write = true;
                push_unique_place(&mut summary.written_places, access.place);
            }
            _ => {}
        }
    }

    summary
}

/// Computes the peak number of simultaneously live `class_vregs` virtual registers
/// across all instructions in `loop_blocks`.
fn compute_loop_peak_vec_live(
    function: &SelectedFunction,
    header: usize,
    loop_blocks: &HashSet<usize>,
    doms: &[Vec<u64>],
    succs: &[Vec<usize>],
    block_index_by_id: &HashMap<SelectedBlockId, usize>,
    vec_vregs: &HashSet<VirtualRegisterId>,
) -> usize {
    if vec_vregs.is_empty() {
        return 0;
    }

    // Track where each vreg in `vec_vregs` is defined so outside-loop temporaries
    // (defined in exit/tail blocks that do not dominate the loop) are not spuriously
    // marked live-out of the loop.
    let mut vreg_def_blocks: HashMap<VirtualRegisterId, Vec<usize>> = HashMap::new();
    for r in &function.virtual_registers {
        if !vec_vregs.contains(&r.id) {
            continue;
        }
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin
            && let Some(&b_idx) = block_index_by_id.get(&block)
        {
            vreg_def_blocks.entry(r.id).or_default().push(b_idx);
        }
    }
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) && vec_vregs.contains(&op.virtual_register)
                {
                    vreg_def_blocks
                        .entry(op.virtual_register)
                        .or_default()
                        .push(b_idx);
                }
            }
        }
    }
    let may_be_live_out = |vreg: VirtualRegisterId| -> bool {
        match vreg_def_blocks.get(&vreg) {
            // Entry/structural parameters with no explicit block def are live from entry.
            None => true,
            Some(defs) => defs
                .iter()
                .any(|&db| loop_blocks.contains(&db) || dominates(doms, db, header)),
        }
    };

    // Any vreg defined in or dominating the loop and used outside is treated as live-out at exit blocks.
    let mut used_outside_loop: HashSet<VirtualRegisterId> = HashSet::new();
    for (b_idx, block) in function.blocks.iter().enumerate() {
        if loop_blocks.contains(&b_idx) {
            continue;
        }
        for inst in &block.instructions {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && vec_vregs.contains(&op.virtual_register)
                    && may_be_live_out(op.virtual_register)
                {
                    used_outside_loop.insert(op.virtual_register);
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def)
                && vec_vregs.contains(&op.virtual_register)
                && may_be_live_out(op.virtual_register)
            {
                used_outside_loop.insert(op.virtual_register);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Structural)
                    && vec_vregs.contains(&reg)
                    && may_be_live_out(reg)
                {
                    used_outside_loop.insert(reg);
                }
            });
        }
    }

    let mut block_params: HashMap<usize, HashSet<VirtualRegisterId>> = HashMap::new();
    for r in &function.virtual_registers {
        if vec_vregs.contains(&r.id)
            && let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin
            && let Some(&b_idx) = block_index_by_id.get(&block)
            && loop_blocks.contains(&b_idx)
        {
            block_params.entry(b_idx).or_default().insert(r.id);
        }
    }

    let mut ordered: Vec<usize> = loop_blocks.iter().copied().collect();
    ordered.sort_unstable();

    let mut use_sets: HashMap<usize, HashSet<VirtualRegisterId>> = HashMap::new();
    let mut def_sets: HashMap<usize, HashSet<VirtualRegisterId>> = HashMap::new();
    let mut exit_live: HashMap<usize, HashSet<VirtualRegisterId>> = HashMap::new();

    for &b in &ordered {
        let block = &function.blocks[b];
        let mut defs: HashSet<VirtualRegisterId> =
            block_params.get(&b).cloned().unwrap_or_default();
        let mut uses: HashSet<VirtualRegisterId> = HashSet::new();
        for inst in &block.instructions {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && vec_vregs.contains(&op.virtual_register)
                    && !defs.contains(&op.virtual_register)
                {
                    uses.insert(op.virtual_register);
                }
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) && vec_vregs.contains(&op.virtual_register)
                {
                    defs.insert(op.virtual_register);
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def)
                && vec_vregs.contains(&op.virtual_register)
                && !defs.contains(&op.virtual_register)
            {
                uses.insert(op.virtual_register);
            }
        }
        let mut has_outside_succ = false;
        for succ in terminator_successors(&block.terminator) {
            if let Some(&s_idx) = block_index_by_id.get(&succ.block)
                && !loop_blocks.contains(&s_idx)
            {
                has_outside_succ = true;
            }
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Structural)
                    && vec_vregs.contains(&reg)
                    && !defs.contains(&reg)
                {
                    uses.insert(reg);
                }
            });
        }
        if has_outside_succ && !used_outside_loop.is_empty() {
            exit_live.insert(b, used_outside_loop.clone());
        }
        use_sets.insert(b, uses);
        def_sets.insert(b, defs);
    }

    let mut live_in: HashMap<usize, HashSet<VirtualRegisterId>> = HashMap::new();
    let mut live_out: HashMap<usize, HashSet<VirtualRegisterId>> = HashMap::new();
    for &b in &ordered {
        live_in.insert(b, HashSet::new());
        live_out.insert(b, exit_live.get(&b).cloned().unwrap_or_default());
    }

    loop {
        let mut changed = false;
        for &b in ordered.iter().rev() {
            let mut out_set = exit_live.get(&b).cloned().unwrap_or_default();
            for &s in &succs[b] {
                if !loop_blocks.contains(&s) {
                    continue;
                }
                if let Some(s_in) = live_in.get(&s) {
                    let s_params = block_params.get(&s);
                    for &v in s_in {
                        if !s_params.is_some_and(|ps| ps.contains(&v)) {
                            out_set.insert(v);
                        }
                    }
                }
            }
            for succ in terminator_successors(&function.blocks[b].terminator) {
                successor_registers(succ, |role, reg| {
                    if matches!(role, EdgeRegister::Argument | EdgeRegister::Structural)
                        && vec_vregs.contains(&reg)
                    {
                        out_set.insert(reg);
                    }
                });
            }
            let mut in_set = use_sets[&b].clone();
            let defs = &def_sets[&b];
            for &v in &out_set {
                if !defs.contains(&v) {
                    in_set.insert(v);
                }
            }
            if out_set != live_out[&b] || in_set != live_in[&b] {
                live_out.insert(b, out_set);
                live_in.insert(b, in_set);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut peak = 0usize;
    for &b in &ordered {
        let block = &function.blocks[b];
        let mut live = live_out[&b].clone();
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def)
                && vec_vregs.contains(&op.virtual_register)
            {
                live.insert(op.virtual_register);
            }
        }
        peak = peak.max(live.len());
        for inst in block.instructions.iter().rev() {
            for op in &inst.operands {
                if matches!(op.access, RegisterOperandAccess::Def)
                    && vec_vregs.contains(&op.virtual_register)
                {
                    live.insert(op.virtual_register);
                }
            }
            peak = peak.max(live.len());
            for op in &inst.operands {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    live.remove(&op.virtual_register);
                }
            }
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && vec_vregs.contains(&op.virtual_register)
                {
                    live.insert(op.virtual_register);
                }
            }
            peak = peak.max(live.len());
        }
    }
    peak
}

/// Computes block dominator bitsets (`doms[b]` has bit `d` set iff `d` dominates `b`).
fn compute_dominators(
    num_blocks: usize,
    entry_idx: usize,
    preds: &[Vec<usize>],
    succs: &[Vec<usize>],
) -> Vec<Vec<u64>> {
    let words = num_blocks.div_ceil(64);
    let all_ones_tail = if num_blocks.is_multiple_of(64) {
        u64::MAX
    } else {
        (1u64 << (num_blocks % 64)) - 1
    };

    // Reverse postorder from entry_idx for fast convergence.
    let mut visited = vec![false; num_blocks];
    let mut rpo = Vec::with_capacity(num_blocks);
    let mut stack: Vec<(usize, bool)> = vec![(entry_idx, false)];
    while let Some((u, expanded)) = stack.pop() {
        if expanded {
            rpo.push(u);
            continue;
        }
        if visited[u] {
            continue;
        }
        visited[u] = true;
        stack.push((u, true));
        for &v in &succs[u] {
            if !visited[v] {
                stack.push((v, false));
            }
        }
    }
    rpo.reverse();

    let mut doms: Vec<Vec<u64>> = (0..num_blocks)
        .map(|b| {
            if b == entry_idx {
                let mut v = vec![0u64; words];
                v[entry_idx / 64] |= 1u64 << (entry_idx % 64);
                v
            } else {
                let mut v = vec![u64::MAX; words];
                if let Some(last) = v.last_mut() {
                    *last = all_ones_tail;
                }
                v
            }
        })
        .collect();

    loop {
        let mut changed = false;
        for &b in &rpo {
            if b == entry_idx {
                continue;
            }
            let reachable_preds: Vec<usize> =
                preds[b].iter().copied().filter(|&p| visited[p]).collect();
            if reachable_preds.is_empty() {
                continue;
            }
            let mut new_dom = doms[reachable_preds[0]].clone();
            for &p in &reachable_preds[1..] {
                for (w, &pw) in new_dom.iter_mut().zip(&doms[p]) {
                    *w &= pw;
                }
            }
            new_dom[b / 64] |= 1u64 << (b % 64);
            if new_dom != doms[b] {
                doms[b] = new_dom;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    doms
}

#[inline]
fn dominates(doms: &[Vec<u64>], a: usize, b: usize) -> bool {
    (doms[b][a / 64] & (1u64 << (a % 64))) != 0
}

/// Stage 06 Loop-Invariant Code Motion (LICM):
/// Hoists pure, non-trapping constant materializations, bit-transfers
/// (`MaterializeI64`, `BitsToFloat32/64`, `PackedMaterializeZero`, `FrameAddress`,
/// `AddressOffset`), and loop-invariant vector loads (`PackedLoad128`,
/// `PackedLoad64ZeroExtend`, `PackedLoad32ZeroExtend`) from provably immutable
/// or non-aliased storage out of call-free natural loops into their unique
/// `Jump` preheader, with CSE and a target-aware vector register pressure cap.
/// Preserves `blocks_and_calls_unchanged` and exact `provenance` accounting.
pub(super) fn hoist_loop_invariants(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    vec128_class: RegisterClassId,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> bool {
    let num_blocks = function.blocks.len();
    if num_blocks < 2 {
        return false;
    }

    let block_index_by_id: HashMap<SelectedBlockId, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let Some(&entry_idx) = block_index_by_id.get(&function.entry_block) else {
        return false;
    };

    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
    for (u, block) in function.blocks.iter().enumerate() {
        for succ in terminator_successors(&block.terminator) {
            if let Some(&v) = block_index_by_id.get(&succ.block) {
                succs[u].push(v);
                preds[v].push(u);
            }
        }
    }

    let doms = compute_dominators(num_blocks, entry_idx, &preds, &succs);

    // Collect natural loops keyed by header block index, ordered innermost-first.
    let mut loops_by_header: Vec<(usize, HashSet<usize>)> = Vec::new();
    for h in 0..num_blocks {
        let back_sources: Vec<usize> = preds[h]
            .iter()
            .copied()
            .filter(|&p| dominates(&doms, h, p))
            .collect();
        if back_sources.is_empty() {
            continue;
        }
        let mut body: HashSet<usize> = HashSet::new();
        body.insert(h);
        let mut worklist = back_sources;
        while let Some(u) = worklist.pop() {
            if body.insert(u) {
                for &p in &preds[u] {
                    if !body.contains(&p) {
                        worklist.push(p);
                    }
                }
            }
        }
        loops_by_header.push((h, body));
    }
    if loops_by_header.is_empty() {
        return false;
    }
    loops_by_header.sort_by_key(|(h, body)| (body.len(), *h));

    // Track single-def virtual registers across the entire function.
    let mut def_counts: HashMap<VirtualRegisterId, usize> = HashMap::new();
    let mut term_used_vregs: HashSet<VirtualRegisterId> = HashSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    *def_counts.entry(op.virtual_register).or_insert(0) += 1;
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            term_used_vregs.insert(op.virtual_register);
        }
    }
    let reg_class_map: HashMap<VirtualRegisterId, RegisterClassId> = function
        .virtual_registers
        .iter()
        .map(|r| (r.id, r.class))
        .collect();
    let gpr64_class = environment
        .constraint(environment.selected_keys().copy_i64)
        .and_then(|row| row.operands.first().map(|o| o.class));
    let vec_vregs: HashSet<VirtualRegisterId> = function
        .virtual_registers
        .iter()
        .filter(|r| r.class == vec128_class)
        .map(|r| r.id)
        .collect();
    let gpr_vregs: HashSet<VirtualRegisterId> = gpr64_class
        .map(|gpr_class| {
            function
                .virtual_registers
                .iter()
                .filter(|r| r.class == gpr_class)
                .map(|r| r.id)
                .collect()
        })
        .unwrap_or_default();

    // BlockParameters are also defs inside their defining block.
    let mut param_block: HashMap<VirtualRegisterId, usize> = HashMap::new();
    for r in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin
            && let Some(&b_idx) = block_index_by_id.get(&block)
        {
            param_block.insert(r.id, b_idx);
        }
    }

    // Stage 07 assigns every edge-transfer argument/parameter and every tied pair
    // into one `SameHomeComponent` and rejects if any two members interfere.
    // Never hoist an instruction whose defined register belongs to a
    // `SameHomeComponent`, because hoisting extends its live range across the
    // loop and can make it overlap its target block parameter or tied partner.
    let mut protected_same_home_vregs: HashSet<VirtualRegisterId> = HashSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if let Some(tied_op) = op.tied_to {
                    protected_same_home_vregs.insert(op.virtual_register);
                    if let Some(used_op) = inst.operand(tied_op) {
                        protected_same_home_vregs.insert(used_op.virtual_register);
                    }
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Parameter) {
                    protected_same_home_vregs.insert(register);
                }
            });
        }
    }

    // Memory reads carrying obligation evidence must not be dropped or speculatively hoisted.
    let obligation_read_insts: HashSet<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .filter(|access| is_obligation_read_role(&access.role))
        .map(|access| access.instruction)
        .collect();

    let view_places = collect_borrowed_view_places(function);
    let ptr_info = build_pointer_origins(function, multi_def_vregs);
    let allocatable_vecs = environment
        .physical()
        .model()
        .class(vec128_class)
        .map_or(0, |c| c.views.len());
    let allocatable_gprs = gpr64_class
        .and_then(|c| environment.physical().model().class(c))
        .map_or(0, |c| c.views.len());

    let mut total_changed = false;

    for (header, loop_blocks) in loops_by_header {
        // Require a unique non-loop predecessor `preheader` that unconditionally jumps to `header`.
        let outside_preds: Vec<usize> = preds[header]
            .iter()
            .copied()
            .filter(|p| !loop_blocks.contains(p))
            .collect();
        if outside_preds.len() != 1 {
            continue;
        }
        let preheader = outside_preds[0];
        if succs[preheader].len() != 1
            || !matches!(
                function.blocks[preheader].terminator,
                SelectedTerminator::Jump { .. }
            )
        {
            continue;
        }

        // Skip loops containing calls so hoisting does not extend live ranges across call boundaries.
        let has_call = loop_blocks.iter().any(|&b| {
            function.blocks[b]
                .instructions
                .iter()
                .any(|inst| is_call_like_inst(&inst.kind))
        });
        if has_call {
            continue;
        }

        // Collect all vregs defined inside `loop_blocks`.
        let mut loop_defs: HashSet<VirtualRegisterId> = HashSet::new();
        for &b in &loop_blocks {
            for inst in &function.blocks[b].instructions {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        loop_defs.insert(op.virtual_register);
                    }
                }
            }
        }
        for (&vreg, &b) in &param_block {
            if loop_blocks.contains(&b) {
                loop_defs.insert(vreg);
            }
        }

        // Detect pass-through loop-invariant header BlockParameters: bound to `outside`
        // from `preheader` and passed back to themselves on every backedge.
        let header_id = function.blocks[header].id;
        let mut invariant_header_params: HashMap<VirtualRegisterId, VirtualRegisterId> =
            HashMap::new();
        if let SelectedTerminator::Jump { successor, .. } = &function.blocks[preheader].terminator {
            let mut candidates: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                    && !loop_defs.contains(&argument)
                    && !multi_def_vregs.contains(&argument)
                    && param_block.get(&parameter).copied() == Some(header)
                {
                    candidates.push((parameter, argument));
                }
            }
            if !candidates.is_empty() {
                let back_preds: Vec<usize> = preds[header]
                    .iter()
                    .copied()
                    .filter(|p| loop_blocks.contains(p))
                    .collect();
                for (param, outside) in candidates {
                    let all_self = !back_preds.is_empty()
                        && back_preds.iter().all(|&bp| {
                            terminator_successors(&function.blocks[bp].terminator)
                                .into_iter()
                                .filter(|s| s.block == header_id)
                                .all(|s| {
                                    s.bindings.iter().any(|b| {
                                        matches!(
                                            b.transport,
                                            SelectedValueTransport::Registers {
                                                argument,
                                                parameter,
                                            } if parameter == param && argument == param
                                        )
                                    })
                                })
                        });
                    if all_self {
                        invariant_header_params.insert(param, outside);
                    }
                }
            }
        }

        // Build loop-local pointer origin map incorporating invariant header params.
        let mut loop_ptr_origins = ptr_info.origins.clone();
        if !invariant_header_params.is_empty() {
            for (&param, &outside) in &invariant_header_params {
                if let Some(&orig) = ptr_info.origins.get(&outside) {
                    loop_ptr_origins.insert(param, orig);
                }
            }
            for _ in 0..3 {
                let prev = loop_ptr_origins.len();
                for &b in &loop_blocks {
                    for inst in &function.blocks[b].instructions {
                        match inst.kind {
                            SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                                let dst = inst.operands[1].virtual_register;
                                if !multi_def_vregs.contains(&dst)
                                    && let Some(&orig) =
                                        loop_ptr_origins.get(&inst.operands[0].virtual_register)
                                {
                                    loop_ptr_origins.insert(dst, orig);
                                }
                            }
                            SelectedInstructionKind::AddressOffset { byte_offset }
                                if inst.operands.len() == 2 =>
                            {
                                let dst = inst.operands[1].virtual_register;
                                if !multi_def_vregs.contains(&dst)
                                    && let Some(&(root, off)) =
                                        loop_ptr_origins.get(&inst.operands[0].virtual_register)
                                    && let Some(sum) = off.checked_add(byte_offset)
                                {
                                    loop_ptr_origins.insert(dst, (root, sum));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if loop_ptr_origins.len() == prev {
                    break;
                }
            }
        }

        let write_summary = analyze_loop_writes(function, &loop_blocks, &loop_ptr_origins);
        let peak_live_vecs = compute_loop_peak_vec_live(
            function,
            header,
            &loop_blocks,
            &doms,
            &succs,
            &block_index_by_id,
            &vec_vregs,
        );
        let peak_live_gprs = compute_loop_peak_vec_live(
            function,
            header,
            &loop_blocks,
            &doms,
            &succs,
            &block_index_by_id,
            &gpr_vregs,
        );
        let vec_headroom = allocatable_vecs
            .saturating_sub(VEC_PRESSURE_RESERVE)
            .saturating_sub(peak_live_vecs)
            .min(MAX_HOISTED_VEC_LOADS_PER_LOOP);
        let gpr_pressure_budget = allocatable_gprs
            .saturating_sub(GPR_PRESSURE_RESERVE)
            .saturating_sub(peak_live_gprs);
        let gpr_headroom = gpr_pressure_budget.min(if allocatable_gprs >= 24 {
            MAX_HOISTED_SCALAR_LOADS_AARCH64
        } else {
            MAX_HOISTED_SCALAR_LOADS_X86_64
        });

        let mut hoisted_scalar_count = 0usize;
        let mut hoisted_gpr_count = 0usize;
        let mut hoisted_vec_load_count = 0usize;
        let mut hoisted_scalar_load_count = 0usize;
        let mut hoisted_vec_loads: HashMap<(LicmPtrRoot, u32, u32), VirtualRegisterId> =
            HashMap::new();
        let mut hoisted_scalar_loads: HashMap<(LicmPtrRoot, u32), VirtualRegisterId> =
            HashMap::new();
        let mut cse_remap: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
        let mut hoisted_mem_insts: HashSet<SelectedInstructionId> = HashSet::new();

        let mut ordered_blocks: Vec<usize> = loop_blocks.iter().copied().collect();
        ordered_blocks.sort_unstable();

        loop {
            let mut hoisted_any = false;
            for &b in &ordered_blocks {
                let can_transfer_to_term = !matches!(
                    function.blocks[b].terminator,
                    SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                ) && !terminator_successors(
                    &function.blocks[b].terminator,
                )
                .iter()
                .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
                let mut keep = Vec::with_capacity(function.blocks[b].instructions.len());
                let mut to_hoist = Vec::new();
                let mut left_provs = Vec::new();
                let mut header_prefix_non_trapping = b == header;

                for mut inst in std::mem::take(&mut function.blocks[b].instructions) {
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_to_term
                            && inst.provenance.edges.is_empty()
                            && inst.provenance.obligations.is_empty());
                    let implicit_uses_ok = inst.implicit_uses.is_empty()
                        || matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. });
                    let def_and_meta_ok = prov_ok
                        && implicit_uses_ok
                        && inst.implicit_defs.is_empty()
                        && inst.clobbers.is_empty()
                        && inst
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                        && inst
                            .operands
                            .iter()
                            .any(|o| o.access == RegisterOperandAccess::Def)
                        && inst.operands.iter().all(|o| match o.access {
                            RegisterOperandAccess::Def => {
                                !multi_def_vregs.contains(&o.virtual_register)
                                    && !protected_same_home_vregs.contains(&o.virtual_register)
                                    && def_counts.get(&o.virtual_register).copied() == Some(1)
                            }
                            RegisterOperandAccess::Use => true,
                            RegisterOperandAccess::UseDef => false,
                        });
                    let common_ok = def_and_meta_ok
                        && inst.operands.iter().all(|o| match o.access {
                            RegisterOperandAccess::Use => {
                                !loop_defs.contains(&o.virtual_register)
                                    || invariant_header_params.contains_key(&o.virtual_register)
                            }
                            _ => true,
                        });

                    let defines_gpr = inst.operands.iter().any(|o| {
                        o.access == RegisterOperandAccess::Def
                            && gpr_vregs.contains(&o.virtual_register)
                    });
                    let gpr_hoist_allowed = if !defines_gpr {
                        true
                    } else if matches!(
                        inst.kind,
                        SelectedInstructionKind::AddressOffset { byte_offset }
                            if byte_offset < 4096
                    ) {
                        // A 1-cycle `add x, base, #imm12` cannot be rematerialized if spilled;
                        // only hoist it when comfortable GPR headroom remains.
                        hoisted_gpr_count + CHEAP_ADDRESS_OFFSET_EXTRA_RESERVE < gpr_pressure_budget
                    } else {
                        hoisted_gpr_count < gpr_pressure_budget
                    };

                    if common_ok
                        && hoisted_scalar_count < MAX_HOISTED_PER_LOOP
                        && gpr_hoist_allowed
                        && is_licm_hoistable_kind(&inst.kind)
                    {
                        for op in &mut inst.operands {
                            if op.access == RegisterOperandAccess::Use
                                && let Some(&outside) =
                                    invariant_header_params.get(&op.virtual_register)
                            {
                                op.virtual_register = outside;
                            } else if op.access == RegisterOperandAccess::Def {
                                loop_defs.remove(&op.virtual_register);
                            }
                        }
                        if !is_pure_provenance(&inst.provenance) {
                            left_provs.push(std::mem::take(&mut inst.provenance));
                        }
                        to_hoist.push(inst);
                        hoisted_scalar_count += 1;
                        if defines_gpr {
                            hoisted_gpr_count += 1;
                        }
                        hoisted_any = true;
                        total_changed = true;
                        continue;
                    }

                    if common_ok
                        && !write_summary.has_unknown_write
                        && !obligation_read_insts.contains(&inst.id)
                        && let Some((byte_offset, load_width)) = packed_vec_load_info(&inst.kind)
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        let dst_vreg = inst.operands[1].virtual_register;
                        let effective_ptr = invariant_header_params
                            .get(&ptr_vreg)
                            .copied()
                            .unwrap_or(ptr_vreg);

                        let safe_load_key = match loop_ptr_origins.get(&ptr_vreg).copied() {
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::SharedBorrow,
                                },
                                base_off,
                            )) if !write_summary.written_places.contains(&place) => {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::Owned,
                                },
                                base_off,
                            )) if !ptr_info.escaped_owned_params.contains(&place)
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((root @ LicmPtrRoot::Local(slot), base_off))
                                if !ptr_info.escaped_locals.contains(&slot)
                                    && !write_summary.written_locals.contains(&slot) =>
                            {
                                let slot_size = slot_sizes.get(&slot).copied().unwrap_or(0);
                                base_off
                                    .checked_add(byte_offset)
                                    .filter(|t| {
                                        (*t as usize)
                                            .checked_add(load_width as usize)
                                            .is_some_and(|end| end <= slot_size)
                                    })
                                    .map(|t| (root, t))
                            }
                            Some((root @ LicmPtrRoot::External(_), base_off))
                                if !write_summary.has_any_write && header_prefix_non_trapping =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            None if !write_summary.has_any_write && header_prefix_non_trapping => {
                                Some((LicmPtrRoot::External(effective_ptr), byte_offset))
                            }
                            _ => None,
                        };

                        if let Some((root, total_off)) = safe_load_key {
                            let cse_key = (root, total_off, load_width);
                            if let Some(&existing) = hoisted_vec_loads.get(&cse_key)
                                && !term_used_vregs.contains(&dst_vreg)
                                && reg_class_map.get(&existing) == reg_class_map.get(&dst_vreg)
                            {
                                loop_defs.remove(&dst_vreg);
                                if !is_pure_provenance(&inst.provenance) {
                                    left_provs.push(std::mem::take(&mut inst.provenance));
                                }
                                cse_remap.insert(dst_vreg, existing);
                                hoisted_any = true;
                                total_changed = true;
                                continue;
                            }
                            if hoisted_vec_load_count < vec_headroom {
                                inst.operands[0].virtual_register = effective_ptr;
                                loop_defs.remove(&dst_vreg);
                                if !is_pure_provenance(&inst.provenance) {
                                    left_provs.push(std::mem::take(&mut inst.provenance));
                                }
                                hoisted_vec_loads.insert(cse_key, dst_vreg);
                                hoisted_mem_insts.insert(inst.id);
                                to_hoist.push(inst);
                                hoisted_vec_load_count += 1;
                                hoisted_any = true;
                                total_changed = true;
                                continue;
                            }
                        }
                    }

                    if def_and_meta_ok
                        && !write_summary.has_unknown_write
                        && !obligation_read_insts.contains(&inst.id)
                        && let SelectedInstructionKind::Load64 { byte_offset } = inst.kind
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        let dst_vreg = inst.operands[1].virtual_register;
                        let resolved_ptr = if !loop_defs.contains(&ptr_vreg) {
                            Some(ptr_vreg)
                        } else if let Some(&outside) = invariant_header_params.get(&ptr_vreg) {
                            Some(outside)
                        } else if let Some(&(LicmPtrRoot::StructuralParam { place, .. }, 0)) =
                            loop_ptr_origins.get(&ptr_vreg)
                            && let Some((root_vreg, def_block)) = ptr_info
                                .param_root_vreg
                                .iter()
                                .find_map(|&(p, v, db)| (p == place).then_some((v, db)))
                            && !loop_defs.contains(&root_vreg)
                            && def_block.is_none_or(|db| dominates(&doms, db, preheader))
                        {
                            Some(root_vreg)
                        } else {
                            None
                        };
                        if let Some(effective_ptr) = resolved_ptr {
                            let safe_load_key = match loop_ptr_origins.get(&ptr_vreg).copied() {
                                Some((
                                    root @ LicmPtrRoot::StructuralParam { place, access },
                                    base_off,
                                )) => {
                                    let total_off = base_off.checked_add(byte_offset);
                                    let is_view_descriptor_word =
                                        view_places.binary_search(&place).is_ok()
                                            && total_off.is_some_and(|t| matches!(t, 0 | 8))
                                            && !write_summary
                                                .written_descriptor_places
                                                .contains(&place);
                                    if is_view_descriptor_word {
                                        total_off.map(|t| (root, t))
                                    } else if access == StructuralAccess::SharedBorrow
                                        && !write_summary.written_places.contains(&place)
                                    {
                                        total_off.map(|t| (root, t))
                                    } else if access == StructuralAccess::Owned
                                        && !ptr_info.escaped_owned_params.contains(&place)
                                        && !write_summary.written_places.contains(&place)
                                    {
                                        total_off.map(|t| (root, t))
                                    } else {
                                        None
                                    }
                                }
                                Some((root @ LicmPtrRoot::Local(slot), base_off))
                                    if !ptr_info.escaped_locals.contains(&slot)
                                        && !write_summary.written_locals.contains(&slot) =>
                                {
                                    let slot_size = slot_sizes.get(&slot).copied().unwrap_or(0);
                                    base_off
                                        .checked_add(byte_offset)
                                        .filter(|t| {
                                            (*t as usize)
                                                .checked_add(8)
                                                .is_some_and(|end| end <= slot_size)
                                        })
                                        .map(|t| (root, t))
                                }
                                Some((root @ LicmPtrRoot::External(_), base_off))
                                    if !write_summary.has_any_write
                                        && header_prefix_non_trapping =>
                                {
                                    base_off.checked_add(byte_offset).map(|t| (root, t))
                                }
                                None if !write_summary.has_any_write
                                    && header_prefix_non_trapping =>
                                {
                                    Some((LicmPtrRoot::External(effective_ptr), byte_offset))
                                }
                                _ => None,
                            };

                            if let Some((root, total_off)) = safe_load_key {
                                let cse_key = (root, total_off);
                                if let Some(&existing) = hoisted_scalar_loads.get(&cse_key)
                                    && !term_used_vregs.contains(&dst_vreg)
                                    && reg_class_map.get(&existing) == reg_class_map.get(&dst_vreg)
                                {
                                    loop_defs.remove(&dst_vreg);
                                    if !is_pure_provenance(&inst.provenance) {
                                        left_provs.push(std::mem::take(&mut inst.provenance));
                                    }
                                    cse_remap.insert(dst_vreg, existing);
                                    hoisted_any = true;
                                    total_changed = true;
                                    continue;
                                }
                                if hoisted_scalar_load_count < gpr_headroom
                                    && hoisted_gpr_count < gpr_pressure_budget
                                {
                                    inst.operands[0].virtual_register = effective_ptr;
                                    loop_defs.remove(&dst_vreg);
                                    if !is_pure_provenance(&inst.provenance) {
                                        left_provs.push(std::mem::take(&mut inst.provenance));
                                    }
                                    hoisted_scalar_loads.insert(cse_key, dst_vreg);
                                    hoisted_mem_insts.insert(inst.id);
                                    to_hoist.push(inst);
                                    hoisted_scalar_load_count += 1;
                                    hoisted_gpr_count += 1;
                                    hoisted_any = true;
                                    total_changed = true;
                                    continue;
                                }
                            }
                        }
                    }

                    if header_prefix_non_trapping
                        && register_op_purity(&inst.kind).is_none()
                        && !is_licm_hoistable_kind(&inst.kind)
                    {
                        header_prefix_non_trapping = false;
                    }
                    keep.push(inst);
                }
                function.blocks[b].instructions = keep;
                if !left_provs.is_empty() {
                    let tp = cleanup::term_prov_mut(&mut function.blocks[b].terminator);
                    for p in left_provs {
                        cleanup::merge_provenance_into(tp, p);
                    }
                }
                if !to_hoist.is_empty() {
                    function.blocks[preheader].instructions.extend(to_hoist);
                }
            }
            if !hoisted_any {
                break;
            }
        }

        if !hoisted_mem_insts.is_empty() {
            let preheader_source_block = function.blocks[preheader].source_block();
            for access in &mut function.memory_accesses {
                if hoisted_mem_insts.contains(&access.instruction)
                    && matches!(access.origin, SelectedMemoryAccessOrigin::Block(_))
                {
                    access.origin = SelectedMemoryAccessOrigin::Block(preheader_source_block);
                }
            }
        }

        if !cse_remap.is_empty() {
            for block in &mut function.blocks {
                for inst in &mut block.instructions {
                    for op in &mut inst.operands {
                        if matches!(op.access, RegisterOperandAccess::Use) {
                            let mut cur = op.virtual_register;
                            while let Some(&next) = cse_remap.get(&cur) {
                                cur = next;
                            }
                            op.virtual_register = cur;
                        }
                    }
                }
            }
        }
    }

    total_changed
}
