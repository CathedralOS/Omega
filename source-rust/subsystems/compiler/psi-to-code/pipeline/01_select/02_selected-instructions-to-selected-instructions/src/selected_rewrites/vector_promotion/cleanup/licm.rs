// Loop-invariant code motion for selected functions: hoists pure operations and non-aliased loads into unique `Jump` preheaders under per-class register pressure budgets, then delegates mutable-field promotion to `loop_scalar_promotion.rs`.

#[path = "loop_scalar_promotion.rs"]
mod loop_scalar_promotion;

use super::*;
use crate::selected_rewrites::rewrites::window_hazards::{UnrosteredReach, unrostered_reach};
use calling_conventions::ValueLocation;
use selected_instruction_analyses::allocation_legality::compute::evex_vl_eligible_registers;

use selected_instruction_analyses::loop_optimization::legality::LoopVectorBank;
use selected_instructions::scratch::{StampMap, StampSet};
use selected_instructions::{SelectedImageAddressReference, SelectedMemoryAccessOrigin};
use semantic_vocabulary::{MachineId, OperationId, PlaceId, StructuralPlaceKind};
use target::{X86FeatureSet, X86TargetFeature};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};

/// Generation-stamped dense map keyed by `VirtualRegisterId`, tracking live
/// entry count for O(1) fixed-point convergence checks.
#[derive(Clone)]
pub(super) struct VregStampMap<V> {
    inner: StampMap<V>, // generation-stamped storage; avoids O(V) zeroing between loops
    len: usize,         // exact count of currently live entries for O(1) fixed-point checks
}

impl<V> VregStampMap<V> {
    fn new() -> Self {
        Self {
            inner: StampMap::new(),
            len: 0,
        }
    }

    #[inline]
    pub(super) fn get(&self, key: &VirtualRegisterId) -> Option<&V> {
        self.inner.get(key.0)
    }

    #[inline]
    fn insert(&mut self, key: VirtualRegisterId, value: V) {
        if self.inner.insert(key.0, value).is_none() {
            self.len += 1;
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn clear(&mut self) {
        self.inner.clear();
        self.len = 0;
    }
}

impl<V> Default for VregStampMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

/// Compact linear set for small local/incoming slot sets (typically 0..8 items).
pub(super) struct SmallSet<T> {
    items: Vec<T>,
}

impl<T: Eq> SmallSet<T> {
    fn new() -> Self {
        Self { items: Vec::new() }
    }

    #[inline]
    fn insert(&mut self, item: T) {
        if !self.items.contains(&item) {
            self.items.push(item);
        }
    }

    #[inline]
    fn contains(&self, item: &T) -> bool {
        self.items.contains(item)
    }

    #[inline]
    fn clear(&mut self) {
        self.items.clear();
    }
}

impl<T: Eq> Default for SmallSet<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// Compact linear map for tiny per-loop CSE tables (capped at 8..16 entries).
struct SmallMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K: Eq, V> SmallMap<K, V> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    #[inline]
    fn get(&self, key: &K) -> Option<&V> {
        self.entries
            .iter()
            .find_map(|(k, v)| (k == key).then_some(v))
    }

    #[inline]
    fn contains_key(&self, key: &K) -> bool {
        self.entries.iter().any(|(k, _)| k == key)
    }

    #[inline]
    fn insert(&mut self, key: K, value: V) {
        if let Some((_, existing)) = self.entries.iter_mut().find(|(k, _)| k == &key) {
            *existing = value;
        } else {
            self.entries.push((key, value));
        }
    }

    #[inline]
    fn insert_if_absent(&mut self, key: K, value: V) {
        if !self.contains_key(&key) {
            self.entries.push((key, value));
        }
    }
}

const MAX_HOISTED_PER_LOOP: usize = 16;
const MAX_HOISTED_VEC_LOADS_PER_LOOP: usize = 16;
const MAX_HOISTED_SCALAR_LOADS_AARCH64: usize = 8;
const MAX_HOISTED_SCALAR_LOADS_X86_64: usize = 6;
const VEC_PRESSURE_RESERVE: usize = 4;
// Physical reservations are already excluded. Keep up to six temporaries
// for addressing, tied operands and edge copies, capped at a third of the
// usable bank so small banks still have room for invariant values.
fn gpr_pressure_reserve(capacity: usize) -> usize {
    (capacity / 3).min(6)
}
const CHEAP_ADDRESS_OFFSET_EXTRA_RESERVE: usize = 2;

fn scalar_load_info(kind: &SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar-load recognizer for LICM; non-scalar-load kinds return None.
    match kind {
        SelectedInstructionKind::Load64 { byte_offset } => Some((*byte_offset, 8)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((*byte_offset, 4)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((*byte_offset, 2)),
        SelectedInstructionKind::Load8 { byte_offset } => Some((*byte_offset, 1)),
        _ => None,
    }
}

fn inst_blocks_provenance_transfer_to_terminator(inst: &SelectedInstruction) -> bool {
    inst.kind.is_call_or_barrier()
        || inst.kind.effect().may_trap
        || (inst.provenance.has_any_obligations() && !is_licm_hoistable_kind(&inst.kind))
}

fn can_transfer_block_provenance_to_terminator(terminator: &SelectedTerminator) -> bool {
    !matches!(
        terminator,
        SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::EliminateEmpty { .. }
    ) && !terminator_successors(terminator)
        .iter()
        .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }))
}

fn is_licm_hoistable_kind(kind: &SelectedInstructionKind) -> bool {
    kind.is_licm_safe()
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
    let mut borrowed_types = Vec::new();
    collect_borrowed_view_places_into(function, &mut places, &mut borrowed_types);
    places
}

pub(super) fn collect_borrowed_view_places_into(
    function: &SelectedFunction,
    places: &mut Vec<PlaceId>,
    borrowed_types: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) {
    places.clear();
    borrowed_types.clear();
    let Some(structural) = function.structural.as_ref() else {
        return;
    };
    for decl in &structural.structural_types {
        if matches!(
            decl.shape,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                | StructuralTypeShape::ElementView {
                    access: Some(_),
                    ..
                }
        ) {
            borrowed_types.push(decl.id);
        }
    }
    if borrowed_types.is_empty() {
        return;
    }
    if !borrowed_types.is_sorted() {
        borrowed_types.sort_unstable();
    }
    borrowed_types.dedup();
    let is_borrowed_descriptor_type = |ty_id| borrowed_types.binary_search(&ty_id).is_ok();

    for param in &structural.parameters {
        if is_borrowed_descriptor_type(param.semantic.structural_type) {
            push_unique_place(places, param.semantic.place);
        }
    }
    for (_, params) in &function.structural_block_parameters {
        for param in params.iter() {
            if is_borrowed_descriptor_type(param.structural_type) {
                push_unique_place(places, param.place);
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
                push_unique_place(places, decl.id);
            }
            StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. }
            | StructuralPlaceKind::Result => {}
        }
    }
    if !places.is_sorted() {
        places.sort_unstable();
    }
}

// Two forms can read the same bytes but produce different lane layouts.
// All admitted forms have only a byte offset, folded into the root-relative key.
type PackedLoadKey = (
    LicmPtrRoot,
    u32,
    std::mem::Discriminant<SelectedInstructionKind>,
);

fn packed_vec_load_info(
    kind: &SelectedInstructionKind,
    features: X86FeatureSet,
) -> Option<(u32, u32)> {
    use SelectedInstructionKind as Kind;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Admit only single-result loads with a known preheader encoding.
    match kind {
        Kind::PackedLoad512 { .. } if features.contains(X86TargetFeature::Avx512f) => (),
        Kind::PackedBroadcastLoad64To256 { .. } | Kind::PackedBroadcastLoad128To256 { .. }
            if features.contains(X86TargetFeature::Avx2) => {}
        Kind::PackedLoad256 { .. }
        | Kind::PackedLoad128 { .. }
        | Kind::PackedLoad64ZeroExtend { .. }
        | Kind::PackedLoad32ZeroExtend { .. } => (),
        _ => return None,
    }
    let (false, offset, width) = kind.pointer_access()? else {
        return None;
    };
    Some((offset, u32::try_from(width).ok()?))
}

fn is_vector_transfer(kind: &SelectedInstructionKind, features: X86FeatureSet) -> bool {
    can_hoist_zmm_broadcast(kind, features)
        || matches!(
            kind,
            SelectedInstructionKind::PackedBroadcastGpr { .. }
                | SelectedInstructionKind::PackedBroadcastGpr256 { .. }
                | SelectedInstructionKind::PackedFromGpr64Pair
                | SelectedInstructionKind::PackedFromGpr64ZeroExtend
                | SelectedInstructionKind::Float64ToVector128
                | SelectedInstructionKind::BitsToFloat32
                | SelectedInstructionKind::BitsToFloat64
        )
}

fn can_hoist_zmm_broadcast(kind: &SelectedInstructionKind, features: X86FeatureSet) -> bool {
    let SelectedInstructionKind::PackedBroadcastGpr512 { lane_bytes } = kind else {
        return false;
    };
    features.contains(X86TargetFeature::Avx512f)
        && match lane_bytes {
            1 | 2 => features.contains(X86TargetFeature::Avx512bw),
            4 | 8 => true,
            _ => false,
        }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum LicmPtrRoot {
    Local(LocalStorageSlotId),
    Incoming {
        parameter_index: u32,
        abi_stack_byte_offset: u32,
    },
    StructuralParam {
        place: PlaceId,
        access: StructuralAccess,
    },
    ReadOnlyStatic {
        owner: Option<MachineId>,
        operation: OperationId,
        place: PlaceId,
    },
    External(VirtualRegisterId),
}

#[derive(Default)]
pub(super) struct PtrOriginInfo {
    pub(super) origins: VregStampMap<(LicmPtrRoot, u32)>,
    pub(super) escaped_locals: SmallSet<LocalStorageSlotId>,
    pub(super) escaped_incoming: SmallSet<(u32, u32)>,
    pub(super) escaped_owned_params: Vec<PlaceId>,
    pub(super) escaped_mutable_params: Vec<PlaceId>,
    /// Canonical function-level pointer register for each `StructuralParam` place
    /// (either its entry `StructuralParameter` vreg or its `Incoming` `Load64` vreg),
    /// paired with `Some(def_block_idx)` if defined by an instruction or `None` if entry-live.
    pub(super) param_root_vreg: Vec<(PlaceId, VirtualRegisterId, Option<usize>)>,
}

impl PtrOriginInfo {
    pub(super) fn clear(&mut self) {
        self.origins.clear();
        self.escaped_locals.clear();
        self.escaped_incoming.clear();
        self.escaped_owned_params.clear();
        self.escaped_mutable_params.clear();
        self.param_root_vreg.clear();
    }
}

#[derive(Default)]
pub(super) struct PtrOriginScratch {
    param_access_by_place: Vec<(PlaceId, StructuralAccess)>,
    stack_by_value_places: Vec<PlaceId>,
    abi_transport_zero_place: StampMap<PlaceId>,
    incoming_addr_vregs: StampSet,
    prop_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
    worklist: Vec<VirtualRegisterId>,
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
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> PtrOriginInfo {
    let mut out = PtrOriginInfo::default();
    let mut scratch = PtrOriginScratch::default();
    build_pointer_origins_into(function, is_multi_def, &mut out, &mut scratch);
    out
}

pub(super) fn build_pointer_origins_into(
    function: &SelectedFunction,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    out: &mut PtrOriginInfo,
    scratch: &mut PtrOriginScratch,
) {
    out.clear();
    scratch.param_access_by_place.clear();
    scratch.stack_by_value_places.clear();
    scratch.abi_transport_zero_place.clear();
    scratch.incoming_addr_vregs.clear();
    scratch.prop_edges.clear();
    scratch.worklist.clear();
    let param_access_by_place = &mut scratch.param_access_by_place;
    let stack_by_value_places = &mut scratch.stack_by_value_places;
    if let Some(structural) = &function.structural {
        for p in &structural.parameters {
            if lookup_place_access(param_access_by_place, p.semantic.place).is_none() {
                param_access_by_place.push((p.semantic.place, p.semantic.access));
            }
            if matches!(
                p.target.placement.locations.first(),
                Some(ValueLocation::Stack { .. })
            ) {
                push_unique_place(stack_by_value_places, p.semantic.place);
            }
        }
    }
    for (_, params) in &function.structural_block_parameters {
        for p in params.iter() {
            if lookup_place_access(param_access_by_place, p.place).is_none() {
                param_access_by_place.push((p.place, p.access));
            }
        }
    }

    let origins = &mut out.origins;
    let param_root_vreg = &mut out.param_root_vreg;
    let abi_transport_zero_place = &mut scratch.abi_transport_zero_place;
    let escaped_locals = &mut out.escaped_locals;
    let escaped_incoming = &mut out.escaped_incoming;
    let escaped_owned_params = &mut out.escaped_owned_params;
    let escaped_mutable_params = &mut out.escaped_mutable_params;
    let mark_escaped = |root: LicmPtrRoot,
                        is_edge_use: bool,
                        escaped_locals: &mut SmallSet<LocalStorageSlotId>,
                        escaped_incoming: &mut SmallSet<(u32, u32)>,
                        escaped_owned_params: &mut Vec<PlaceId>,
                        escaped_mutable_params: &mut Vec<PlaceId>| {
        match root {
            LicmPtrRoot::Local(s) => {
                escaped_locals.insert(s);
            }
            LicmPtrRoot::Incoming {
                parameter_index,
                abi_stack_byte_offset,
            } => {
                escaped_incoming.insert((parameter_index, abi_stack_byte_offset));
            }
            LicmPtrRoot::StructuralParam {
                place,
                access: StructuralAccess::Owned,
            } => {
                push_unique_place(escaped_owned_params, place);
            }
            LicmPtrRoot::StructuralParam {
                place,
                access: StructuralAccess::MutableBorrow,
            } if !is_edge_use => {
                push_unique_place(escaped_mutable_params, place);
            }
            LicmPtrRoot::StructuralParam { .. }
            | LicmPtrRoot::ReadOnlyStatic { .. }
            | LicmPtrRoot::External(_) => {}
        }
    };
    for r in &function.virtual_registers {
        match r.origin {
            VirtualRegisterOrigin::StructuralParameter { place, .. } => {
                if let Some(access) = lookup_place_access(param_access_by_place, place) {
                    if is_multi_def(r.id) {
                        mark_escaped(
                            LicmPtrRoot::StructuralParam { place, access },
                            false,
                            escaped_locals,
                            escaped_incoming,
                            escaped_owned_params,
                            escaped_mutable_params,
                        );
                    } else {
                        origins.insert(r.id, (LicmPtrRoot::StructuralParam { place, access }, 0));
                        if !param_root_vreg.iter().any(|&(p, _, _)| p == place) {
                            param_root_vreg.push((place, r.id, None));
                        }
                    }
                }
            }
            VirtualRegisterOrigin::EntryParameter { .. } => {
                if !is_multi_def(r.id) {
                    origins.insert(r.id, (LicmPtrRoot::External(r.id), 0));
                }
            }
            VirtualRegisterOrigin::AbiTransport {
                place,
                byte_offset: 0,
                ..
            } => {
                abi_transport_zero_place.insert(r.id.0, place);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::BlockParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }

    let incoming_addr_vregs = &mut scratch.incoming_addr_vregs;
    let mut any_incoming_addr = false;
    let prop_edges = &mut scratch.prop_edges;
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Single pass collects pointer roots and CopyI64/AddressOffset propagation edges.
            match inst.kind {
                SelectedInstructionKind::ImageAddress {
                    reference: SelectedImageAddressReference::ByteLiteral { operation, place },
                } if !inst.operands.is_empty() => {
                    let dst = inst.operands[0].virtual_register;
                    if !is_multi_def(dst) {
                        origins.insert(
                            dst,
                            (
                                LicmPtrRoot::ReadOnlyStatic {
                                    owner: None,
                                    operation,
                                    place,
                                },
                                0,
                            ),
                        );
                    }
                }
                SelectedInstructionKind::ImageAddress {
                    reference:
                        SelectedImageAddressReference::InlinedByteLiteral {
                            owner,
                            operation,
                            place,
                        },
                } if !inst.operands.is_empty() => {
                    let dst = inst.operands[0].virtual_register;
                    if !is_multi_def(dst) {
                        origins.insert(
                            dst,
                            (
                                LicmPtrRoot::ReadOnlyStatic {
                                    owner: Some(owner),
                                    operation,
                                    place,
                                },
                                0,
                            ),
                        );
                    }
                }
                SelectedInstructionKind::FrameAddress { slot, byte_offset } => {
                    let root = match slot {
                        FrameStorageSlotId::Local(s) => Some(LicmPtrRoot::Local(s)),
                        FrameStorageSlotId::Incoming {
                            parameter_index,
                            abi_stack_byte_offset,
                        } => {
                            if let Some(dst_op) = inst.operands.first()
                                && let Some(&place) =
                                    abi_transport_zero_place.get(dst_op.virtual_register.0)
                                && stack_by_value_places.contains(&place)
                                && let Some(access) =
                                    lookup_place_access(param_access_by_place, place)
                            {
                                Some(LicmPtrRoot::StructuralParam { place, access })
                            } else {
                                Some(LicmPtrRoot::Incoming {
                                    parameter_index,
                                    abi_stack_byte_offset,
                                })
                            }
                        }
                        FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Outgoing(_) => {
                            None
                        }
                    };
                    let Some(root) = root else {
                        continue;
                    };
                    let Some(dst_op) = inst.operands.first() else {
                        mark_escaped(
                            root,
                            false,
                            escaped_locals,
                            escaped_incoming,
                            escaped_owned_params,
                            escaped_mutable_params,
                        );
                        continue;
                    };
                    let dst = dst_op.virtual_register;
                    if is_multi_def(dst) {
                        // An untracked multi-def address register can alias this slot anywhere.
                        mark_escaped(
                            root,
                            false,
                            escaped_locals,
                            escaped_incoming,
                            escaped_owned_params,
                            escaped_mutable_params,
                        );
                        continue;
                    }
                    if matches!(slot, FrameStorageSlotId::Incoming { .. }) && byte_offset == 0 {
                        incoming_addr_vregs.insert(dst.0);
                        any_incoming_addr = true;
                    }
                    origins.insert(dst, (root, byte_offset));
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        prop_edges.push((inst.operands[0].virtual_register, dst, 0));
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        prop_edges.push((inst.operands[0].virtual_register, dst, byte_offset));
                    }
                }
                _ => {}
            }
        }
    }

    if any_incoming_addr {
        for (b_idx, block) in function.blocks.iter().enumerate() {
            for inst in &block.instructions {
                if let SelectedInstructionKind::Load64 { byte_offset: 0 } = inst.kind
                    && inst.operands.len() == 2
                    && incoming_addr_vregs.contains(inst.operands[0].virtual_register.0)
                {
                    let dst = inst.operands[1].virtual_register;
                    if let Some(&place) = abi_transport_zero_place.get(dst.0)
                        && !stack_by_value_places.contains(&place)
                        && let Some(access) = lookup_place_access(param_access_by_place, place)
                    {
                        let root = LicmPtrRoot::StructuralParam { place, access };
                        if is_multi_def(dst) {
                            mark_escaped(
                                root,
                                false,
                                escaped_locals,
                                escaped_incoming,
                                escaped_owned_params,
                                escaped_mutable_params,
                            );
                        } else {
                            origins.insert(dst, (root, 0));
                            if !param_root_vreg.iter().any(|&(p, _, _)| p == place) {
                                param_root_vreg.push((place, dst, Some(b_idx)));
                            }
                        }
                    }
                }
            }
        }
    }

    if !prop_edges.is_empty() && origins.len() > 0 {
        // Record initial seeds before sorting edges by source register for O(E log E) BFS.
        let worklist = &mut scratch.worklist;
        prop_edges.sort_unstable_by_key(|edge| edge.0.0);
        for &(src, _, _) in prop_edges.iter() {
            if origins.get(&src).is_some() && worklist.last().copied() != Some(src) {
                worklist.push(src);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let src = worklist[head];
            head += 1;
            let Some(&(root, off)) = origins.get(&src) else {
                continue;
            };
            let start = prop_edges.partition_point(|edge| edge.0.0 < src.0);
            for &(edge_src, dst, byte_offset) in &prop_edges[start..] {
                if edge_src != src {
                    break;
                }
                let propagated = if byte_offset == 0 {
                    Some((root, off))
                } else {
                    off.checked_add(byte_offset).map(|sum| (root, sum))
                };
                if let Some(orig) = propagated
                    && origins.get(&dst).is_none()
                {
                    origins.insert(dst, orig);
                    worklist.push(dst);
                }
            }
        }
    }

    for block in &function.blocks {
        for inst in &block.instructions {
            for (pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(root, _)) = origins.get(&op.virtual_register) else {
                    continue;
                };
                // A CopyI64 / AddressOffset is only non-escaping if its destination
                // stayed tracked in `origins` (not multi-def and no offset overflow).
                let safe_copy_or_offset = matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                ) && inst
                    .operands
                    .get(1)
                    .is_some_and(|d| origins.get(&d.virtual_register).is_some());
                let safe_use = (pos == 0
                    && (safe_copy_or_offset
                        || matches!(
                            inst.kind,
                            SelectedInstructionKind::CopyBytes
                                | SelectedInstructionKind::ZeroBytes
                                | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
                                | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
                                | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
                                | SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
                                | SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
                        )
                        || pointer_access(&inst.kind).is_some()))
                    || (pos == 1 && matches!(inst.kind, SelectedInstructionKind::CopyBytes))
                    || packed_op_spec(&inst.kind).is_some_and(|spec| pos <= spec.in_count);
                if !safe_use {
                    mark_escaped(
                        root,
                        false,
                        escaped_locals,
                        escaped_incoming,
                        escaped_owned_params,
                        escaped_mutable_params,
                    );
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if let Some(&(root, _)) = origins.get(&op.virtual_register) {
                mark_escaped(
                    root,
                    false,
                    escaped_locals,
                    escaped_incoming,
                    escaped_owned_params,
                    escaped_mutable_params,
                );
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                    && let Some(&(root, _)) = origins.get(&reg)
                {
                    mark_escaped(
                        root,
                        true,
                        escaped_locals,
                        escaped_incoming,
                        escaped_owned_params,
                        escaped_mutable_params,
                    );
                }
            });
        }
    }
}

struct LoopWriteSummary {
    has_any_write: bool,
    has_unknown_write: bool,
    has_unknown_ptr_write: bool,
    written_locals: SmallSet<LocalStorageSlotId>,
    written_incoming: SmallSet<(u32, u32)>,
    written_places: Vec<PlaceId>,
    written_descriptor_places: Vec<PlaceId>,
}

struct LoopWriteScratch {
    loop_inst_ids: StampSet,
    rostered_write_insts: StampSet,
}

impl LoopWriteScratch {
    fn new() -> Self {
        Self {
            loop_inst_ids: StampSet::new(),
            rostered_write_insts: StampSet::new(),
        }
    }

    fn clear(&mut self) {
        self.loop_inst_ids.clear();
        self.rostered_write_insts.clear();
    }
}

#[cfg(test)]
fn analyze_loop_writes(
    function: &SelectedFunction,
    ordered_loop_blocks: &[usize],
    loop_ptr_origins: &VregStampMap<(LicmPtrRoot, u32)>,
) -> LoopWriteSummary {
    let mut scratch = LoopWriteScratch::new();
    analyze_loop_writes_with_scratch(
        function,
        ordered_loop_blocks,
        loop_ptr_origins,
        &mut scratch,
        false,
    )
}

fn analyze_loop_writes_with_scratch(
    function: &SelectedFunction,
    ordered_loop_blocks: &[usize],
    loop_ptr_origins: &VregStampMap<(LicmPtrRoot, u32)>,
    scratch: &mut LoopWriteScratch,
    ignore_direct_internal_calls: bool,
) -> LoopWriteSummary {
    let mut summary = LoopWriteSummary {
        has_any_write: false,
        has_unknown_write: false,
        has_unknown_ptr_write: false,
        written_locals: SmallSet::new(),
        written_incoming: SmallSet::new(),
        written_places: Vec::new(),
        written_descriptor_places: Vec::new(),
    };
    let has_mem_accesses = !function.memory_accesses.is_empty();
    scratch.clear();
    let loop_inst_ids = &mut scratch.loop_inst_ids;
    let rostered_write_insts = &mut scratch.rostered_write_insts;
    if has_mem_accesses {
        for &b in ordered_loop_blocks {
            for inst in &function.blocks[b].instructions {
                loop_inst_ids.insert(inst.id.0);
            }
        }
        for access in &function.memory_accesses {
            if !loop_inst_ids.contains(access.instruction.0) {
                continue;
            }
            match access.role {
                SelectedMemoryAccessRole::WriteLocal { slot } => {
                    summary.has_any_write = true;
                    summary.written_locals.insert(slot);
                    push_unique_place(&mut summary.written_places, access.place);
                    push_unique_place(&mut summary.written_descriptor_places, access.place);
                    rostered_write_insts.insert(access.instruction.0);
                }
                SelectedMemoryAccessRole::WritePlace => {
                    summary.has_any_write = true;
                    push_unique_place(&mut summary.written_places, access.place);
                    push_unique_place(&mut summary.written_descriptor_places, access.place);
                    rostered_write_insts.insert(access.instruction.0);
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
                    rostered_write_insts.insert(access.instruction.0);
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
            }
        }
    }

    let record_ptr_write =
        |inst_id: SelectedInstructionId, ptr: VirtualRegisterId, summary: &mut LoopWriteSummary| {
            summary.has_any_write = true;
            match loop_ptr_origins.get(&ptr).copied() {
                Some((LicmPtrRoot::Local(s), _)) => {
                    summary.written_locals.insert(s);
                }
                Some((
                    LicmPtrRoot::Incoming {
                        parameter_index,
                        abi_stack_byte_offset,
                    },
                    _,
                )) => {
                    summary
                        .written_incoming
                        .insert((parameter_index, abi_stack_byte_offset));
                }
                Some((LicmPtrRoot::StructuralParam { place, .. }, _)) => {
                    push_unique_place(&mut summary.written_places, place);
                    push_unique_place(&mut summary.written_descriptor_places, place);
                }
                Some((LicmPtrRoot::ReadOnlyStatic { .. }, _)) => {}
                Some((LicmPtrRoot::External(_), _)) | None => {
                    if !rostered_write_insts.contains(inst_id.0) {
                        summary.has_unknown_ptr_write = true;
                    }
                }
            }
        };

    for &b in ordered_loop_blocks {
        for inst in &function.blocks[b].instructions {
            if let Some((slot, true, ..)) = direct_frame_access(&inst.kind) {
                summary.has_any_write = true;
                match slot {
                    FrameStorageSlotId::Local(s) => {
                        summary.written_locals.insert(s);
                    }
                    FrameStorageSlotId::Incoming {
                        parameter_index,
                        abi_stack_byte_offset,
                    } => {
                        summary
                            .written_incoming
                            .insert((parameter_index, abi_stack_byte_offset));
                    }
                    FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Outgoing(_) => {
                        summary.has_unknown_write = true;
                    }
                }
            } else if matches!(inst.kind, SelectedInstructionKind::CopyBytes) {
                summary.has_any_write = true;
                if let Some(dst) = inst.operands.get(1) {
                    record_ptr_write(inst.id, dst.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if matches!(
                inst.kind,
                SelectedInstructionKind::ZeroBytes
                    | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
                    | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
                    | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
                    | SelectedInstructionKind::StorePacked { .. }
                    | SelectedInstructionKind::StoreEncodedScalar
            ) || pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
            {
                summary.has_any_write = true;
                if let Some(dst) = inst.operands.first() {
                    record_ptr_write(inst.id, dst.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if let Some(spec) = packed_op_spec(&inst.kind) {
                summary.has_any_write = true;
                if let Some(dst) = inst.operands.get(spec.in_count) {
                    record_ptr_write(inst.id, dst.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if ignore_direct_internal_calls
                && inst.kind.call_target().is_some()
                && !matches!(
                    inst.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            {
                // Loop scalar promotion explicitly flushes and reloads promoted
                // fields around direct internal calls in the loop body.
                summary.has_any_write = true;
            } else {
                match unrostered_reach(inst) {
                    UnrosteredReach::Private => {}
                    UnrosteredReach::Store | UnrosteredReach::Unaccounted => {
                        summary.has_any_write = true;
                        summary.has_unknown_write = true;
                    }
                }
            }
        }
        let term = terminator_instruction(&function.blocks[b].terminator);
        let ignored_tail_call_exit = ignore_direct_internal_calls
            && matches!(
                function.blocks[b].terminator,
                SelectedTerminator::TailCall { .. }
            );
        if !ignored_tail_call_exit
            && (is_call_like_inst(&term.kind)
                || term.kind.is_call_or_barrier()
                || matches!(
                    term.kind.memory_effect(),
                    selected_instructions::MemoryEffect::CallOrBarrier
                        | selected_instructions::MemoryEffect::Write
                ))
        {
            summary.has_any_write = true;
            summary.has_unknown_write = true;
        }
        for succ in terminator_successors(&function.blocks[b].terminator) {
            for binding in &succ.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    } => {
                        summary.has_any_write = true;
                        summary.written_locals.insert(destination);
                        if let Some(place) = destination.structural_place() {
                            push_unique_place(&mut summary.written_places, place);
                            push_unique_place(&mut summary.written_descriptor_places, place);
                        }
                    }
                }
            }
            if succ
                .structural_case
                .as_ref()
                .is_some_and(|case| !case.cleanup_actions.is_empty())
            {
                summary.has_any_write = true;
                summary.has_unknown_write = true;
            }
        }
    }

    summary
}

#[inline]
fn bit_set(bits: &mut [u64], idx: usize) {
    bits[idx / 64] |= 1u64 << (idx % 64);
}

#[inline]
fn bit_clear(bits: &mut [u64], idx: usize) {
    bits[idx / 64] &= !(1u64 << (idx % 64));
}

#[inline]
fn bit_test(bits: &[u64], idx: usize) -> bool {
    (bits[idx / 64] & (1u64 << (idx % 64))) != 0
}

#[inline]
fn bit_count(bits: &[u64]) -> usize {
    bits.iter().map(|w| w.count_ones() as usize).sum()
}

fn lookup_block_pos(
    blocks: &selected_instructions::SelectedBlocks,
    blocks_sorted: bool,
    block_index_by_id: &StampMap<usize>,
    target: SelectedBlockId,
) -> Option<usize> {
    if !blocks_sorted {
        return block_index_by_id.get(target.0).copied();
    }
    let direct = target.0 as usize;
    if blocks.get(direct).is_some_and(|block| block.id == target) {
        return Some(direct);
    }
    let mut low = 0usize;
    let mut high = blocks.len();
    while low < high {
        let mid = low + (high - low) / 2;
        match blocks[mid].id.cmp(&target) {
            std::cmp::Ordering::Less => low = mid + 1,
            std::cmp::Ordering::Greater => high = mid,
            std::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

/// Computes the exact peak number of simultaneously live `class_vregs` virtual
/// registers across all instructions in `ordered` using flat dense bitsets.
/// Backward liveness is solved over `ordered` together with all blocks
/// reachable from loop exits so each exit edge carries only the registers
/// actually live along that exit path (never unioning disjoint exits).
fn compute_loop_peak_class_live(
    function: &SelectedFunction,
    _header: usize,
    in_loop: &[bool],
    ordered: &[usize],
    _doms: &Dominators,
    succs: &FlatBlockGraph,
    blocks_sorted: bool,
    block_index_by_id: &StampMap<usize>,
    class_vreg_ordinal: &StampMap<usize>,
    num_class_vregs: usize,
) -> usize {
    if num_class_vregs == 0 || ordered.is_empty() {
        return 0;
    }

    let num_blocks = function.blocks.len();
    let loop_count = ordered.len();
    let words = num_class_vregs.div_ceil(64);

    // Collect every outside-loop block reachable from loop exits, then solve
    // backward liveness over `active_blocks = ordered ++ exit_reachable`.
    let mut exit_seen = vec![false; num_blocks];
    let mut active_blocks: Vec<usize> = Vec::with_capacity(loop_count + 8);
    active_blocks.extend_from_slice(ordered);
    let mut worklist: Vec<usize> = Vec::new();
    for &b in ordered {
        for &s in succs.neighbors(b) {
            if !in_loop[s] && !exit_seen[s] {
                exit_seen[s] = true;
                active_blocks.push(s);
                worklist.push(s);
            }
        }
    }
    while let Some(u) = worklist.pop() {
        for &v in succs.neighbors(u) {
            if !in_loop[v] && !exit_seen[v] {
                exit_seen[v] = true;
                active_blocks.push(v);
                worklist.push(v);
            }
        }
    }

    let active_count = active_blocks.len();
    let mut block_to_local = vec![usize::MAX; num_blocks];
    for (loc, &b) in active_blocks.iter().enumerate() {
        block_to_local[b] = loc;
    }

    let table_words = active_count * words;
    let mut block_params = vec![0u64; table_words];
    for r in &function.virtual_registers {
        if let Some(&ord) = class_vreg_ordinal.get(r.id.0)
            && let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin
            && let Some(b_idx) =
                lookup_block_pos(&function.blocks, blocks_sorted, block_index_by_id, block)
            && block_to_local[b_idx] != usize::MAX
        {
            let loc = block_to_local[b_idx];
            bit_set(&mut block_params[loc * words..(loc + 1) * words], ord);
        }
    }

    let mut use_sets = vec![0u64; table_words];
    let mut def_sets = vec![0u64; table_words];
    let mut edge_out_uses = vec![0u64; table_words];

    for (loc, &b) in active_blocks.iter().enumerate() {
        let block = &function.blocks[b];
        let range = loc * words..(loc + 1) * words;
        def_sets[range.clone()].copy_from_slice(&block_params[range.clone()]);
        let def_row = &mut def_sets[range.clone()];
        let use_row = &mut use_sets[range.clone()];
        let edge_row = &mut edge_out_uses[range];
        for inst in &block.instructions {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = class_vreg_ordinal.get(op.virtual_register.0)
                    && !bit_test(def_row, ord)
                {
                    bit_set(use_row, ord);
                }
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) && let Some(&ord) = class_vreg_ordinal.get(op.virtual_register.0)
                {
                    bit_set(def_row, ord);
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def)
                && let Some(&ord) = class_vreg_ordinal.get(op.virtual_register.0)
                && !bit_test(def_row, ord)
            {
                bit_set(use_row, ord);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(
                    role,
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                ) && let Some(&ord) = class_vreg_ordinal.get(reg.0)
                {
                    bit_set(edge_row, ord);
                    if !bit_test(def_row, ord) {
                        bit_set(use_row, ord);
                    }
                }
            });
        }
    }

    let mut live_in = vec![0u64; table_words];
    let mut live_out = vec![0u64; table_words];
    solve_loop_pressure_liveness_worklist(
        active_count,
        words,
        &active_blocks,
        &block_to_local,
        succs,
        &block_params,
        &edge_out_uses,
        &use_sets,
        &def_sets,
        &mut live_in,
        &mut live_out,
    );

    let mut peak = 0usize;
    let mut live = vec![0u64; words];
    for (loc, &b) in ordered.iter().enumerate() {
        let block = &function.blocks[b];
        live.copy_from_slice(&live_out[loc * words..(loc + 1) * words]);
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def)
                && let Some(&ord) = class_vreg_ordinal.get(op.virtual_register.0)
            {
                bit_set(&mut live, ord);
            }
        }
        peak = peak.max(bit_count(&live));
        for inst in block.instructions.iter().rev() {
            for op in &inst.operands {
                if matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = class_vreg_ordinal.get(op.virtual_register.0)
                {
                    bit_set(&mut live, ord);
                }
            }
            peak = peak.max(bit_count(&live));
            for op in &inst.operands {
                if matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = class_vreg_ordinal.get(op.virtual_register.0)
                {
                    bit_clear(&mut live, ord);
                }
            }
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(&ord) = class_vreg_ordinal.get(op.virtual_register.0)
                {
                    bit_set(&mut live, ord);
                }
            }
            peak = peak.max(bit_count(&live));
        }
    }
    peak
}

/// O(B)-space Euler-tour dominator tree (`dom_tin[b] == 0` for unreachable blocks).
struct Dominators {
    dom_tin: Vec<u32>,
    dom_tout: Vec<u32>,
}

impl Dominators {
    #[inline]
    fn is_reachable(&self, block: usize) -> bool {
        self.dom_tin.get(block).copied().unwrap_or(0) != 0
    }

    #[inline]
    fn dominates(&self, a: usize, b: usize) -> bool {
        if a >= self.dom_tin.len() || b >= self.dom_tin.len() {
            return false;
        }
        let a_in = self.dom_tin[a];
        let b_in = self.dom_tin[b];
        a_in != 0 && b_in != 0 && a_in <= b_in && self.dom_tout[b] <= self.dom_tout[a]
    }
}

/// Flat CSR adjacency lists for CFG blocks (2 Vecs instead of `num_blocks` heap Vecs).
struct FlatBlockGraph {
    offsets: Vec<usize>,
    targets: Vec<usize>,
}

impl FlatBlockGraph {
    #[inline]
    fn neighbors(&self, block: usize) -> &[usize] {
        let start = self.offsets[block];
        let end = self.offsets[block + 1];
        &self.targets[start..end]
    }
}

/// Computes O(B)-space Cooper-Harvey-Kennedy immediate dominators and Euler-tour
/// `(dom_tin, dom_tout)` intervals, returning `None` immediately when DFS reverse
/// postorder proves the reachable CFG is acyclic (no backedge `u -> v` with
/// `rpo_pos[v] <= rpo_pos[u]`).
fn compute_dominators_if_cyclic(
    num_blocks: usize,
    entry_idx: usize,
    preds: &FlatBlockGraph,
    succs: &FlatBlockGraph,
) -> Option<Dominators> {
    if num_blocks == 0 || entry_idx >= num_blocks {
        return None;
    }

    // Reverse postorder from entry_idx for fast convergence and DAG check.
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
        for &v in succs.neighbors(u) {
            if !visited[v] {
                stack.push((v, false));
            }
        }
    }
    rpo.reverse();

    let mut rpo_pos = vec![usize::MAX; num_blocks];
    for (pos, &block) in rpo.iter().enumerate() {
        rpo_pos[block] = pos;
    }
    let has_backedge = rpo.iter().any(|&u| {
        let u_pos = rpo_pos[u];
        succs
            .neighbors(u)
            .iter()
            .any(|&v| visited[v] && rpo_pos[v] <= u_pos)
    });
    if !has_backedge {
        return None;
    }

    if rpo.len() <= 1 {
        let mut dom_tin = vec![0u32; num_blocks];
        let mut dom_tout = vec![0u32; num_blocks];
        dom_tin[entry_idx] = 1;
        dom_tout[entry_idx] = 1;
        return Some(Dominators { dom_tin, dom_tout });
    }

    // Cooper-Harvey-Kennedy iterative immediate dominators in O(B) space.
    let mut idom = vec![usize::MAX; num_blocks];
    idom[entry_idx] = entry_idx;
    let intersect = |mut a: usize, mut b: usize, idom: &[usize]| -> usize {
        while a != b {
            while rpo_pos[a] > rpo_pos[b] {
                a = idom[a];
            }
            while rpo_pos[b] > rpo_pos[a] {
                b = idom[b];
            }
        }
        a
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo.iter().skip(1) {
            let mut new_idom = usize::MAX;
            for &p in preds.neighbors(b) {
                if idom[p] != usize::MAX {
                    new_idom = if new_idom == usize::MAX {
                        p
                    } else {
                        intersect(p, new_idom, &idom)
                    };
                }
            }
            if new_idom != usize::MAX && idom[b] != new_idom {
                idom[b] = new_idom;
                changed = true;
            }
        }
    }

    // Flat CSR dominator-tree children + iterative Euler tour for O(1) dominance queries.
    let mut child_counts = vec![0u32; num_blocks];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_idx && dom != usize::MAX {
            child_counts[dom] += 1;
        }
    }
    let mut child_offsets = vec![0u32; num_blocks + 1];
    for block_index in 0..num_blocks {
        child_offsets[block_index + 1] = child_offsets[block_index] + child_counts[block_index];
    }
    child_counts.copy_from_slice(&child_offsets[..num_blocks]);
    let mut child_targets = vec![0usize; child_offsets[num_blocks] as usize];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_idx && dom != usize::MAX {
            let write_pos = child_counts[dom] as usize;
            child_targets[write_pos] = block_index;
            child_counts[dom] += 1;
        }
    }

    let mut dom_tin = vec![0u32; num_blocks];
    let mut dom_tout = vec![0u32; num_blocks];
    let mut timer = 0u32;
    let mut euler_stack: Vec<(usize, usize)> = Vec::with_capacity(num_blocks.min(64));
    euler_stack.push((entry_idx, 0));
    while let Some((node, next_child)) = euler_stack.pop() {
        if next_child == 0 {
            timer += 1;
            dom_tin[node] = timer;
        }
        let child_start = child_offsets[node] as usize;
        let child_end = child_offsets[node + 1] as usize;
        if child_start + next_child < child_end {
            euler_stack.push((node, next_child + 1));
            euler_stack.push((child_targets[child_start + next_child], 0));
        } else {
            dom_tout[node] = timer;
        }
    }
    Some(Dominators { dom_tin, dom_tout })
}

#[inline]
fn dominates(doms: &Dominators, a: usize, b: usize) -> bool {
    doms.dominates(a, b)
}

/// A shift at the start of a header can move across its unconditional
/// incoming jump when the jump ignores the clobbered flags and a compare
/// replaces all of them before the first use. Never move an implicit def.
fn movable_header_shift(
    instructions: &[SelectedInstruction],
    jump: &SelectedInstruction,
) -> Option<SelectedInstructionId> {
    let (shift, following) = instructions.split_first()?;
    if !if_convert::is_unconditionally_total_imm_shift(&shift.kind)
        || shift.clobbers.is_empty()
        || !matches!(jump.kind, SelectedInstructionKind::Jump)
    {
        return None;
    }
    let reads_flags = |instruction: &SelectedInstruction| {
        instruction
            .implicit_uses
            .iter()
            .any(|unit| shift.clobbers.contains(unit))
    };
    if reads_flags(jump) {
        return None;
    }
    for instruction in following {
        if reads_flags(instruction) {
            return None;
        }
        if matches!(
            instruction.kind,
            SelectedInstructionKind::CompareI64
                | SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate { .. }
        ) && shift
            .clobbers
            .iter()
            .all(|unit| instruction.implicit_defs.contains(unit))
        {
            return Some(shift.id);
        }
    }
    None
}

#[cfg(test)]
pub(super) fn hoist_loop_invariants(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    vec128_class: RegisterClassId,
    slot_size_of: impl Fn(LocalStorageSlotId) -> usize,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    hoist_with_machine(
        &FunctionMachineContext::baseline(function, environment),
        function,
        environment,
        vec128_class,
        slot_size_of,
        is_multi_def,
    )
}

/// Stage 06 Loop-Invariant Code Motion (LICM):
/// Hoists pure, non-trapping constant materializations, bit-transfers
/// (`MaterializeI64`, `BitsToFloat32/64`, `PackedMaterializeZero`, `FrameAddress`,
/// `AddressOffset`), and loop-invariant 4-, 8-, 16-, 32- and 64-byte vector
/// loads from provably immutable or non-aliased storage out of call-free
/// natural loops into their unique `Jump` preheader, with CSE and a
/// target-aware vector register pressure cap.
/// Preserves `blocks_and_calls_unchanged` and exact `provenance` accounting.
#[derive(Clone, Copy, PartialEq, Eq)]
enum HoistOutcome {
    Acyclic,
    Unchanged,
    Changed,
}

pub(super) fn hoist_with_machine(
    machine: &FunctionMachineContext,
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    vec128_class: RegisterClassId,
    slot_size_of: impl Fn(LocalStorageSlotId) -> usize,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    let outcome = hoist_invariants_outcome(
        function,
        environment,
        vec128_class,
        &slot_size_of,
        &is_multi_def,
        Motion::Full,
        machine,
    );
    if outcome == HoistOutcome::Acyclic {
        return false;
    }
    let hoisted = outcome == HoistOutcome::Changed;
    let promoted = loop_scalar_promotion::promote_loop_scalar_fields(
        function,
        usize::from(machine.gpr_capacity()),
        environment,
        &slot_size_of,
        &is_multi_def,
    );
    hoisted || promoted
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Motion {
    Full,
    ScalarBits,
}

/// Baseline scalar normalization may move total shifts and extensions.
/// Keep load motion and packed transformations in the opt-in pass.
pub(super) fn hoist_scalar_bits(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    if function.blocks.len() < 2
        || !function.blocks.iter().any(|block| {
            block.instructions.first().is_some_and(|instruction| {
                if_convert::is_unconditionally_total_imm_shift(&instruction.kind)
            })
        })
    {
        return false;
    }
    let Some(vector_class) = environment
        .selected_keys()
        .packed_add_i16x8_reg
        .and_then(|key| environment.constraint(key))
        .and_then(|row| row.operands.get(2))
        .map(|operand| operand.class)
    else {
        return false;
    };
    hoist_invariants(
        function,
        environment,
        vector_class,
        |_| 0,
        is_multi_def,
        Motion::ScalarBits,
        &FunctionMachineContext::baseline(function, environment),
    )
}

fn hoist_invariants(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    vec128_class: RegisterClassId,
    slot_size_of: impl Fn(LocalStorageSlotId) -> usize,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    motion: Motion,
    machine: &FunctionMachineContext,
) -> bool {
    hoist_invariants_outcome(
        function,
        environment,
        vec128_class,
        slot_size_of,
        is_multi_def,
        motion,
        machine,
    ) == HoistOutcome::Changed
}

fn hoist_invariants_outcome(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    vec128_class: RegisterClassId,
    slot_size_of: impl Fn(LocalStorageSlotId) -> usize,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    motion: Motion,
    machine: &FunctionMachineContext,
) -> HoistOutcome {
    let num_blocks = function.blocks.len();
    if num_blocks < 2 {
        return HoistOutcome::Acyclic;
    }

    let blocks_sorted = function.blocks.iter().is_sorted_by_key(|block| block.id);
    let mut block_index_by_id: StampMap<usize> = if blocks_sorted {
        StampMap::new()
    } else {
        StampMap::with_capacity(num_blocks)
    };
    if !blocks_sorted {
        for (block_index, block) in function.blocks.iter().enumerate() {
            block_index_by_id.insert(block.id.0, block_index);
        }
    }
    let Some(entry_idx) = lookup_block_pos(
        &function.blocks,
        blocks_sorted,
        &block_index_by_id,
        function.entry_block,
    ) else {
        return HoistOutcome::Acyclic;
    };

    // Build flat CSR successor and predecessor graphs (4 Vecs total).
    let mut succ_offsets = Vec::with_capacity(num_blocks + 1);
    let mut succ_targets = Vec::with_capacity(num_blocks * 2);
    let mut pred_counts = vec![0usize; num_blocks];
    for block in &function.blocks {
        succ_offsets.push(succ_targets.len());
        for succ in terminator_successors(&block.terminator) {
            if let Some(v) = lookup_block_pos(
                &function.blocks,
                blocks_sorted,
                &block_index_by_id,
                succ.block,
            ) {
                succ_targets.push(v);
                pred_counts[v] += 1;
            }
        }
    }
    succ_offsets.push(succ_targets.len());
    let mut pred_offsets = Vec::with_capacity(num_blocks + 1);
    let mut total_preds = 0usize;
    for &count in &pred_counts {
        pred_offsets.push(total_preds);
        total_preds += count;
    }
    pred_offsets.push(total_preds);
    let mut pred_sources = vec![0usize; total_preds];
    pred_counts.copy_from_slice(&pred_offsets[..num_blocks]);
    for u in 0..num_blocks {
        for &v in &succ_targets[succ_offsets[u]..succ_offsets[u + 1]] {
            let slot = pred_counts[v];
            pred_sources[slot] = u;
            pred_counts[v] = slot + 1;
        }
    }
    let succs = FlatBlockGraph {
        offsets: succ_offsets,
        targets: succ_targets,
    };
    let preds = FlatBlockGraph {
        offsets: pred_offsets,
        targets: pred_sources,
    };

    let Some(doms) = compute_dominators_if_cyclic(num_blocks, entry_idx, &preds, &succs) else {
        return HoistOutcome::Acyclic;
    };

    // Collect natural loops keyed by header block index, ordered innermost-first.
    let mut loops_by_header: Vec<(usize, Vec<bool>, Vec<usize>)> = Vec::new();
    let mut worklist: Vec<usize> = Vec::new();
    let mut in_loop_mark: Vec<u32> = vec![0u32; num_blocks];
    let mut in_loop_epoch: u32 = 0;
    for h in 0..num_blocks {
        if !doms.is_reachable(h) {
            continue;
        }
        worklist.clear();
        for &p in preds.neighbors(h) {
            if dominates(&doms, h, p) {
                worklist.push(p);
            }
        }
        if worklist.is_empty() {
            continue;
        }
        in_loop_epoch = in_loop_epoch.wrapping_add(1);
        if in_loop_epoch == 0 {
            in_loop_mark.fill(0);
            in_loop_epoch = 1;
        }
        in_loop_mark[h] = in_loop_epoch;
        let mut ordered = vec![h];
        while let Some(u) = worklist.pop() {
            if in_loop_mark[u] != in_loop_epoch {
                in_loop_mark[u] = in_loop_epoch;
                ordered.push(u);
                for &p in preds.neighbors(u) {
                    if in_loop_mark[p] != in_loop_epoch {
                        worklist.push(p);
                    }
                }
            }
        }
        if !ordered.is_sorted() {
            ordered.sort_unstable();
        }
        let mut in_loop = vec![false; num_blocks];
        for &u in &ordered {
            in_loop[u] = true;
        }
        loops_by_header.push((h, in_loop, ordered));
    }
    if loops_by_header.is_empty() {
        return HoistOutcome::Acyclic;
    }
    if !loops_by_header.is_sorted_by_key(|(h, _, ordered)| (ordered.len(), *h)) {
        loops_by_header.sort_by_key(|(h, _, ordered)| (ordered.len(), *h));
    }

    // Track single-def virtual registers across the entire function.
    let mut def_counts: StampMap<usize> = StampMap::with_capacity(function.virtual_registers.len());
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            *def_counts.get_or_insert_with(reg.id.0, || 0) += 1;
        }
    }
    let mut term_used_vregs = StampSet::new();
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            term_used_vregs.insert(register.0);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            term_used_vregs.insert(register.0);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = super::strength_reduce::spill_register_of_memory_access(access.role)
        {
            term_used_vregs.insert(register.0);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    *def_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            term_used_vregs.insert(op.virtual_register.0);
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                *def_counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    *def_counts.get_or_insert_with(register.0, || 0) += 1;
                } else if matches!(role, EdgeRegister::Structural) {
                    term_used_vregs.insert(register.0);
                }
            });
        }
    }
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut reg_class_map: StampMap<RegisterClassId> =
        StampMap::with_capacity(function.virtual_registers.len());
    let gpr64_class = environment
        .constraint(environment.selected_keys().copy_i64)
        .and_then(|row| row.operands.first().map(|o| o.class));
    // XMM, YMM and ZMM views overlap. Count all live packed values against
    // the same budget, including wider temporaries that cannot move.
    let keys = environment.selected_keys();
    let load_class = |key: Option<RegisterConstraintKey>| {
        environment
            .constraint(key?)?
            .operands
            .get(1)
            .map(|operand| operand.class)
    };
    let vector_classes = [
        Some(vec128_class),
        load_class(keys.packed_load_256),
        load_class(keys.packed_load_512),
    ];
    let mut vec_vregs: StampMap<usize> = StampMap::new();
    let mut num_vec_vregs = 0usize;
    let mut gpr_vregs: StampMap<usize> = StampMap::new();
    let mut num_gpr_vregs = 0usize;
    let mut param_block_list: Vec<(VirtualRegisterId, usize)> = Vec::new();
    let mut param_block_map: StampMap<usize> = StampMap::new();
    for r in &function.virtual_registers {
        reg_class_map.insert(r.id.0, r.class);
        if vector_classes.contains(&Some(r.class)) && !vec_vregs.contains_key(r.id.0) {
            vec_vregs.insert(r.id.0, num_vec_vregs);
            num_vec_vregs += 1;
        }
        if gpr64_class == Some(r.class) && !gpr_vregs.contains_key(r.id.0) {
            gpr_vregs.insert(r.id.0, num_gpr_vregs);
            num_gpr_vregs += 1;
        }
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin
            && let Some(b_idx) =
                lookup_block_pos(&function.blocks, blocks_sorted, &block_index_by_id, block)
        {
            param_block_list.push((r.id, b_idx));
            param_block_map.insert(r.id.0, b_idx);
        }
    }

    // Stage 07 assigns every edge-transfer argument/parameter and every tied pair
    // into one `SameHomeComponent` and rejects if any two members interfere.
    // Never hoist an instruction whose defined register belongs to a
    // `SameHomeComponent`, because hoisting extends its live range across the
    // loop and can make it overlap its target block parameter or tied partner.
    let mut protected_same_home_vregs = StampSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if let Some(tied_op) = op.tied_to {
                    protected_same_home_vregs.insert(op.virtual_register.0);
                    if let Some(used_op) = inst.operand(tied_op) {
                        protected_same_home_vregs.insert(used_op.virtual_register.0);
                    }
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(
                    role,
                    EdgeRegister::Argument
                        | EdgeRegister::Parameter
                        | EdgeRegister::Case
                        | EdgeRegister::CaseParameter
                ) {
                    protected_same_home_vregs.insert(register.0);
                }
            });
        }
    }

    // Memory reads carrying obligation evidence must not be dropped or speculatively hoisted.
    let mut obligation_read_insts = StampSet::new();
    for access in &function.memory_accesses {
        if is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction.0);
        }
    }

    let view_places = collect_borrowed_view_places(function);
    let ptr_info = build_pointer_origins(function, &is_multi_def);
    // A guard inside the loop cannot justify executing a ZMM load in its preheader.
    let eligible_short = if num_vec_vregs != 0
        && function.blocks.iter().any(|block| {
            machine
                .x86_features_at_block(block.id)
                .contains(X86TargetFeature::Avx512vl)
        }) {
        evex_vl_eligible_registers(function, |block| machine.x86_features_at_block(block))
    } else {
        Vec::new()
    };
    let allocatable_gprs = usize::from(machine.gpr_capacity());

    enum EphemeralVecTransferUses {
        Inline([VirtualRegisterId; 2], u8),
        Overflow(Vec<VirtualRegisterId>),
    }

    impl EphemeralVecTransferUses {
        fn from_operands(operands: &[SelectedOperand]) -> Self {
            let mut inline = [VirtualRegisterId(0); 2];
            let mut len = 0usize;
            let mut overflow: Option<Vec<VirtualRegisterId>> = None;
            for op in operands {
                if op.access != RegisterOperandAccess::Use {
                    continue;
                }
                if let Some(vec) = overflow.as_mut() {
                    vec.push(op.virtual_register);
                } else if len < 2 {
                    inline[len] = op.virtual_register;
                    len += 1;
                } else {
                    let mut vec = Vec::with_capacity(4);
                    vec.extend_from_slice(&inline);
                    vec.push(op.virtual_register);
                    overflow = Some(vec);
                }
            }
            match overflow {
                Some(vec) => Self::Overflow(vec),
                None => Self::Inline(inline, len as u8),
            }
        }

        #[inline]
        fn as_slice(&self) -> &[VirtualRegisterId] {
            match self {
                Self::Inline(arr, len) => &arr[..usize::from(*len)],
                Self::Overflow(vec) => vec.as_slice(),
            }
        }

        #[inline]
        fn clone_uses(&self) -> Self {
            match self {
                Self::Inline(arr, len) => Self::Inline(*arr, *len),
                Self::Overflow(vec) => Self::Overflow(vec.clone()),
            }
        }
    }

    enum EphemeralVecConsumer {
        VecLoad {
            cse_key: PackedLoadKey,
        },
        VecTransfer {
            other_uses: EphemeralVecTransferUses,
        },
    }

    let mut total_changed = false;
    let mut write_scratch = LoopWriteScratch::new();
    let mut loop_defs: StampMap<()> = StampMap::new();
    let mut invariant_header_params: StampMap<VirtualRegisterId> = StampMap::new();
    let mut invariant_header_param_list: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut invariant_param_candidates: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut cse_remap: StampMap<VirtualRegisterId> = StampMap::new();
    let mut hoisted_mem_insts = StampSet::new();
    let mut deleted_mem_insts = StampSet::new();
    let mut non_ephemeral_gprs = StampSet::new();
    let mut ephemeral_vec_consumers: StampMap<Vec<EphemeralVecConsumer>> = StampMap::new();

    for (header, in_loop, ordered_blocks) in loops_by_header {
        // Require a unique non-loop predecessor `preheader` that unconditionally jumps to `header`.
        let mut outside_pred = None;
        let mut outside_count = 0usize;
        for &p in preds.neighbors(header) {
            if !in_loop[p] {
                outside_pred = Some(p);
                outside_count += 1;
                if outside_count > 1 {
                    break;
                }
            }
        }
        if outside_count != 1 {
            continue;
        }
        let preheader = outside_pred.expect("checked count == 1 above");
        if succs.neighbors(preheader).len() != 1
            || !matches!(
                function.blocks[preheader].terminator,
                SelectedTerminator::Jump { .. }
            )
            || (has_settlements && settled_blocks.contains(function.blocks[preheader].id.0))
        {
            continue;
        }

        // Skip loops containing calls (including Invoke/OperationInvoke terminators) so
        // hoisting does not extend live ranges or hoist across call boundaries.
        let has_call = ordered_blocks.iter().any(|&b| {
            block_instructions(&function.blocks[b]).any(|inst| is_call_like_inst(&inst.kind))
        });
        if has_call {
            continue;
        }

        // Collect all vregs defined inside `in_loop` (including terminator outputs).
        loop_defs.clear();
        for &b in &ordered_blocks {
            for inst in block_instructions(&function.blocks[b]) {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        loop_defs.insert(op.virtual_register.0, ());
                    }
                }
            }
        }
        for &(vreg, b) in &param_block_list {
            if in_loop[b] {
                loop_defs.insert(vreg.0, ());
            }
        }

        // Detect pass-through loop-invariant header BlockParameters: bound to `outside`
        // from `preheader` and passed back to themselves on every backedge.
        let header_id = function.blocks[header].id;
        invariant_header_params.clear();
        invariant_header_param_list.clear();
        if let SelectedTerminator::Jump { successor, .. } = &function.blocks[preheader].terminator {
            invariant_param_candidates.clear();
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                    && !loop_defs.contains_key(argument.0)
                    && !is_multi_def(argument)
                    && param_block_map.get(parameter.0).copied() == Some(header)
                {
                    invariant_param_candidates.push((parameter, argument));
                }
            }
            if !invariant_param_candidates.is_empty() {
                let mut has_back_pred = false;
                for &p in preds.neighbors(header) {
                    if in_loop[p] {
                        has_back_pred = true;
                        break;
                    }
                }
                for &(param, outside) in &invariant_param_candidates {
                    let all_self = has_back_pred
                        && preds
                            .neighbors(header)
                            .iter()
                            .copied()
                            .filter(|&p| in_loop[p])
                            .all(|bp| {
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
                        invariant_header_params.insert(param.0, outside);
                        invariant_header_param_list.push((param, outside));
                    }
                }
            }
        }

        // Build loop-local pointer origin map only when at least one pass-through
        // header param actually maps to a known pointer origin; otherwise borrow
        // the function-wide map directly without cloning or scanning the loop.
        let owned_loop_ptr_origins;
        let has_invariant_ptr_origin = invariant_header_param_list
            .iter()
            .any(|&(_, outside)| ptr_info.origins.get(&outside).is_some());
        let loop_ptr_origins: &VregStampMap<(LicmPtrRoot, u32)> = if !has_invariant_ptr_origin {
            &ptr_info.origins
        } else {
            let mut map = ptr_info.origins.clone();
            for &(param, outside) in &invariant_header_param_list {
                if let Some(&orig) = ptr_info.origins.get(&outside) {
                    map.insert(param, orig);
                }
            }
            let prev = map.len();
            let mut loop_ptr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, Option<u32>)> =
                Vec::new();
            for &b in &ordered_blocks {
                for inst in &function.blocks[b].instructions {
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Loop pointer-origin propagation tracks only CopyI64 and AddressOffset.
                    match inst.kind {
                        SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                            let dst = inst.operands[1].virtual_register;
                            if !is_multi_def(dst) {
                                let src = inst.operands[0].virtual_register;
                                if let Some(&orig) = map.get(&src) {
                                    map.insert(dst, orig);
                                }
                                loop_ptr_edges.push((src, dst, None));
                            }
                        }
                        SelectedInstructionKind::AddressOffset { byte_offset }
                            if inst.operands.len() == 2 =>
                        {
                            let dst = inst.operands[1].virtual_register;
                            if !is_multi_def(dst) {
                                let src = inst.operands[0].virtual_register;
                                if let Some(&(root, off)) = map.get(&src)
                                    && let Some(sum) = off.checked_add(byte_offset)
                                {
                                    map.insert(dst, (root, sum));
                                }
                                loop_ptr_edges.push((src, dst, Some(byte_offset)));
                            }
                        }
                        _ => {}
                    }
                }
            }
            if map.len() != prev {
                for _ in 1..3 {
                    let round_prev = map.len();
                    for &(src, dst, maybe_offset) in &loop_ptr_edges {
                        match maybe_offset {
                            None => {
                                if let Some(&orig) = map.get(&src) {
                                    map.insert(dst, orig);
                                }
                            }
                            Some(byte_offset) => {
                                if let Some(&(root, off)) = map.get(&src)
                                    && let Some(sum) = off.checked_add(byte_offset)
                                {
                                    map.insert(dst, (root, sum));
                                }
                            }
                        }
                    }
                    if map.len() == round_prev {
                        break;
                    }
                }
            }
            owned_loop_ptr_origins = map;
            &owned_loop_ptr_origins
        };

        let write_summary = analyze_loop_writes_with_scratch(
            function,
            &ordered_blocks,
            loop_ptr_origins,
            &mut write_scratch,
            false,
        );
        let peak_live_vecs = compute_loop_peak_class_live(
            function,
            header,
            &in_loop,
            &ordered_blocks,
            &doms,
            &succs,
            blocks_sorted,
            &block_index_by_id,
            &vec_vregs,
            num_vec_vregs,
        );
        let peak_live_gprs = compute_loop_peak_class_live(
            function,
            header,
            &in_loop,
            &ordered_blocks,
            &doms,
            &succs,
            blocks_sorted,
            &block_index_by_id,
            &gpr_vregs,
            num_gpr_vregs,
        );
        let destination = function.blocks[preheader].id;
        let features = machine.x86_features_at_block(destination);
        let instructions = ordered_blocks.iter().flat_map(|&index| {
            let block = &function.blocks[index];
            block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
        });
        let bank = LoopVectorBank::for_loop(
            features,
            instructions,
            &vector_classes[..2],
            vector_classes[2],
            &eligible_short,
        );
        let allocatable_vecs = usize::from(machine.vector_bank_capacity(destination, bank));
        let vec_headroom = allocatable_vecs
            .saturating_sub(VEC_PRESSURE_RESERVE)
            .saturating_sub(peak_live_vecs)
            .min(MAX_HOISTED_VEC_LOADS_PER_LOOP);
        let gpr_pressure_budget = allocatable_gprs
            .saturating_sub(gpr_pressure_reserve(allocatable_gprs))
            .saturating_sub(peak_live_gprs);
        let expensive_gpr_pressure_budget = allocatable_gprs
            .saturating_sub(if allocatable_gprs >= 24 {
                4
            } else {
                gpr_pressure_reserve(allocatable_gprs)
            })
            .saturating_sub(peak_live_gprs);
        let gpr_headroom = expensive_gpr_pressure_budget.min(if allocatable_gprs >= 24 {
            MAX_HOISTED_SCALAR_LOADS_AARCH64
        } else {
            MAX_HOISTED_SCALAR_LOADS_X86_64
        });

        let mut hoisted_scalar_count = 0usize;
        let mut hoisted_gpr_count = 0usize;
        let mut hoisted_vec_load_count = 0usize;
        let mut hoisted_scalar_load_count = 0usize;
        let mut hoisted_address_offsets: SmallMap<(VirtualRegisterId, u32), VirtualRegisterId> =
            SmallMap::new();
        let mut hoisted_constants: SmallMap<u64, VirtualRegisterId> = SmallMap::new();
        let mut hoisted_vec_loads: SmallMap<PackedLoadKey, VirtualRegisterId> = SmallMap::new();
        let mut hoisted_scalar_loads: SmallMap<(LicmPtrRoot, u32, u32), VirtualRegisterId> =
            SmallMap::new();
        cse_remap.clear();
        let mut any_cse_remap = false;
        hoisted_mem_insts.clear();
        let mut any_hoisted_mem = false;
        deleted_mem_insts.clear();
        let mut any_deleted_mem = false;

        // Precompute ephemeral GPR producers whose only uses are hoistable vector
        // consumers (invariant `PackedLoad*` or GPR->vector transfers) inside this
        // loop. Hoisting such a producer into the preheader adds zero live GPRs
        // inside the loop because it dies immediately at its preheader consumer.
        // Only uses inside this loop can populate the consumer table.
        // Check for a candidate before visiting every use outside the loop.
        non_ephemeral_gprs.clear();
        ephemeral_vec_consumers.clear();
        if vec_headroom > 0
            && ordered_blocks.iter().any(|&index| {
                function.blocks[index]
                    .instructions
                    .iter()
                    .any(|instruction| {
                        packed_vec_load_info(&instruction.kind, features).is_some()
                            || is_vector_transfer(&instruction.kind, features)
                    })
            })
        {
            for (b_idx, block) in function.blocks.iter().enumerate() {
                let block_in_loop = in_loop[b_idx];
                let can_transfer_to_term = block_in_loop
                    && can_transfer_block_provenance_to_terminator(&block.terminator)
                    && terminator_instruction(&block.terminator)
                        .provenance
                        .work_settles_only_claimed_sites();
                let last_barrier_idx = block
                    .instructions
                    .iter()
                    .rposition(inst_blocks_provenance_transfer_to_terminator);
                for (inst_idx, inst) in block.instructions.iter().enumerate() {
                    if !block_in_loop {
                        for op in &inst.operands {
                            if !matches!(op.access, RegisterOperandAccess::Def)
                                && gpr_vregs.contains_key(op.virtual_register.0)
                            {
                                non_ephemeral_gprs.insert(op.virtual_register.0);
                            }
                        }
                        continue;
                    }
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_to_term
                            && inst.provenance.edges.is_empty()
                            && !inst.provenance.has_any_obligations()
                            && inst.provenance.work_settles_only_claimed_sites()
                            && last_barrier_idx.is_none_or(|barrier| barrier <= inst_idx));
                    let consumer_meta_ok = prov_ok
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.clobbers.is_empty()
                        && inst.operands.iter().all(|o| {
                            o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber
                        })
                        && inst
                            .operands
                            .iter()
                            .any(|o| o.access == RegisterOperandAccess::Def)
                        && inst.operands.iter().all(|o| match o.access {
                            RegisterOperandAccess::Def => {
                                !is_multi_def(o.virtual_register)
                                    && !protected_same_home_vregs.contains(o.virtual_register.0)
                                    && def_counts.get(o.virtual_register.0).copied() == Some(1)
                            }
                            RegisterOperandAccess::Use => true,
                            RegisterOperandAccess::UseDef => false,
                        });
                    if consumer_meta_ok
                        && !obligation_read_insts.contains(inst.id.0)
                        && let Some((byte_offset, load_width)) =
                            packed_vec_load_info(&inst.kind, features)
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        let safe_key = match loop_ptr_origins.get(&ptr_vreg).copied() {
                            Some((root @ LicmPtrRoot::ReadOnlyStatic { .. }, base_off)) => {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            _ if write_summary.has_unknown_write => None,
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::SharedBorrow,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::Owned,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !ptr_info.escaped_owned_params.contains(&place)
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((root @ LicmPtrRoot::Local(slot), base_off))
                                if !ptr_info.escaped_locals.contains(&slot)
                                    && !write_summary.written_locals.contains(&slot) =>
                            {
                                let slot_size = slot_size_of(slot);
                                base_off
                                    .checked_add(byte_offset)
                                    .filter(|t| {
                                        (*t as usize)
                                            .checked_add(load_width as usize)
                                            .is_some_and(|end| end <= slot_size)
                                    })
                                    .map(|t| (root, t))
                            }
                            _ => None,
                        };
                        if let Some((root, total_off)) = safe_key {
                            if gpr_vregs.contains_key(ptr_vreg.0) {
                                ephemeral_vec_consumers
                                    .get_or_insert_with(ptr_vreg.0, Vec::new)
                                    .push(EphemeralVecConsumer::VecLoad {
                                        cse_key: (
                                            root,
                                            total_off,
                                            std::mem::discriminant(&inst.kind),
                                        ),
                                    });
                            }
                            continue;
                        }
                    }
                    if consumer_meta_ok && is_vector_transfer(&inst.kind, features) {
                        let all_uses = EphemeralVecTransferUses::from_operands(&inst.operands);
                        for &u in all_uses.as_slice() {
                            if gpr_vregs.contains_key(u.0) {
                                ephemeral_vec_consumers
                                    .get_or_insert_with(u.0, Vec::new)
                                    .push(EphemeralVecConsumer::VecTransfer {
                                        other_uses: all_uses.clone_uses(),
                                    });
                            }
                        }
                        continue;
                    }
                    for op in &inst.operands {
                        if !matches!(op.access, RegisterOperandAccess::Def)
                            && gpr_vregs.contains_key(op.virtual_register.0)
                        {
                            non_ephemeral_gprs.insert(op.virtual_register.0);
                        }
                    }
                }
                for op in &terminator_instruction(&block.terminator).operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && gpr_vregs.contains_key(op.virtual_register.0)
                    {
                        non_ephemeral_gprs.insert(op.virtual_register.0);
                    }
                }
                for succ in terminator_successors(&block.terminator) {
                    successor_registers(succ, |role, reg| {
                        if matches!(
                            role,
                            EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                        ) && gpr_vregs.contains_key(reg.0)
                        {
                            non_ephemeral_gprs.insert(reg.0);
                        }
                    });
                }
            }
        }

        loop {
            let mut hoisted_any = false;
            for &b in &ordered_blocks {
                if has_settlements && settled_blocks.contains(function.blocks[b].id.0) {
                    continue;
                }
                let can_transfer_to_term =
                    can_transfer_block_provenance_to_terminator(&function.blocks[b].terminator)
                        && terminator_instruction(&function.blocks[b].terminator)
                            .provenance
                            .work_settles_only_claimed_sites();
                let last_barrier_idx = function.blocks[b]
                    .instructions
                    .iter()
                    .rposition(inst_blocks_provenance_transfer_to_terminator);
                let mut keep = Vec::with_capacity(function.blocks[b].instructions.len());
                let mut to_hoist = Vec::new();
                let mut left_provs = Vec::new();
                let mut header_prefix_non_trapping = b == header;
                let movable_shift = if b == header {
                    movable_header_shift(
                        &function.blocks[b].instructions,
                        terminator_instruction(&function.blocks[preheader].terminator),
                    )
                } else {
                    None
                };

                for (inst_idx, mut inst) in std::mem::take(&mut function.blocks[b].instructions)
                    .into_iter()
                    .enumerate()
                {
                    if motion == Motion::ScalarBits
                        && (b != header
                            || !(if_convert::is_unconditionally_total_imm_shift(&inst.kind)
                                || matches!(
                                    inst.kind,
                                    SelectedInstructionKind::ZeroExtendU8
                                        | SelectedInstructionKind::ZeroExtendU16
                                        | SelectedInstructionKind::ZeroExtendU32
                                        | SelectedInstructionKind::SignExtendI8
                                        | SelectedInstructionKind::SignExtendI16
                                        | SelectedInstructionKind::SignExtendI32
                                )))
                    {
                        keep.push(inst);
                        continue;
                    }
                    let pure_alu_hoistable = is_licm_hoistable_kind(&inst.kind)
                        || can_hoist_zmm_broadcast(&inst.kind, features);
                    // Non-trapping pure register-only ops (including Exact* ALU ops whose
                    // discharged obligations remain accounted for on the source block's
                    // terminator) can transfer obligations along with work only when no
                    // later barrier/obligation/crash intervenes before the terminator;
                    // memory loads must still have empty obligations so bounds-guarded
                    // loads never hoist.
                    let prov_ok_for_pure = is_pure_provenance(&inst.provenance)
                        || (can_transfer_to_term
                            && inst.provenance.edges.is_empty()
                            && inst.provenance.work_settles_only_claimed_sites()
                            && last_barrier_idx.is_none_or(|barrier| barrier <= inst_idx));
                    let prov_ok = prov_ok_for_pure && !inst.provenance.has_any_obligations();
                    let implicit_uses_ok = inst.implicit_uses.is_empty()
                        || matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. });
                    let meta_without_prov_ok = implicit_uses_ok
                        && inst.implicit_defs.is_empty()
                        && (inst.clobbers.is_empty() || movable_shift == Some(inst.id))
                        && inst.operands.iter().all(|o| {
                            o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber
                        })
                        && inst
                            .operands
                            .iter()
                            .any(|o| o.access == RegisterOperandAccess::Def)
                        && inst.operands.iter().all(|o| match o.access {
                            RegisterOperandAccess::Def => {
                                !is_multi_def(o.virtual_register)
                                    && !protected_same_home_vregs.contains(o.virtual_register.0)
                                    && def_counts.get(o.virtual_register.0).copied() == Some(1)
                            }
                            RegisterOperandAccess::Use => true,
                            RegisterOperandAccess::UseDef => false,
                        });
                    let def_and_meta_ok = prov_ok && meta_without_prov_ok;
                    let uses_invariant = inst.operands.iter().all(|o| match o.access {
                        RegisterOperandAccess::Use => {
                            !loop_defs.contains_key(o.virtual_register.0)
                                || invariant_header_params.contains_key(o.virtual_register.0)
                        }
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef => true,
                    });
                    let common_ok = def_and_meta_ok && uses_invariant;
                    let pure_common_ok = pure_alu_hoistable
                        && prov_ok_for_pure
                        && meta_without_prov_ok
                        && uses_invariant;

                    let def_vreg = inst
                        .operands
                        .iter()
                        .find(|o| o.access == RegisterOperandAccess::Def)
                        .map(|o| o.virtual_register);
                    let defines_gpr = def_vreg.is_some_and(|v| gpr_vregs.contains_key(v.0));
                    let defines_vec = def_vreg.is_some_and(|v| vec_vregs.contains_key(v.0));
                    let is_ephemeral_vec_gpr = defines_gpr
                        && def_vreg.is_some_and(|dst| {
                            !non_ephemeral_gprs.contains(dst.0)
                                && hoisted_vec_load_count < vec_headroom
                                && ephemeral_vec_consumers.get(dst.0).is_some_and(|consumers| {
                                    !consumers.is_empty()
                                        && consumers.iter().all(|c| match c {
                                            EphemeralVecConsumer::VecLoad { .. } => true,
                                            EphemeralVecConsumer::VecTransfer { other_uses } => {
                                                other_uses.as_slice().iter().all(|u| {
                                                    *u == dst
                                                        || !loop_defs.contains_key(u.0)
                                                        || invariant_header_params.contains_key(u.0)
                                                })
                                            }
                                        })
                                        && consumers.iter().any(|c| match c {
                                            EphemeralVecConsumer::VecLoad { cse_key } => {
                                                !hoisted_vec_loads.contains_key(cse_key)
                                            }
                                            EphemeralVecConsumer::VecTransfer { .. } => true,
                                        })
                                })
                        });
                    let gpr_hoist_allowed = if !defines_gpr || is_ephemeral_vec_gpr {
                        true
                    } else if matches!(
                        inst.kind,
                        SelectedInstructionKind::AddressOffset { byte_offset }
                            if byte_offset < 4096
                    ) || matches!(
                        inst.kind,
                        SelectedInstructionKind::MaterializeI64 { value }
                            if integer_value_to_u64(value)
                                .is_some_and(|imm| imm <= 0xffff || (!imm) <= 0xffff)
                    ) || matches!(
                        inst.kind,
                        SelectedInstructionKind::ExactAddI64Immediate { .. }
                            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
                            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
                            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
                            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
                            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
                    ) {
                        // A 1-cycle immediate op cannot be rematerialized if spilled;
                        // only hoist it when comfortable GPR headroom remains.
                        hoisted_gpr_count + CHEAP_ADDRESS_OFFSET_EXTRA_RESERVE < gpr_pressure_budget
                    } else if matches!(inst.kind, SelectedInstructionKind::ImageAddress { .. })
                        || matches!(
                            inst.kind,
                            SelectedInstructionKind::MaterializeI64 { value }
                                if integer_value_to_u64(value)
                                    .is_none_or(|imm| imm > 0xffff && (!imm) > 0xffff)
                        )
                    {
                        hoisted_gpr_count < expensive_gpr_pressure_budget
                    } else {
                        hoisted_gpr_count < gpr_pressure_budget
                    };
                    let vec_hoist_allowed = !defines_vec || hoisted_vec_load_count < vec_headroom;

                    if common_ok
                        && let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let base_vreg = invariant_header_params
                            .get(inst.operands[0].virtual_register.0)
                            .copied()
                            .unwrap_or(inst.operands[0].virtual_register);
                        let dst_vreg = inst.operands[1].virtual_register;
                        if let Some(&existing) =
                            hoisted_address_offsets.get(&(base_vreg, byte_offset))
                            && !term_used_vregs.contains(dst_vreg.0)
                            && !origin_index.has_other(inst.id, dst_vreg)
                            && reg_class_map.get(existing.0) == reg_class_map.get(dst_vreg.0)
                        {
                            loop_defs.remove(dst_vreg.0);
                            if !is_pure_provenance(&inst.provenance) {
                                left_provs.push(std::mem::take(&mut inst.provenance));
                            }
                            cse_remap.insert(dst_vreg.0, existing);
                            any_cse_remap = true;
                            hoisted_any = true;
                            total_changed = true;
                            continue;
                        }
                    }

                    if common_ok
                        && let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                        && inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && let Some(imm) = integer_value_to_u64(value)
                    {
                        let dst_vreg = inst.operands[0].virtual_register;
                        if let Some(&existing) = hoisted_constants.get(&imm)
                            && !term_used_vregs.contains(dst_vreg.0)
                            && !origin_index.has_other(inst.id, dst_vreg)
                            && reg_class_map.get(existing.0) == reg_class_map.get(dst_vreg.0)
                        {
                            loop_defs.remove(dst_vreg.0);
                            if !is_pure_provenance(&inst.provenance) {
                                left_provs.push(std::mem::take(&mut inst.provenance));
                            }
                            cse_remap.insert(dst_vreg.0, existing);
                            any_cse_remap = true;
                            hoisted_any = true;
                            total_changed = true;
                            continue;
                        }
                    }

                    if pure_common_ok
                        && (is_ephemeral_vec_gpr || hoisted_scalar_count < MAX_HOISTED_PER_LOOP)
                        && gpr_hoist_allowed
                        && vec_hoist_allowed
                    {
                        for op in &mut inst.operands {
                            if op.access == RegisterOperandAccess::Use
                                && let Some(&outside) =
                                    invariant_header_params.get(op.virtual_register.0)
                            {
                                op.virtual_register = outside;
                            } else if op.access == RegisterOperandAccess::Def {
                                loop_defs.remove(op.virtual_register.0);
                            }
                        }
                        if let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                            && inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def
                        {
                            hoisted_address_offsets.insert_if_absent(
                                (inst.operands[0].virtual_register, byte_offset),
                                inst.operands[1].virtual_register,
                            );
                        } else if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                            && inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                            && let Some(imm) = integer_value_to_u64(value)
                        {
                            hoisted_constants
                                .insert_if_absent(imm, inst.operands[0].virtual_register);
                        }
                        let inlined_literal_op = matches!(
                            inst.kind,
                            SelectedInstructionKind::ImageAddress {
                                reference: SelectedImageAddressReference::InlinedByteLiteral { .. },
                            }
                        )
                        .then(|| inst.provenance.operations.last().copied())
                        .flatten();
                        if !is_pure_provenance(&inst.provenance) {
                            left_provs.push(std::mem::take(&mut inst.provenance));
                        }
                        if let SelectedInstructionKind::ImageAddress {
                            reference: SelectedImageAddressReference::ByteLiteral { operation, .. },
                        } = inst.kind
                        {
                            inst.provenance.operations.push(operation);
                        } else if let Some(operation) = inlined_literal_op {
                            inst.provenance.operations.push(operation);
                        }
                        to_hoist.push(inst);
                        if !is_ephemeral_vec_gpr {
                            hoisted_scalar_count += 1;
                            if defines_gpr {
                                hoisted_gpr_count += 1;
                            }
                        }
                        if defines_vec {
                            hoisted_vec_load_count += 1;
                        }
                        hoisted_any = true;
                        total_changed = true;
                        continue;
                    }

                    if def_and_meta_ok
                        && !obligation_read_insts.contains(inst.id.0)
                        && let Some((byte_offset, load_width)) =
                            packed_vec_load_info(&inst.kind, features)
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        let dst_vreg = inst.operands[1].virtual_register;
                        let resolved_ptr = if !loop_defs.contains_key(ptr_vreg.0) {
                            Some(ptr_vreg)
                        } else if let Some(&outside) = invariant_header_params.get(ptr_vreg.0) {
                            Some(outside)
                        } else if let Some(&(LicmPtrRoot::StructuralParam { place, .. }, 0)) =
                            loop_ptr_origins.get(&ptr_vreg)
                            && let Some((root_vreg, def_block)) = ptr_info
                                .param_root_vreg
                                .iter()
                                .find_map(|&(p, v, db)| (p == place).then_some((v, db)))
                            && !loop_defs.contains_key(root_vreg.0)
                            && def_block.is_none_or(|db| dominates(&doms, db, preheader))
                        {
                            Some(root_vreg)
                        } else {
                            None
                        };

                        let safe_load_key = match loop_ptr_origins.get(&ptr_vreg).copied() {
                            Some((root @ LicmPtrRoot::ReadOnlyStatic { .. }, base_off)) => {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            _ if write_summary.has_unknown_write => None,
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::SharedBorrow,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((
                                root @ LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::Owned,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !ptr_info.escaped_owned_params.contains(&place)
                                && !write_summary.written_places.contains(&place) =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((root @ LicmPtrRoot::Local(slot), base_off))
                                if !ptr_info.escaped_locals.contains(&slot)
                                    && !write_summary.written_locals.contains(&slot) =>
                            {
                                let slot_size = slot_size_of(slot);
                                base_off
                                    .checked_add(byte_offset)
                                    .filter(|t| {
                                        (*t as usize)
                                            .checked_add(load_width as usize)
                                            .is_some_and(|end| end <= slot_size)
                                    })
                                    .map(|t| (root, t))
                            }
                            Some((
                                root @ LicmPtrRoot::Incoming {
                                    parameter_index,
                                    abi_stack_byte_offset,
                                },
                                base_off,
                            )) if !write_summary.has_unknown_ptr_write
                                && !ptr_info
                                    .escaped_incoming
                                    .contains(&(parameter_index, abi_stack_byte_offset))
                                && !write_summary
                                    .written_incoming
                                    .contains(&(parameter_index, abi_stack_byte_offset))
                                && header_prefix_non_trapping =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            Some((root @ LicmPtrRoot::External(_), base_off))
                                if resolved_ptr.is_some()
                                    && !write_summary.has_any_write
                                    && header_prefix_non_trapping =>
                            {
                                base_off.checked_add(byte_offset).map(|t| (root, t))
                            }
                            None if resolved_ptr.is_some()
                                && !write_summary.has_any_write
                                && header_prefix_non_trapping =>
                            {
                                resolved_ptr.map(|ep| (LicmPtrRoot::External(ep), byte_offset))
                            }
                            _ => None,
                        };

                        if let Some((root, total_off)) = safe_load_key {
                            let cse_key = (root, total_off, std::mem::discriminant(&inst.kind));
                            if let Some(&existing) = hoisted_vec_loads.get(&cse_key)
                                && !term_used_vregs.contains(dst_vreg.0)
                                && !origin_index.has_other(inst.id, dst_vreg)
                                && reg_class_map.get(existing.0) == reg_class_map.get(dst_vreg.0)
                            {
                                loop_defs.remove(dst_vreg.0);
                                if !is_pure_provenance(&inst.provenance) {
                                    left_provs.push(std::mem::take(&mut inst.provenance));
                                }
                                deleted_mem_insts.insert(inst.id.0);
                                any_deleted_mem = true;
                                cse_remap.insert(dst_vreg.0, existing);
                                any_cse_remap = true;
                                hoisted_any = true;
                                total_changed = true;
                                continue;
                            }
                            if let Some(effective_ptr) = resolved_ptr
                                && hoisted_vec_load_count < vec_headroom
                            {
                                inst.operands[0].virtual_register = effective_ptr;
                                loop_defs.remove(dst_vreg.0);
                                if !is_pure_provenance(&inst.provenance) {
                                    left_provs.push(std::mem::take(&mut inst.provenance));
                                }
                                hoisted_vec_loads.insert(cse_key, dst_vreg);
                                hoisted_mem_insts.insert(inst.id.0);
                                any_hoisted_mem = true;
                                to_hoist.push(inst);
                                hoisted_vec_load_count += 1;
                                hoisted_any = true;
                                total_changed = true;
                                continue;
                            }
                        }
                    }

                    if def_and_meta_ok
                        && !obligation_read_insts.contains(inst.id.0)
                        && let Some((byte_offset, load_width)) = scalar_load_info(&inst.kind)
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                    {
                        let ptr_vreg = inst.operands[0].virtual_register;
                        let dst_vreg = inst.operands[1].virtual_register;
                        let resolved_ptr = if !loop_defs.contains_key(ptr_vreg.0) {
                            Some(ptr_vreg)
                        } else if let Some(&outside) = invariant_header_params.get(ptr_vreg.0) {
                            Some(outside)
                        } else if let Some(&(LicmPtrRoot::StructuralParam { place, .. }, 0)) =
                            loop_ptr_origins.get(&ptr_vreg)
                            && let Some((root_vreg, def_block)) = ptr_info
                                .param_root_vreg
                                .iter()
                                .find_map(|&(p, v, db)| (p == place).then_some((v, db)))
                            && !loop_defs.contains_key(root_vreg.0)
                            && def_block.is_none_or(|db| dominates(&doms, db, preheader))
                        {
                            Some(root_vreg)
                        } else {
                            None
                        };
                        if let Some(effective_ptr) = resolved_ptr {
                            let safe_load_key = match loop_ptr_origins.get(&ptr_vreg).copied() {
                                Some((root @ LicmPtrRoot::ReadOnlyStatic { .. }, base_off)) => {
                                    base_off.checked_add(byte_offset).map(|t| (root, t))
                                }
                                _ if write_summary.has_unknown_write => None,
                                Some((
                                    root @ LicmPtrRoot::StructuralParam { place, access },
                                    base_off,
                                )) if !write_summary.has_unknown_ptr_write => {
                                    let total_off = base_off.checked_add(byte_offset);
                                    let is_view_descriptor_word = load_width == 8
                                        && view_places.binary_search(&place).is_ok()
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
                                    let slot_size = slot_size_of(slot);
                                    base_off
                                        .checked_add(byte_offset)
                                        .filter(|t| {
                                            (*t as usize)
                                                .checked_add(load_width as usize)
                                                .is_some_and(|end| end <= slot_size)
                                        })
                                        .map(|t| (root, t))
                                }
                                Some((
                                    root @ LicmPtrRoot::Incoming {
                                        parameter_index,
                                        abi_stack_byte_offset,
                                    },
                                    base_off,
                                )) if !write_summary.has_unknown_ptr_write
                                    && !ptr_info
                                        .escaped_incoming
                                        .contains(&(parameter_index, abi_stack_byte_offset))
                                    && !write_summary
                                        .written_incoming
                                        .contains(&(parameter_index, abi_stack_byte_offset)) =>
                                {
                                    base_off
                                        .checked_add(byte_offset)
                                        .filter(|t| {
                                            header_prefix_non_trapping
                                                || t.checked_add(load_width)
                                                    .is_some_and(|end| end <= 8)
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
                                let cse_key = (root, total_off, load_width);
                                if let Some(&existing) = hoisted_scalar_loads.get(&cse_key)
                                    && !term_used_vregs.contains(dst_vreg.0)
                                    && !origin_index.has_other(inst.id, dst_vreg)
                                    && reg_class_map.get(existing.0)
                                        == reg_class_map.get(dst_vreg.0)
                                {
                                    loop_defs.remove(dst_vreg.0);
                                    if !is_pure_provenance(&inst.provenance) {
                                        left_provs.push(std::mem::take(&mut inst.provenance));
                                    }
                                    deleted_mem_insts.insert(inst.id.0);
                                    any_deleted_mem = true;
                                    cse_remap.insert(dst_vreg.0, existing);
                                    any_cse_remap = true;
                                    hoisted_any = true;
                                    total_changed = true;
                                    continue;
                                }
                                if hoisted_scalar_load_count < gpr_headroom
                                    && hoisted_gpr_count < expensive_gpr_pressure_budget
                                {
                                    inst.operands[0].virtual_register = effective_ptr;
                                    loop_defs.remove(dst_vreg.0);
                                    if !is_pure_provenance(&inst.provenance) {
                                        left_provs.push(std::mem::take(&mut inst.provenance));
                                    }
                                    hoisted_scalar_loads.insert(cse_key, dst_vreg);
                                    hoisted_mem_insts.insert(inst.id.0);
                                    any_hoisted_mem = true;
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
                        && !is_licm_hoistable_kind(&inst.kind)
                        && (inst.provenance.has_any_obligations()
                            || register_op_purity(&inst.kind).is_none())
                    {
                        header_prefix_non_trapping = false;
                    }
                    keep.push(inst);
                }
                function.blocks[b].instructions = keep;
                if !left_provs.is_empty() {
                    let tp = cleanup::term_prov_mut(&mut function.blocks[b].terminator);
                    cleanup::merge_transfers(tp, left_provs);
                }
                if !to_hoist.is_empty() {
                    function.blocks[preheader].instructions.extend(to_hoist);
                }
            }
            if !hoisted_any {
                break;
            }
        }

        if any_hoisted_mem {
            let preheader_source_block = function.blocks[preheader].source_block();
            for access in &mut function.memory_accesses {
                if hoisted_mem_insts.contains(access.instruction.0)
                    && matches!(access.origin, SelectedMemoryAccessOrigin::Block(_))
                {
                    access.origin = SelectedMemoryAccessOrigin::Block(preheader_source_block);
                }
            }
        }
        if any_deleted_mem {
            function
                .memory_accesses
                .retain(|access| !deleted_mem_insts.contains(access.instruction.0));
        }

        if any_cse_remap {
            for block in &mut function.blocks {
                for inst in &mut block.instructions {
                    for op in &mut inst.operands {
                        if matches!(op.access, RegisterOperandAccess::Use) {
                            let mut cur = op.virtual_register;
                            while let Some(&next) = cse_remap.get(cur.0) {
                                cur = next;
                            }
                            op.virtual_register = cur;
                        }
                    }
                }
            }
        }
    }

    if total_changed {
        HoistOutcome::Changed
    } else {
        HoistOutcome::Unchanged
    }
}

fn solve_loop_pressure_liveness_worklist(
    local_count: usize,
    words_per_block: usize,
    ordered: &[usize],
    block_to_local: &[usize],
    succs: &FlatBlockGraph,
    block_params: &[u64],
    edge_out_uses: &[u64],
    use_sets: &[u64],
    def_sets: &[u64],
    live_in: &mut [u64],
    live_out: &mut [u64],
) {
    if local_count == 0 || words_per_block == 0 {
        return;
    }
    let mut local_succ_offsets = Vec::with_capacity(local_count + 1);
    let mut local_succ_targets = Vec::with_capacity(local_count.saturating_mul(2));
    let mut local_pred_counts = vec![0usize; local_count];
    for &block_index in ordered {
        local_succ_offsets.push(local_succ_targets.len());
        for &succ_block in succs.neighbors(block_index) {
            let succ_local = block_to_local[succ_block];
            if succ_local != usize::MAX {
                local_succ_targets.push(succ_local);
                local_pred_counts[succ_local] += 1;
            }
        }
    }
    local_succ_offsets.push(local_succ_targets.len());

    let mut local_pred_offsets = Vec::with_capacity(local_count + 1);
    let mut running_offset = 0usize;
    for &count in &local_pred_counts {
        local_pred_offsets.push(running_offset);
        running_offset += count;
    }
    local_pred_offsets.push(running_offset);
    let mut local_pred_targets = vec![0usize; running_offset];
    let mut write_cursors = local_pred_offsets[..local_count].to_vec();
    for local_block in 0..local_count {
        for &succ_local in &local_succ_targets
            [local_succ_offsets[local_block]..local_succ_offsets[local_block + 1]]
        {
            let cursor = write_cursors[succ_local];
            local_pred_targets[cursor] = local_block;
            write_cursors[succ_local] = cursor + 1;
        }
    }

    let mut scratch_out = vec![0u64; words_per_block];
    // Seed 0..local_count so LIFO pops visit reverse order first.
    let mut worklist: Vec<usize> = (0..local_count).collect();
    let mut in_worklist = vec![true; local_count];
    while let Some(local_block) = worklist.pop() {
        in_worklist[local_block] = false;
        scratch_out.fill(0);
        for &succ_local in &local_succ_targets
            [local_succ_offsets[local_block]..local_succ_offsets[local_block + 1]]
        {
            let succ_base = succ_local * words_per_block;
            for word_index in 0..words_per_block {
                scratch_out[word_index] |=
                    live_in[succ_base + word_index] & !block_params[succ_base + word_index];
            }
        }
        let local_base = local_block * words_per_block;
        for word_index in 0..words_per_block {
            scratch_out[word_index] |= edge_out_uses[local_base + word_index];
        }
        live_out[local_base..local_base + words_per_block].copy_from_slice(&scratch_out);

        let mut live_in_changed = false;
        for word_index in 0..words_per_block {
            let next_in = use_sets[local_base + word_index]
                | (scratch_out[word_index] & !def_sets[local_base + word_index]);
            if next_in != live_in[local_base + word_index] {
                live_in[local_base + word_index] = next_in;
                live_in_changed = true;
            }
        }
        if live_in_changed {
            for &pred_local in &local_pred_targets
                [local_pred_offsets[local_block]..local_pred_offsets[local_block + 1]]
            {
                if !in_worklist[pred_local] {
                    in_worklist[pred_local] = true;
                    worklist.push(pred_local);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{ValueClass, ValuePlacement, ValueShape};
    use register_model::RegisterInstructionConstraint;
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionProvenance, SelectedOperand, SelectedSuccessor,
        SelectedSuccessorRole, VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, StructuralTypeId,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::{
        LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
        TerminalPsiProvenance,
    };
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

    #[test]
    fn licm_hoists_narrow_scalar_loads_with_width_cse_and_refuses_mutable_store() {
        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let load64_key = keys.load64.unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let load32_key = keys.load32.unwrap();
        let load32_row = env.constraint(load32_key).unwrap();
        let load16_key = keys.load16.unwrap();
        let load16_row = env.constraint(load16_key).unwrap();
        let load8_key = keys.load8.unwrap();
        let load8_row = env.constraint(load8_key).unwrap();
        let store_key = keys.store.unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let cmp_zero_key = keys.compare_i64_zero;
        let cmp_zero_row = env.constraint(cmp_zero_key).unwrap();
        let jump_key = keys.jump;
        let br_key = keys.conditional_branch;
        let br_row = env.constraint(br_key).unwrap();
        let ret_key = keys.return_unit;
        let vec_class = env
            .constraint(keys.packed_add_i16x8_reg.unwrap())
            .unwrap()
            .operands[2]
            .class;
        let gpr_class = load64_row.operands[0].class;
        let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
            SelectedOperand {
                operand: row.operands[idx].operand,
                virtual_register: vreg,
                access: row.operands[idx].access,
                class: row.operands[idx].class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }
        };

        let place_ro = PlaceId::new(1).unwrap();
        let place_rw = PlaceId::new(2).unwrap();
        let ty_id = StructuralTypeId::new(1).unwrap();
        let ro_ptr = VirtualRegisterId(0);
        let rw_ptr = VirtualRegisterId(1);
        let v_l64 = VirtualRegisterId(2);
        let v_l32_off0 = VirtualRegisterId(3);
        let v_l32_off8_a = VirtualRegisterId(4);
        let v_l32_off8_b = VirtualRegisterId(5);
        let v_l16 = VirtualRegisterId(6);
        let v_l8 = VirtualRegisterId(7);
        let v_rw = VirtualRegisterId(8);

        let mk_param = |place: PlaceId, position: u32, access: StructuralAccess| {
            let shape = ValueShape {
                class: ValueClass::Integer,
                byte_size: 8,
                alignment: 8,
            };
            LegalizedCallUnitParameter {
                semantic: StructuralParameterDeclaration {
                    place,
                    position,
                    structural_type: ty_id,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access,
                    qualifications: vec![],
                    projected_qualifications: vec![],
                    additional_input_qualifications: vec![],
                },
                target: TargetStructuralParameter {
                    place,
                    structural_type: ty_id,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access,
                    projected_qualifications: vec![],
                    shape,
                    placement: ValuePlacement {
                        shape,
                        locations: vec![],
                    },
                },
            }
        };

        let body = vec![
            // Load64 at offset 0 and Load32 at offset 0: distinct widths must NOT CSE together.
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: (vec![
                    op_from(load64_row, 0, ro_ptr),
                    op_from(load64_row, 1, v_l64),
                ])
                .into(),
                implicit_uses: (load64_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load64_row.implicit_defs.as_slice()).into(),
                clobbers: (load64_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
                constraint: load32_key,
                operands: (vec![
                    op_from(load32_row, 0, ro_ptr),
                    op_from(load32_row, 1, v_l32_off0),
                ])
                .into(),
                implicit_uses: (load32_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load32_row.implicit_defs.as_slice()).into(),
                clobbers: (load32_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            // Duplicate Load32 at offset 8: second must CSE to first.
            SelectedInstruction {
                id: SelectedInstructionId(12),
                kind: SelectedInstructionKind::Load32 { byte_offset: 8 },
                constraint: load32_key,
                operands: (vec![
                    op_from(load32_row, 0, ro_ptr),
                    op_from(load32_row, 1, v_l32_off8_a),
                ])
                .into(),
                implicit_uses: (load32_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load32_row.implicit_defs.as_slice()).into(),
                clobbers: (load32_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(13),
                kind: SelectedInstructionKind::Load32 { byte_offset: 8 },
                constraint: load32_key,
                operands: (vec![
                    op_from(load32_row, 0, ro_ptr),
                    op_from(load32_row, 1, v_l32_off8_b),
                ])
                .into(),
                implicit_uses: (load32_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load32_row.implicit_defs.as_slice()).into(),
                clobbers: (load32_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(14),
                kind: SelectedInstructionKind::Load16 { byte_offset: 12 },
                constraint: load16_key,
                operands: (vec![
                    op_from(load16_row, 0, ro_ptr),
                    op_from(load16_row, 1, v_l16),
                ])
                .into(),
                implicit_uses: (load16_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load16_row.implicit_defs.as_slice()).into(),
                clobbers: (load16_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(15),
                kind: SelectedInstructionKind::Load8 { byte_offset: 14 },
                constraint: load8_key,
                operands: (vec![op_from(load8_row, 0, ro_ptr), op_from(load8_row, 1, v_l8)]).into(),
                implicit_uses: (load8_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load8_row.implicit_defs.as_slice()).into(),
                clobbers: (load8_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            // Negative twin: Load32 from MutableBorrow parameter must NOT hoist.
            SelectedInstruction {
                id: SelectedInstructionId(16),
                kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
                constraint: load32_key,
                operands: (vec![op_from(load32_row, 0, rw_ptr), op_from(load32_row, 1, v_rw)])
                    .into(),
                implicit_uses: (load32_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load32_row.implicit_defs.as_slice()).into(),
                clobbers: (load32_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(17),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: (vec![
                    op_from(store_row, 0, rw_ptr),
                    op_from(store_row, 1, v_l32_off8_b),
                ])
                .into(),
                implicit_uses: (store_row.implicit_uses.as_slice()).into(),
                implicit_defs: (store_row.implicit_defs.as_slice()).into(),
                clobbers: (store_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(18),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: cmp_zero_key,
                operands: (vec![op_from(cmp_zero_row, 0, v_l32_off8_b)]).into(),
                implicit_uses: (cmp_zero_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp_zero_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp_zero_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let mk_scratch = |id: VirtualRegisterId, inst_id: u32| VirtualRegister {
            id,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(inst_id),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let vregs = vec![
            VirtualRegister {
                id: ro_ptr,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_ro,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: rw_ptr,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_rw,
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            mk_scratch(v_l64, 10),
            mk_scratch(v_l32_off0, 11),
            mk_scratch(v_l32_off8_a, 12),
            mk_scratch(v_l32_off8_b, 13),
            mk_scratch(v_l16, 14),
            mk_scratch(v_l8, 15),
            mk_scratch(v_rw, 16),
        ];

        let mut func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: vec![],
                    edges: vec![],
                },
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: vec![].into(),
                    parameters: vec![
                        mk_param(place_ro, 0, StructuralAccess::SharedBorrow),
                        mk_param(place_rw, 1, StructuralAccess::MutableBorrow),
                    ],
                    structural_places: vec![],
                    entry_claims: vec![],
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: vec![],
                }),
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Jump,
                            constraint: jump_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: body,
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(20),
                            kind: SelectedInstructionKind::ConditionalBranchNonZero,
                            constraint: br_key,
                            operands: Default::default(),
                            implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                            clobbers: (br_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                        when_zero: SelectedSuccessor {
                            block: SelectedBlockId(2),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(3).unwrap(),
                            psi_edge: Some(EdgeId::new(3).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(30),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]),
        };

        let changed = hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
        assert!(changed, "narrow scalar loads from SharedBorrow must hoist");

        let preheader_loads: Vec<&SelectedInstructionKind> = func.blocks[0]
            .instructions
            .iter()
            .map(|i| &i.kind)
            .filter(|k| {
                matches!(
                    k,
                    SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::Load32 { .. }
                        | SelectedInstructionKind::Load16 { .. }
                        | SelectedInstructionKind::Load8 { .. }
                )
            })
            .collect();
        assert_eq!(
            preheader_loads.len(),
            5,
            "expected 5 unique SharedBorrow loads (Load64@0, Load32@0, Load32@8, Load16@12, Load8@14) hoisted with duplicate Load32@8 CSE-deleted, got {preheader_loads:?}"
        );
        let remaining_loop_loads: Vec<&SelectedInstructionKind> = func.blocks[1]
            .instructions
            .iter()
            .map(|i| &i.kind)
            .filter(|k| {
                matches!(
                    k,
                    SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::Load32 { .. }
                        | SelectedInstructionKind::Load16 { .. }
                        | SelectedInstructionKind::Load8 { .. }
                )
            })
            .collect();
        assert_eq!(
            remaining_loop_loads,
            vec![&SelectedInstructionKind::Load32 { byte_offset: 0 }],
            "only the MutableBorrow Load32 must remain in the loop body"
        );
        let cmp = func.blocks[1]
            .instructions
            .iter()
            .find(|i| matches!(i.kind, SelectedInstructionKind::CompareI64Zero))
            .unwrap();
        assert_eq!(
            cmp.operands[0].virtual_register, v_l32_off8_a,
            "CSE must rewrite uses of duplicate Load32@8 to the hoisted Load32@8 register"
        );
    }

    #[test]
    fn licm_hoists_ephemeral_gpr_for_vec_load_and_cses_duplicate_loads() {
        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
                .unwrap();
        let keys = env.selected_keys();
        let ao_key = keys.address_offset.unwrap();
        let ao_row = env.constraint(ao_key).unwrap();
        let pload_key = keys.packed_load_128.unwrap();
        let pload_row = env.constraint(pload_key).unwrap();
        let mat_key = keys.materialize_i64;
        let mat_row = env.constraint(mat_key).unwrap();
        let from_pair_key = keys.packed_from_gpr64_pair.unwrap();
        let from_pair_row = env.constraint(from_pair_key).unwrap();
        let add_vec_key = keys.packed_add_i16x8_reg.unwrap();
        let add_vec_row = env.constraint(add_vec_key).unwrap();
        let jump_key = keys.jump;
        let br_key = keys.conditional_branch;
        let br_row = env.constraint(br_key).unwrap();
        let ret_key = keys.return_unit;
        let vec_class = add_vec_row.operands[2].class;
        let gpr_class = ao_row.operands[0].class;
        let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let u128_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

        let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
            SelectedOperand {
                operand: row.operands[idx].operand,
                virtual_register: vreg,
                access: row.operands[idx].access,
                class: row.operands[idx].class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }
        };

        let place_ro = PlaceId::new(1).unwrap();
        let ty_id = StructuralTypeId::new(1).unwrap();
        let ro_ptr = VirtualRegisterId(0);
        let addr_a = VirtualRegisterId(1);
        let vec_a = VirtualRegisterId(2);
        let addr_dup = VirtualRegisterId(3);
        let vec_dup = VirtualRegisterId(4);
        let gpr_neg1 = VirtualRegisterId(5);
        let vec_alpha = VirtualRegisterId(6);
        let vec_sum = VirtualRegisterId(7);

        let shape = ValueShape {
            class: ValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        let param_ro = LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place: place_ro,
                position: 0,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            },
            target: TargetStructuralParameter {
                place: place_ro,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                projected_qualifications: vec![],
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![],
                },
            },
        };

        let body = vec![
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                constraint: ao_key,
                operands: (vec![op_from(ao_row, 0, ro_ptr), op_from(ao_row, 1, addr_a)]).into(),
                implicit_uses: (ao_row.implicit_uses.as_slice()).into(),
                implicit_defs: (ao_row.implicit_defs.as_slice()).into(),
                clobbers: (ao_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: pload_key,
                operands: (vec![op_from(pload_row, 0, addr_a), op_from(pload_row, 1, vec_a)])
                    .into(),
                implicit_uses: (pload_row.implicit_uses.as_slice()).into(),
                implicit_defs: (pload_row.implicit_defs.as_slice()).into(),
                clobbers: (pload_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(12),
                kind: SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                constraint: ao_key,
                operands: (vec![op_from(ao_row, 0, ro_ptr), op_from(ao_row, 1, addr_dup)]).into(),
                implicit_uses: (ao_row.implicit_uses.as_slice()).into(),
                implicit_defs: (ao_row.implicit_defs.as_slice()).into(),
                clobbers: (ao_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(13),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: pload_key,
                operands: (vec![
                    op_from(pload_row, 0, addr_dup),
                    op_from(pload_row, 1, vec_dup),
                ])
                .into(),
                implicit_uses: (pload_row.implicit_uses.as_slice()).into(),
                implicit_defs: (pload_row.implicit_defs.as_slice()).into(),
                clobbers: (pload_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(14),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Signed(-1),
                },
                constraint: mat_key,
                operands: (vec![op_from(mat_row, 0, gpr_neg1)]).into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(15),
                kind: SelectedInstructionKind::PackedFromGpr64Pair,
                constraint: from_pair_key,
                operands: (vec![
                    op_from(from_pair_row, 0, gpr_neg1),
                    op_from(from_pair_row, 1, gpr_neg1),
                    op_from(from_pair_row, 2, vec_alpha),
                ])
                .into(),
                implicit_uses: (from_pair_row.implicit_uses.as_slice()).into(),
                implicit_defs: (from_pair_row.implicit_defs.as_slice()).into(),
                clobbers: (from_pair_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(16),
                kind: SelectedInstructionKind::PackedAddI16x8Reg,
                constraint: add_vec_key,
                operands: (vec![
                    op_from(add_vec_row, 0, vec_dup),
                    op_from(add_vec_row, 1, vec_alpha),
                    op_from(add_vec_row, 2, vec_sum),
                ])
                .into(),
                implicit_uses: (add_vec_row.implicit_uses.as_slice()).into(),
                implicit_defs: (add_vec_row.implicit_defs.as_slice()).into(),
                clobbers: (add_vec_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let mk_vreg = |id: VirtualRegisterId,
                       class: RegisterClassId,
                       scalar_type: ScalarType,
                       inst_id: u32| VirtualRegister {
            id,
            class,
            scalar_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(inst_id),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let vregs = vec![
            VirtualRegister {
                id: ro_ptr,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_ro,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            mk_vreg(addr_a, gpr_class, i64_ty(), 10),
            mk_vreg(vec_a, vec_class, u128_ty(), 11),
            mk_vreg(addr_dup, gpr_class, i64_ty(), 12),
            mk_vreg(vec_dup, vec_class, u128_ty(), 13),
            mk_vreg(gpr_neg1, gpr_class, i64_ty(), 14),
            mk_vreg(vec_alpha, vec_class, u128_ty(), 15),
            mk_vreg(vec_sum, vec_class, u128_ty(), 16),
        ];

        let mut func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: vec![],
                    edges: vec![],
                },
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: vec![].into(),
                    parameters: vec![param_ro],
                    structural_places: vec![],
                    entry_claims: vec![],
                    block_entry_claims: Vec::new(),
                    published_service_ceiling: vec![],
                }),
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Jump,
                            constraint: jump_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        successor: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: body,
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(20),
                            kind: SelectedInstructionKind::ConditionalBranchNonZero,
                            constraint: br_key,
                            operands: Default::default(),
                            implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                            clobbers: (br_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: SelectedSuccessor {
                            block: SelectedBlockId(1),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(2).unwrap(),
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                        when_zero: SelectedSuccessor {
                            block: SelectedBlockId(2),
                            role: SelectedSuccessorRole::Semantic,
                            source_target: BlockId::new(3).unwrap(),
                            psi_edge: Some(EdgeId::new(3).unwrap()),
                            structural_case: None,
                            bindings: vec![],
                            structural_bindings: vec![],
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(30),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]),
        };

        let changed = hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
        assert!(changed);
        let preheader_vec_loads = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad128 { .. }))
            .count();
        assert_eq!(
            preheader_vec_loads, 1,
            "expected exactly 1 hoisted PackedLoad128 with duplicate CSE'd"
        );
        assert!(
            func.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::PackedFromGpr64Pair)),
            "expected ephemeral MaterializeI64 + PackedFromGpr64Pair to hoist"
        );
        let add = func.blocks[1]
            .instructions
            .iter()
            .find(|i| matches!(i.kind, SelectedInstructionKind::PackedAddI16x8Reg))
            .unwrap();
        assert_eq!(
            add.operands[0].virtual_register, vec_a,
            "duplicate PackedLoad128 must CSE to the hoisted vec_a register"
        );
    }

    #[test]
    fn compute_dominators_if_cyclic_skips_dag_and_computes_euler_for_loops() {
        // Pure diamond DAG: 0 -> {1, 2}, 1 -> 3, 2 -> 3.
        let dag_succs = FlatBlockGraph {
            offsets: vec![0, 2, 3, 4, 4],
            targets: vec![1, 2, 3, 3],
        };
        let dag_preds = FlatBlockGraph {
            offsets: vec![0, 0, 1, 2, 4],
            targets: vec![0, 0, 1, 2],
        };
        assert!(compute_dominators_if_cyclic(4, 0, &dag_preds, &dag_succs).is_none());

        // Cyclic CFG: 0 -> 1, 1 -> {2, 3}, 2 -> 1; unreachable block 4 -> 1.
        let loop_succs = FlatBlockGraph {
            offsets: vec![0, 1, 3, 4, 4, 5],
            targets: vec![1, 2, 3, 1, 1],
        };
        let loop_preds = FlatBlockGraph {
            offsets: vec![0, 0, 3, 4, 5, 5],
            targets: vec![0, 2, 4, 1, 1],
        };
        let doms = compute_dominators_if_cyclic(5, 0, &loop_preds, &loop_succs)
            .expect("cyclic CFG must compute dominators");
        assert!(doms.dominates(0, 1));
        assert!(doms.dominates(1, 2));
        assert!(doms.dominates(1, 3));
        assert!(!doms.dominates(2, 3));
        assert!(!doms.dominates(1, 4));
        assert!(!doms.dominates(4, 4));
    }

    #[test]
    fn loop_pressure_liveness_worklist_handles_backedge_params_and_exit_live() {
        // Loop blocks [1, 2, 3] plus exit block [4] inside a 5-block function (0=preheader).
        // Edges: 0 -> 1, 1 -> {2, 4}, 2 -> {3, 1}, 3 -> 1.
        let succs = FlatBlockGraph {
            offsets: vec![0, 1, 3, 5, 6, 6],
            targets: vec![1, 2, 4, 3, 1, 1],
        };
        let ordered = [1usize, 2, 3, 4];
        let block_to_local = [usize::MAX, 0, 1, 2, 3];
        // Local 0 (block 1): exits to block 4, block param bit 0, defs bit 0|2.
        // Local 1 (block 2): uses bit 0|1, edge_out_uses bit 4.
        // Local 2 (block 3): uses bit 3, defs bit 1.
        // Local 3 (block 4, exit): uses bit 5 (0b100000).
        let block_params = [0b000001u64, 0, 0, 0];
        let edge_out_uses = [0u64, 0b010000, 0, 0];
        let use_sets = [0u64, 0b000011, 0b001000, 0b100000];
        let def_sets = [0b000101u64, 0, 0b000010, 0];
        let mut live_in = vec![0u64; 4];
        let mut live_out = vec![0u64; 4];
        solve_loop_pressure_liveness_worklist(
            4,
            1,
            &ordered,
            &block_to_local,
            &succs,
            &block_params,
            &edge_out_uses,
            &use_sets,
            &def_sets,
            &mut live_in,
            &mut live_out,
        );
        // Local 3 (exit): out = 0, in = 0b100000.
        // Local 0: out = in[3] | in[1] = 0b111011, in = out & !0b101 = 0b111010.
        // Incoming across backedges into local 0 masks param bit 0 -> 0b111010.
        // Local 2: out = 0b111010, in = 0b001000 | (0b111010 & !0b10) = 0b111000.
        // Local 1: out = in[2] | 0b111010 | edge(0b010000) = 0b111010, in = 0b000011 | 0b111010 = 0b111011.
        assert_eq!(&live_out[..3], &[0b111011, 0b111010, 0b111010]);
        assert_eq!(&live_in[..3], &[0b111010, 0b111011, 0b111000]);
    }

    #[test]
    fn loop_pressure_liveness_keeps_disjoint_exit_blocks_separate() {
        // Loop blocks [1, 2] with two disjoint exits: block 1 -> exit 3 (uses bit 0),
        // block 2 -> exit 4 (uses bit 1), block 2 -> backedge 1.
        // Bit 0 is defined only in block 1 and used only in exit 3; bit 1 is defined only in
        // block 2 and used only in exit 4. Exact liveness must NOT leak bit 1 into block 1
        // or bit 0 into block 2.
        let succs = FlatBlockGraph {
            offsets: vec![0, 1, 3, 5, 5, 5],
            targets: vec![1, 2, 3, 1, 4],
        };
        let ordered = [1usize, 2, 3, 4];
        let block_to_local = [usize::MAX, 0, 1, 2, 3];
        let block_params = [0u64; 4];
        let edge_out_uses = [0u64; 4];
        let use_sets = [0u64, 0, 0b01, 0b10];
        let def_sets = [0b01u64, 0b10, 0, 0];
        let mut live_in = vec![0u64; 4];
        let mut live_out = vec![0u64; 4];
        solve_loop_pressure_liveness_worklist(
            4,
            1,
            &ordered,
            &block_to_local,
            &succs,
            &block_params,
            &edge_out_uses,
            &use_sets,
            &def_sets,
            &mut live_in,
            &mut live_out,
        );
        assert_eq!(live_out[0], 0b01, "block 1 exit must only carry bit 0");
        assert_eq!(live_out[1], 0b10, "block 2 exit must only carry bit 1");
        assert_eq!(
            live_in[0], 0,
            "neither exit-local bit should leak into loop entry"
        );
        assert_eq!(
            live_in[1], 0,
            "block 1's exit bit must not leak into block 2"
        );
    }

    #[test]
    fn build_pointer_origins_and_analyze_loop_writes_cover_multidef_edges_and_call_terminators() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockOrigin, SelectedCallTarget, SelectedFunctionContracts,
            SelectedLocalStorageSlot, SelectedStructuralBinding, SelectedStructuralTransport,
            SelectedSuccessor, SelectedSuccessorRole,
        };
        use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, PlaceId};

        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let gpr_class = env
            .physical()
            .model()
            .classes
            .first()
            .map(|c| c.id)
            .unwrap();
        let key = env.selected_keys().jump;
        let mk_op = |idx: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let slot_a = LocalStorageSlotId::Boundary {
            operation: OperationId::new(1).unwrap(),
        };
        let slot_b = LocalStorageSlotId::Boundary {
            operation: OperationId::new(2).unwrap(),
        };
        let b0 = SelectedBlockId(0);
        let sb0 = BlockId::new(1).unwrap();

        let make_fn =
            |insts: Vec<SelectedInstruction>, terminator: SelectedTerminator| SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![
                        SelectedLocalStorageSlot {
                            id: slot_a,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                        },
                        SelectedLocalStorageSlot {
                            id: slot_b,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(slot_b),
                        },
                    ],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    structural_block_parameters: Vec::new(),
                    virtual_registers: Vec::new(),
                }),
                entry_block: b0,
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts,
                    terminator,
                }]),
            };

        // 1. Positive / negative twin for `build_pointer_origins` multi-def `FrameAddress`:
        //    `slot_a` uses single-def vreg 10 (tracked, non-escaping);
        //    `slot_b` uses multi-def vreg 11 (untracked -> must be marked escaped).
        let fn_origins = make_fn(
            vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_a),
                        byte_offset: 0,
                    },
                    vec![mk_op(0, 10, RegisterOperandAccess::Def)],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    vec![
                        mk_op(0, 10, RegisterOperandAccess::Use),
                        mk_op(1, 12, RegisterOperandAccess::Def),
                    ],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_b),
                        byte_offset: 0,
                    },
                    vec![mk_op(0, 11, RegisterOperandAccess::Def)],
                ),
            ],
            SelectedTerminator::Return {
                instruction: mk_inst(9, SelectedInstructionKind::ReturnUnit, Vec::new()),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        );
        let ptr_info = build_pointer_origins(&fn_origins, |v| v == VirtualRegisterId(11));
        assert_eq!(
            ptr_info.origins.get(&VirtualRegisterId(10)),
            Some(&(LicmPtrRoot::Local(slot_a), 0))
        );
        assert!(!ptr_info.escaped_locals.contains(&slot_a));
        assert!(ptr_info.origins.get(&VirtualRegisterId(11)).is_none());
        assert!(
            ptr_info.escaped_locals.contains(&slot_b),
            "multi-def FrameAddress must mark its local slot escaped"
        );

        // 2. Positive / negative twins for `analyze_loop_writes`:
        let plain_succ = SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: b0,
            source_target: sb0,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let fn_clean = make_fn(
            Vec::new(),
            SelectedTerminator::Jump {
                instruction: mk_inst(10, SelectedInstructionKind::Jump, Vec::new()),
                successor: plain_succ.clone(),
            },
        );
        let empty_origins = VregStampMap::new();
        let clean_summary = analyze_loop_writes(&fn_clean, &[0], &empty_origins);
        assert!(!clean_summary.has_any_write);
        assert!(!clean_summary.has_unknown_write);
        assert!(!clean_summary.written_locals.contains(&slot_a));

        // Negative twin A: loop edge writes `slot_a` via `structural_bindings`.
        let mut writing_succ = plain_succ;
        writing_succ
            .structural_bindings
            .push(SelectedStructuralBinding {
                semantic: operation_operands::values::AbstractStructuralBinding {
                    parameter: PlaceId::new(1).unwrap(),
                    argument: terminal_psi::StructuralArgument::whole(
                        PlaceId::new(2).unwrap(),
                        StructuralAccess::Owned,
                    ),
                },
                transport: SelectedStructuralTransport::WholeValue {
                    argument: VirtualRegisterId(1),
                    source_byte_offset: 0,
                    destination: slot_a,
                    byte_size: 8,
                    alignment: 8,
                },
                source_indices: Vec::new(),
            });
        let fn_edge_write = make_fn(
            Vec::new(),
            SelectedTerminator::Jump {
                instruction: mk_inst(11, SelectedInstructionKind::Jump, Vec::new()),
                successor: writing_succ,
            },
        );
        let edge_summary = analyze_loop_writes(&fn_edge_write, &[0], &empty_origins);
        assert!(edge_summary.has_any_write);
        assert!(
            edge_summary.written_locals.contains(&slot_a),
            "structural_bindings destination local slot must be recorded as written"
        );

        // Negative twin B: loop block terminates in a call terminator (`TailCall`).
        let fn_invoke = make_fn(
            Vec::new(),
            SelectedTerminator::TailCall {
                instruction: mk_inst(
                    12,
                    SelectedInstructionKind::TailCall {
                        target: SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
                    },
                    Vec::new(),
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        );
        let invoke_summary = analyze_loop_writes(&fn_invoke, &[0], &empty_origins);
        assert!(invoke_summary.has_any_write);
        assert!(
            invoke_summary.has_unknown_write,
            "call terminator inside loop must mark has_unknown_write"
        );

        // Scratch reuse: rostered local write on loop 0 must not leak into clean loop 1.
        let mut fn_two_loops = make_fn(
            vec![mk_inst(
                40,
                SelectedInstructionKind::CopyI64,
                vec![
                    mk_op(0, 1, RegisterOperandAccess::Use),
                    mk_op(1, 2, RegisterOperandAccess::Def),
                ],
            )],
            SelectedTerminator::Jump {
                instruction: mk_inst(41, SelectedInstructionKind::Jump, Vec::new()),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: b0,
                    source_target: sb0,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        );
        let mut second_block = fn_two_loops.blocks[0].clone();
        second_block.id = SelectedBlockId(1);
        second_block.instructions = vec![mk_inst(
            42,
            SelectedInstructionKind::CopyI64,
            vec![
                mk_op(0, 1, RegisterOperandAccess::Use),
                mk_op(1, 3, RegisterOperandAccess::Def),
            ],
        )];
        fn_two_loops.blocks =
            SelectedBlocks::from(vec![fn_two_loops.blocks[0].clone(), second_block]);
        fn_two_loops
            .memory_accesses
            .push(selected_instructions::SelectedMemoryAccess {
                instruction: SelectedInstructionId(40),
                origin: SelectedMemoryAccessOrigin::Block(sb0),
                place: PlaceId::new(10).unwrap(),
                role: SelectedMemoryAccessRole::WriteLocal { slot: slot_a },
                byte_offset: 0,
                byte_count: 8,
            });
        let mut scratch = LoopWriteScratch::new();
        let s0 = analyze_loop_writes_with_scratch(
            &fn_two_loops,
            &[0],
            &empty_origins,
            &mut scratch,
            false,
        );
        assert!(s0.has_any_write && s0.written_locals.contains(&slot_a));
        let s1 = analyze_loop_writes_with_scratch(
            &fn_two_loops,
            &[1],
            &empty_origins,
            &mut scratch,
            false,
        );
        assert!(
            !s1.has_any_write
                && !s1.written_locals.contains(&slot_a)
                && s1.written_places.is_empty()
        );
    }

    #[test]
    fn hoist_loop_invariants_prunes_cse_memory_accesses_and_guards_settlements_and_spills() {
        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let load_key = keys.load64.expect("x86_64 load64");
        let load_row = env.constraint(load_key).unwrap();
        let add_key = keys.add_i64;
        let add_row = env.constraint(add_key).unwrap();
        let jump_key = keys.jump;
        let br_key = keys.conditional_branch;
        let br_row = env.constraint(br_key).unwrap();
        let ret_key = keys.return_unit;
        let gpr_class = load_row.operands[0].class;
        let vec_class = env
            .constraint(keys.packed_load_128.expect("packed_load_128"))
            .unwrap()
            .operands[1]
            .class;
        let place_ro = PlaceId::new(1).unwrap();
        let ty_id = StructuralTypeId::new(1).unwrap();
        let i64_ty =
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("i64 type"));
        let shape = ValueShape {
            class: ValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        let param_ro = LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place: place_ro,
                position: 0,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            },
            target: TargetStructuralParameter {
                place: place_ro,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                projected_qualifications: vec![],
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![],
                },
            },
        };
        let ro_ptr = VirtualRegisterId(1);
        let ld_a = VirtualRegisterId(2);
        let ld_dup = VirtualRegisterId(3);
        let sum = VirtualRegisterId(4);

        let make_settlement = |block: SelectedBlockId, instruction_index: u32| {
            selected_instructions::SelectedBoundarySettlement {
                block,
                instruction_index,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: EdgeId::new(1).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: ValueId::new(1).unwrap(),
                    },
            }
        };

        let make_func = |settled_block: Option<SelectedBlockId>, spill_dup: bool| {
            let body = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(10),
                    kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                    constraint: load_key,
                    operands: make_operands(load_row, &[ro_ptr, ld_a]).into(),
                    implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (load_row.implicit_defs.as_slice()).into(),
                    clobbers: (load_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(11),
                    kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                    constraint: load_key,
                    operands: make_operands(load_row, &[ro_ptr, ld_dup]).into(),
                    implicit_uses: (load_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (load_row.implicit_defs.as_slice()).into(),
                    clobbers: (load_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(12),
                    kind: SelectedInstructionKind::WrappingAddI64,
                    constraint: add_key,
                    operands: make_operands(add_row, &[ld_a, ld_dup, sum]).into(),
                    implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                    clobbers: (add_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let mk_vreg = |id: VirtualRegisterId, inst_id: u32| VirtualRegister {
                id,
                class: gpr_class,
                scalar_type: i64_ty,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(inst_id),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            };
            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance {
                        operations: vec![],
                        edges: vec![],
                    },
                    structural: Some(LegalizedStructuralContract {
                        result: None,
                        structural_types: vec![].into(),
                        parameters: vec![param_ro.clone()],
                        structural_places: vec![],
                        entry_claims: vec![],
                        block_entry_claims: Vec::new(),
                        published_service_ceiling: vec![],
                    }),
                    local_storage_slots: if spill_dup {
                        vec![selected_instructions::SelectedLocalStorageSlot {
                            id: LocalStorageSlotId::Spill { register: ld_dup },
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(
                                LocalStorageSlotId::Spill { register: ld_dup },
                            ),
                        }]
                    } else {
                        vec![]
                    },
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![
                        selected_instructions::SelectedMemoryAccess {
                            instruction: SelectedInstructionId(10),
                            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                            place: place_ro,
                            byte_offset: 0,
                            byte_count: 8,
                            role: SelectedMemoryAccessRole::ReadReturnedView {
                                producer: OperationId::new(1).unwrap(),
                            },
                        },
                        selected_instructions::SelectedMemoryAccess {
                            instruction: SelectedInstructionId(11),
                            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                            place: place_ro,
                            byte_offset: 0,
                            byte_count: 8,
                            role: SelectedMemoryAccessRole::ReadReturnedView {
                                producer: OperationId::new(2).unwrap(),
                            },
                        },
                    ],
                    boundary_settlements: settled_block
                        .into_iter()
                        .map(|b| make_settlement(b, 0))
                        .collect(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: ro_ptr,
                            class: gpr_class,
                            scalar_type: i64_ty,
                            origin: VirtualRegisterOrigin::StructuralParameter {
                                place: place_ro,
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        mk_vreg(ld_a, 10),
                        mk_vreg(ld_dup, 11),
                        mk_vreg(sum, 12),
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Jump {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::Jump,
                                constraint: jump_key,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            successor: SelectedSuccessor {
                                block: SelectedBlockId(1),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(2).unwrap(),
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                structural_case: None,
                                bindings: vec![],
                                structural_bindings: vec![],
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: body,
                        terminator: SelectedTerminator::ConditionalBranch {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(20),
                                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                                constraint: br_key,
                                operands: Default::default(),
                                implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                                clobbers: (br_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_nonzero: SelectedSuccessor {
                                block: SelectedBlockId(1),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(2).unwrap(),
                                psi_edge: Some(EdgeId::new(2).unwrap()),
                                structural_case: None,
                                bindings: vec![],
                                structural_bindings: vec![],
                                work: vec![],
                            },
                            when_zero: SelectedSuccessor {
                                block: SelectedBlockId(2),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(3).unwrap(),
                                psi_edge: Some(EdgeId::new(3).unwrap()),
                                structural_case: None,
                                bindings: vec![],
                                structural_bindings: vec![],
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(30),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: ret_key,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(4).unwrap(),
                        },
                    },
                ]),
            }
        };

        // Positive twin: first Load64 hoists and updates origin; duplicate Load64 is CSE-deleted
        // and its dangling SelectedMemoryAccess record is pruned.
        let mut plain = make_func(None, false);
        assert!(hoist_loop_invariants(
            &mut plain,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert_eq!(plain.memory_accesses.len(), 1);
        assert_eq!(
            plain.memory_accesses[0].instruction,
            SelectedInstructionId(10)
        );
        assert_eq!(
            plain.memory_accesses[0].origin,
            SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap())
        );

        // Negative twin A: settled preheader must not receive hoisted instructions.
        let mut settled_pre = make_func(Some(SelectedBlockId(0)), false);
        assert!(!hoist_loop_invariants(
            &mut settled_pre,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert!(settled_pre.blocks[0].instructions.is_empty());

        // Negative twin B: settled loop block must not lose hoisted instructions.
        let mut settled_loop = make_func(Some(SelectedBlockId(1)), false);
        assert!(!hoist_loop_invariants(
            &mut settled_loop,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert_eq!(settled_loop.blocks[1].instructions.len(), 3);

        // Negative twin C: spill-referenced duplicate load destination must not be CSE-deleted.
        let mut spilled = make_func(None, true);
        assert!(hoist_loop_invariants(
            &mut spilled,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert!(
            spilled
                .blocks
                .iter()
                .flat_map(|b| b.instructions.iter())
                .any(|inst| inst.id == SelectedInstructionId(11)),
            "spill-referenced Load64(11) must remain defined rather than being CSE-deleted"
        );
        assert_eq!(spilled.memory_accesses.len(), 2);
    }

    #[test]
    fn licm_guards_provenance_transfer_across_obligation_and_crash_barriers() {
        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let mat_key = keys.materialize_i64;
        let mat_row = env.constraint(mat_key).unwrap();
        let cmp_zero_key = keys.compare_i64_zero;
        let cmp_zero_row = env.constraint(cmp_zero_key).unwrap();
        let jump_key = keys.jump;
        let br_key = keys.conditional_branch;
        let br_row = env.constraint(br_key).unwrap();
        let ret_key = keys.return_unit;
        let vec_class = env
            .constraint(keys.packed_add_i16x8_reg.unwrap())
            .unwrap()
            .operands[2]
            .class;
        let gpr_class = mat_row.operands[0].class;
        let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
            SelectedOperand {
                operand: row.operands[idx].operand,
                virtual_register: vreg,
                access: row.operands[idx].access,
                class: row.operands[idx].class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }
        };

        let make_func = |with_later_obligation_barrier: bool, unclaimed_work: bool| {
            let op_id = OperationId::new(7).unwrap();
            let mut mat_prov = SelectedInstructionProvenance::default();
            if !unclaimed_work {
                mat_prov.operations.push(op_id);
            }
            mat_prov
                .work
                .push(operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                    units: 1,
                });
            let mut cmp_prov = SelectedInstructionProvenance::default();
            if with_later_obligation_barrier {
                cmp_prov
                    .obligations
                    .push(semantic_vocabulary::ObligationId::new(1).unwrap());
            }

            let v_const = VirtualRegisterId(0);
            let body = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(10),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(42),
                    },
                    constraint: mat_key,
                    operands: (vec![op_from(mat_row, 0, v_const)]).into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: mat_prov,
                },
                SelectedInstruction {
                    id: SelectedInstructionId(11),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: cmp_zero_key,
                    operands: (vec![op_from(cmp_zero_row, 0, v_const)]).into(),
                    implicit_uses: (cmp_zero_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_zero_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_zero_row.clobbers.as_slice()).into(),
                    provenance: cmp_prov,
                },
            ];
            let vregs = vec![VirtualRegister {
                id: v_const,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(10),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            }];

            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Jump {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::Jump,
                                constraint: jump_key,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            successor: SelectedSuccessor {
                                block: SelectedBlockId(1),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(2).unwrap(),
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                structural_case: None,
                                bindings: vec![],
                                structural_bindings: vec![],
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: body,
                        terminator: SelectedTerminator::ConditionalBranch {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(2),
                                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                                constraint: br_key,
                                operands: Default::default(),
                                implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_nonzero: SelectedSuccessor {
                                block: SelectedBlockId(1),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(2).unwrap(),
                                psi_edge: Some(EdgeId::new(2).unwrap()),
                                structural_case: None,
                                bindings: vec![],
                                structural_bindings: vec![],
                                work: vec![],
                            },
                            when_zero: SelectedSuccessor {
                                block: SelectedBlockId(2),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(3).unwrap(),
                                psi_edge: Some(EdgeId::new(3).unwrap()),
                                structural_case: None,
                                bindings: vec![],
                                structural_bindings: vec![],
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(3),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: ret_key,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(4).unwrap(),
                        },
                    },
                ]),
            }
        };

        // Positive twin: clean work-bearing MaterializeI64 hoists and transfers work to terminator.
        let mut clean = make_func(false, false);
        assert!(hoist_loop_invariants(
            &mut clean,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert_eq!(clean.blocks[0].instructions.len(), 1);
        let term_prov = &terminator_instruction(&clean.blocks[1].terminator).provenance;
        assert!(term_prov.work_settles_only_claimed_sites());
        assert_eq!(term_prov.work.len(), 1);

        // Negative twin 1: later obligation-bearing instruction blocks transferring work past it.
        let mut barred = make_func(true, false);
        assert!(!hoist_loop_invariants(
            &mut barred,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert!(barred.blocks[0].instructions.is_empty());

        // Negative twin 2: unclaimed work settlement on instruction blocks hoisting.
        let mut unclaimed = make_func(false, true);
        assert!(!hoist_loop_invariants(
            &mut unclaimed,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert!(unclaimed.blocks[0].instructions.is_empty());

        // Negative twin 3: later instruction carrying `inlined_obligations` blocks transferring
        // hoisted work to the terminator.
        let mut inlined_barred = make_func(false, false);
        inlined_barred.blocks[1].instructions[1]
            .provenance
            .push_inlined_obligation(
                MachineId::new(9).unwrap(),
                semantic_vocabulary::ObligationId::new(2).unwrap(),
            );
        assert!(!hoist_loop_invariants(
            &mut inlined_barred,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert!(inlined_barred.blocks[0].instructions.is_empty());

        // Negative twin 4: later trapping instruction (`ExactRemainderI64`) blocks transferring
        // hoisted work to the terminator.
        let mut trap_barred = make_func(false, false);
        let add_row = env.constraint(keys.add_i64).unwrap();
        trap_barred.blocks[1].instructions.insert(
            1,
            SelectedInstruction {
                id: SelectedInstructionId(12),
                kind: SelectedInstructionKind::ExactRemainderI64 {
                    obligation: semantic_vocabulary::ObligationId::new(3).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [1; 32],
                    ),
                },
                constraint: keys.add_i64,
                operands: (vec![
                    op_from(add_row, 0, VirtualRegisterId(0)),
                    op_from(add_row, 1, VirtualRegisterId(0)),
                    op_from(add_row, 2, VirtualRegisterId(0)),
                ])
                .into(),
                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                clobbers: (add_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        );
        assert!(!hoist_loop_invariants(
            &mut trap_barred,
            &env,
            vec_class,
            |_| 0,
            |_| false
        ));
        assert!(trap_barred.blocks[0].instructions.is_empty());
    }

    #[test]
    fn loop_scalar_promotion_guards_structural_exit_bindings_obligations_and_invariant_params() {
        let env =
            register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
                .unwrap();
        let keys = env.selected_keys();
        let load64_key = keys.load64.unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_key = keys.store.unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let add_imm_key = keys.add_i64_immediate;
        let add_imm_row = env.constraint(add_imm_key).unwrap();
        let cmp_zero_key = keys.compare_i64_zero;
        let cmp_zero_row = env.constraint(cmp_zero_key).unwrap();
        let jump_key = keys.jump;
        let br_key = keys.conditional_branch;
        let br_row = env.constraint(br_key).unwrap();
        let ret_key = keys.return_unit;
        let vec_class = env
            .constraint(keys.packed_load_128.unwrap())
            .unwrap()
            .operands[1]
            .class;
        let gpr_class = load64_row.operands[0].class;
        let u64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
            SelectedOperand {
                operand: row.operands[idx].operand,
                virtual_register: vreg,
                access: row.operands[idx].access,
                class: row.operands[idx].class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }
        };

        let place_mut = PlaceId::new(1).unwrap();
        let place_exit_param = PlaceId::new(2).unwrap();
        let ty_struct = StructuralTypeId::new(1).unwrap();
        let dst_slot = LocalStorageSlotId::Structural {
            place: place_exit_param,
            operation: OperationId::new(1).unwrap(),
        };
        let shape = ValueShape {
            class: ValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        let param_mut = LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place: place_mut,
                position: 0,
                structural_type: ty_struct,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::MutableBorrow,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            },
            target: TargetStructuralParameter {
                place: place_mut,
                structural_type: ty_struct,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::MutableBorrow,
                projected_qualifications: vec![],
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![],
                },
            },
        };

        let build_func = |with_exit_structural_binding: bool,
                          with_store_obligation: bool,
                          via_header_param: bool| {
            let root_ptr = VirtualRegisterId(0);
            let header_ptr = VirtualRegisterId(1);
            let active_ptr = if via_header_param {
                header_ptr
            } else {
                root_ptr
            };
            let loaded = VirtualRegisterId(2);
            let incremented = VirtualRegisterId(3);
            let mut store_prov = SelectedInstructionProvenance::default();
            if with_store_obligation {
                store_prov
                    .obligations
                    .push(semantic_vocabulary::ObligationId::new(1).unwrap());
            }

            let pre_bindings = if via_header_param {
                vec![selected_instructions::SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: semantic_vocabulary::ValueId::new(1).unwrap(),
                        parameter: semantic_vocabulary::ValueId::new(2).unwrap(),
                        scalar_type: u64_ty(),
                    },
                    transport: selected_instructions::SelectedValueTransport::Registers {
                        argument: root_ptr,
                        parameter: header_ptr,
                    },
                }]
            } else {
                vec![]
            };
            let back_bindings = if via_header_param {
                vec![selected_instructions::SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: semantic_vocabulary::ValueId::new(2).unwrap(),
                        parameter: semantic_vocabulary::ValueId::new(2).unwrap(),
                        scalar_type: u64_ty(),
                    },
                    transport: selected_instructions::SelectedValueTransport::Registers {
                        argument: header_ptr,
                        parameter: header_ptr,
                    },
                }]
            } else {
                vec![]
            };
            let exit_structural_bindings = if with_exit_structural_binding {
                vec![selected_instructions::SelectedStructuralBinding {
                    semantic: operation_operands::values::AbstractStructuralBinding {
                        parameter: place_exit_param,
                        argument: terminal_psi::StructuralArgument::whole(
                            place_mut,
                            StructuralAccess::MutableBorrow,
                        ),
                    },
                    transport: selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: active_ptr,
                        source_byte_offset: 0,
                        destination: dst_slot,
                        byte_size: 8,
                        alignment: 8,
                    },
                    source_indices: vec![],
                }]
            } else {
                vec![]
            };

            let mut vregs = vec![
                VirtualRegister {
                    id: root_ptr,
                    class: gpr_class,
                    scalar_type: u64_ty(),
                    origin: VirtualRegisterOrigin::StructuralParameter {
                        place: place_mut,
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: loaded,
                    class: gpr_class,
                    scalar_type: u64_ty(),
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(10),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: incremented,
                    class: gpr_class,
                    scalar_type: u64_ty(),
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(11),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            if via_header_param {
                vregs.push(VirtualRegister {
                    id: header_ptr,
                    class: gpr_class,
                    scalar_type: u64_ty(),
                    origin: VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(1),
                        parameter_index: 0,
                        source_value: semantic_vocabulary::ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }

            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: Some(LegalizedStructuralContract {
                        result: None,
                        structural_types: vec![].into(),
                        parameters: vec![param_mut.clone()],
                        structural_places: vec![],
                        entry_claims: vec![],
                        block_entry_claims: Vec::new(),
                        published_service_ceiling: vec![],
                    }),
                    local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                        id: dst_slot,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(dst_slot),
                    }],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Jump {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::Jump,
                                constraint: jump_key,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            successor: SelectedSuccessor {
                                block: SelectedBlockId(1),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(2).unwrap(),
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                structural_case: None,
                                bindings: pre_bindings,
                                structural_bindings: vec![],
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![
                            SelectedInstruction {
                                id: SelectedInstructionId(10),
                                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                                constraint: load64_key,
                                operands: (vec![
                                    op_from(load64_row, 0, active_ptr),
                                    op_from(load64_row, 1, loaded),
                                ])
                                .into(),
                                implicit_uses: (load64_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (load64_row.implicit_defs.as_slice()).into(),
                                clobbers: (load64_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            SelectedInstruction {
                                id: SelectedInstructionId(11),
                                kind: SelectedInstructionKind::WrappingAddI64Immediate {
                                    offset: 1,
                                },
                                constraint: add_imm_key,
                                operands: (vec![
                                    op_from(add_imm_row, 0, loaded),
                                    op_from(add_imm_row, 1, incremented),
                                ])
                                .into(),
                                implicit_uses: (add_imm_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (add_imm_row.implicit_defs.as_slice()).into(),
                                clobbers: (add_imm_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            SelectedInstruction {
                                id: SelectedInstructionId(12),
                                kind: SelectedInstructionKind::Store {
                                    byte_offset: 0,
                                    byte_size: 8,
                                },
                                constraint: store_key,
                                operands: (vec![
                                    op_from(store_row, 0, active_ptr),
                                    op_from(store_row, 1, incremented),
                                ])
                                .into(),
                                implicit_uses: (store_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (store_row.implicit_defs.as_slice()).into(),
                                clobbers: (store_row.clobbers.as_slice()).into(),
                                provenance: store_prov,
                            },
                            SelectedInstruction {
                                id: SelectedInstructionId(13),
                                kind: SelectedInstructionKind::CompareI64Zero,
                                constraint: cmp_zero_key,
                                operands: (vec![op_from(cmp_zero_row, 0, incremented)]).into(),
                                implicit_uses: (cmp_zero_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (cmp_zero_row.implicit_defs.as_slice()).into(),
                                clobbers: (cmp_zero_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                        ],
                        terminator: SelectedTerminator::ConditionalBranch {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(2),
                                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                                constraint: br_key,
                                operands: Default::default(),
                                implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_nonzero: SelectedSuccessor {
                                block: SelectedBlockId(1),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(2).unwrap(),
                                psi_edge: Some(EdgeId::new(2).unwrap()),
                                structural_case: None,
                                bindings: back_bindings,
                                structural_bindings: vec![],
                                work: vec![],
                            },
                            when_zero: SelectedSuccessor {
                                block: SelectedBlockId(2),
                                role: SelectedSuccessorRole::Semantic,
                                source_target: BlockId::new(3).unwrap(),
                                psi_edge: Some(EdgeId::new(3).unwrap()),
                                structural_case: None,
                                bindings: vec![],
                                structural_bindings: exit_structural_bindings,
                                work: vec![],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: vec![],
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(3),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: ret_key,
                                operands: Default::default(),
                                implicit_uses: Default::default(),
                                implicit_defs: Default::default(),
                                clobbers: Default::default(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(4).unwrap(),
                        },
                    },
                ]),
            }
        };

        // Case 1: exit edge with structural binding MUST split into an EdgeTransfer block so
        // writeback stores execute BEFORE the structural binding rather than prepending to exit.
        let mut with_sb = build_func(true, false, false);
        assert!(hoist_loop_invariants(
            &mut with_sb,
            &env,
            vec_class,
            |_| 8,
            |_| false,
        ));
        assert_eq!(
            with_sb.blocks.len(),
            4,
            "structural-binding exit edge must split into a writeback EdgeTransfer block"
        );
        assert!(
            with_sb.blocks[2].instructions.is_empty(),
            "writeback store must not be prepended after the exit edge's structural binding"
        );
        assert!(
            with_sb.blocks[3]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. })),
            "split EdgeTransfer block must hold the writeback Store before forwarding structural_bindings"
        );
        let wb_succ = &terminator_successors(&with_sb.blocks[3].terminator)[0];
        assert_eq!(wb_succ.structural_bindings.len(), 1);

        // Case 2: obligation-bearing Store must disqualify loop scalar promotion.
        let mut with_obl = build_func(false, true, false);
        assert!(!hoist_loop_invariants(
            &mut with_obl,
            &env,
            vec_class,
            |_| 8,
            |_| false,
        ));
        assert!(with_obl.blocks[0].instructions.is_empty());

        // Case 3: invariant header BlockParameter carrying `@mutable` struct pointer propagates
        // into `loop_ptr_origins` and promotes cleanly.
        let mut via_param = build_func(false, false, true);
        assert!(hoist_loop_invariants(
            &mut via_param,
            &env,
            vec_class,
            |_| 8,
            |_| false,
        ));
        assert!(
            via_param.blocks[0].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Load64 { byte_offset: 0 }
            )),
            "invariant header parameter pointer must promote preheader Load64"
        );

        // Case 4: Store carrying `inlined_obligations` must disqualify loop scalar promotion.
        let mut with_inlined_obl = build_func(false, false, false);
        let store_inst = with_inlined_obl.blocks[1]
            .instructions
            .iter_mut()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. }))
            .expect("loop body store");
        store_inst.provenance.push_inlined_obligation(
            MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(4).unwrap(),
        );
        assert!(
            !hoist_loop_invariants(&mut with_inlined_obl, &env, vec_class, |_| 8, |_| false),
            "Store carrying inlined_obligations must disqualify loop scalar promotion"
        );
        assert!(with_inlined_obl.blocks[0].instructions.is_empty());

        // Case 5: Store carrying an obligation-bearing write role (`WriteByteSpan`)
        // must disqualify loop scalar promotion.
        let mut with_obl_write = build_func(false, false, false);
        let store_id = with_obl_write.blocks[1]
            .instructions
            .iter()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. }))
            .expect("loop body store")
            .id;
        Arc::make_mut(&mut with_obl_write.contracts)
            .memory_accesses
            .push(selected_instructions::SelectedMemoryAccess {
                instruction: store_id,
                origin: selected_instructions::SelectedMemoryAccessOrigin::Block(
                    BlockId::new(2).unwrap(),
                ),
                place: PlaceId::new(1).unwrap(),
                byte_offset: 0,
                byte_count: 8,
                role: SelectedMemoryAccessRole::WriteByteSpan {
                    length: ValueId::new(1).unwrap(),
                    obligation: semantic_vocabulary::ObligationId::new(5).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [2; 32],
                    ),
                },
            });
        assert!(
            !hoist_loop_invariants(&mut with_obl_write, &env, vec_class, |_| 8, |_| false),
            "Store with obligation write role must disqualify loop scalar promotion"
        );
        assert!(with_obl_write.blocks[0].instructions.is_empty());

        // Case 6: `CopyBytes` touching a tracked local and an untracked pointer must disqualify
        // the promoted `@mutable` structural parameter rather than ignoring the second endpoint.
        let mut with_copy_bytes = build_func(false, false, false);
        let copy_bytes_key = keys
            .for_semantic(selected_instructions::MachineSemanticKind::CopyBytes)
            .unwrap();
        let copy_bytes_row = env.constraint(copy_bytes_key).unwrap();
        let local_slot = LocalStorageSlotId::Structural {
            place: PlaceId::new(99).unwrap(),
            operation: OperationId::new(99).unwrap(),
        };
        let v_local_ptr = VirtualRegisterId(50);
        let v_untracked_ptr = VirtualRegisterId(51);
        let v_len = VirtualRegisterId(52);
        let contracts_mut = Arc::make_mut(&mut with_copy_bytes.contracts);
        contracts_mut
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: local_slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
            });
        contracts_mut.virtual_registers.extend([
            VirtualRegister {
                id: v_local_ptr,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(80),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_untracked_ptr,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(99).unwrap(),
                    parameter_index: 5,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_len,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(81),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ]);
        let fa_key = keys.frame_address.unwrap();
        let fa_row = env.constraint(fa_key).unwrap();
        with_copy_bytes.blocks[0]
            .instructions
            .push(SelectedInstruction {
                id: SelectedInstructionId(80),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: (vec![op_from(fa_row, 0, v_local_ptr)]).into(),
                implicit_uses: (fa_row.implicit_uses.as_slice()).into(),
                implicit_defs: (fa_row.implicit_defs.as_slice()).into(),
                clobbers: (fa_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            });
        with_copy_bytes.blocks[1]
            .instructions
            .push(SelectedInstruction {
                id: SelectedInstructionId(82),
                kind: SelectedInstructionKind::CopyBytes,
                constraint: copy_bytes_key,
                operands: (vec![
                    op_from(copy_bytes_row, 0, v_untracked_ptr),
                    op_from(copy_bytes_row, 1, v_local_ptr),
                    op_from(copy_bytes_row, 2, v_len),
                ])
                .into(),
                implicit_uses: (copy_bytes_row.implicit_uses.as_slice()).into(),
                implicit_defs: (copy_bytes_row.implicit_defs.as_slice()).into(),
                clobbers: (copy_bytes_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            });
        assert!(
            !hoist_loop_invariants(&mut with_copy_bytes, &env, vec_class, |_| 8, |_| false),
            "CopyBytes with an untracked endpoint must disqualify structural parameter promotion"
        );

        // Case 6: critical exit edge targeting an existing `EdgeTransfer` block must NOT split
        // into an illegal `EdgeTransfer -> EdgeTransfer` chain.
        let mut with_edge_transfer_exit = build_func(true, false, false);
        let orig_exit_origin = SelectedBlockOrigin::EdgeTransfer {
            edge: EdgeId::new(3).unwrap(),
            target: BlockId::new(3).unwrap(),
        };
        with_edge_transfer_exit.blocks[2].origin = orig_exit_origin;
        assert!(
            !hoist_loop_invariants(
                &mut with_edge_transfer_exit,
                &env,
                vec_class,
                |_| 8,
                |_| false
            ),
            "critical exit edge targeting an EdgeTransfer block must refuse scalar promotion"
        );

        // Case 7: escaped `@mutable` structural parameter (derived via WrappingAddI64 with a
        // loop-variant offset and read through a sub-place memory_accesses row) must refuse
        // loop scalar promotion.
        let mut with_escaped_mut = build_func(false, false, false);
        let add_reg_key = keys.add_i64;
        let add_reg_row = env.constraint(add_reg_key).unwrap();
        let derived_ptr = VirtualRegisterId(61);
        let aliased_load = VirtualRegisterId(62);
        let contracts_mut = Arc::make_mut(&mut with_escaped_mut.contracts);
        contracts_mut.virtual_registers.extend([
            VirtualRegister {
                id: derived_ptr,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(60),
                    operand: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: aliased_load,
                class: gpr_class,
                scalar_type: u64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(61),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ]);
        contracts_mut
            .memory_accesses
            .push(selected_instructions::SelectedMemoryAccess {
                instruction: SelectedInstructionId(61),
                origin: selected_instructions::SelectedMemoryAccessOrigin::Block(
                    BlockId::new(2).unwrap(),
                ),
                place: PlaceId::new(777).unwrap(),
                byte_offset: 0,
                byte_count: 8,
                role: selected_instructions::SelectedMemoryAccessRole::ReadPlace,
            });
        with_escaped_mut.blocks[1].instructions.insert(
            3,
            SelectedInstruction {
                id: SelectedInstructionId(60),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: add_reg_key,
                operands: (vec![
                    op_from(add_reg_row, 0, VirtualRegisterId(0)),
                    op_from(add_reg_row, 1, VirtualRegisterId(3)),
                    op_from(add_reg_row, 2, derived_ptr),
                ])
                .into(),
                implicit_uses: (add_reg_row.implicit_uses.as_slice()).into(),
                implicit_defs: (add_reg_row.implicit_defs.as_slice()).into(),
                clobbers: (add_reg_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        );
        with_escaped_mut.blocks[1].instructions.insert(
            4,
            SelectedInstruction {
                id: SelectedInstructionId(61),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: (vec![
                    op_from(load64_row, 0, derived_ptr),
                    op_from(load64_row, 1, aliased_load),
                ])
                .into(),
                implicit_uses: (load64_row.implicit_uses.as_slice()).into(),
                implicit_defs: (load64_row.implicit_defs.as_slice()).into(),
                clobbers: (load64_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        );
        assert!(
            !hoist_loop_invariants(&mut with_escaped_mut, &env, vec_class, |_| 8, |_| false),
            "escaped @mutable structural parameter must refuse loop scalar promotion"
        );

        // Case 8: loop-internal `structural_bindings` reading the promoted `@mutable` parameter
        // via `WholeValue` must disqualify promotion (no writeback runs on backedges).
        let mut with_internal_sb = build_func(false, false, false);
        if let SelectedTerminator::ConditionalBranch { when_nonzero, .. } =
            &mut with_internal_sb.blocks[1].terminator
        {
            when_nonzero.structural_bindings.push(
                selected_instructions::SelectedStructuralBinding {
                    semantic: operation_operands::values::AbstractStructuralBinding {
                        parameter: place_exit_param,
                        argument: terminal_psi::StructuralArgument::whole(
                            place_mut,
                            StructuralAccess::MutableBorrow,
                        ),
                    },
                    transport: selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: VirtualRegisterId(0),
                        source_byte_offset: 0,
                        destination: dst_slot,
                        byte_size: 8,
                        alignment: 8,
                    },
                    source_indices: vec![],
                },
            );
        }
        assert!(
            !hoist_loop_invariants(&mut with_internal_sb, &env, vec_class, |_| 8, |_| false),
            "loop-internal WholeValue structural binding reading promoted param must disqualify promotion"
        );

        // Case 9: `early_clobber` operand on the loop load must disqualify promotion.
        let mut with_early_clobber = build_func(false, false, false);
        with_early_clobber.blocks[1].instructions[0].operands[1].early_clobber = true;
        assert!(
            !hoist_loop_invariants(&mut with_early_clobber, &env, vec_class, |_| 8, |_| false),
            "early_clobber load operand must disqualify loop scalar promotion"
        );
    }
}
