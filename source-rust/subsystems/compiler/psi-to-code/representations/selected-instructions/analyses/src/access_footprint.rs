// Backing-storage provenance (`AccessFootprint`) and affine/strided disjointness
// analysis for counted loops over `SelectedFunction`.
//
// Mechanism:
// We trace memory-accessing instructions in a counted loop back to their
// backing storage roots (`StorageRootId`) using Stage-03 structural contracts,
// `SelectedMemoryAccess` records, `VirtualRegisterOrigin`, and frame slots —
// never reconstructing ownership from raw machine addresses. Loop-carried
// induction variables (both scalar index induction and pointer induction across
// `latch -> header` edge bindings) and intra-loop affine address arithmetic
// (`AddressOffset`, `WrappingAddI64Immediate`, `ExactAddI64Immediate`,
// `AddShiftedLeftI64`, `ShiftLeftI64Immediate`, scaled indexed loads/stores)
// produce an `AffineByteOffset { base_offset, stride, symbolic_stride }` per
// access alongside its `StorageVersionId`, byte `width`, and `AccessKind`.
//
// Fail-closed invariant:
// Any memory access whose storage root or affine displacement cannot be proven
// is recorded in `LoopAccessFootprints::unresolved`. Disjointness queries
// refuse unknown strides, differing strides, zero widths, unproved roots, or
// non-exclusive distinct structural parameters whenever at least one access
// writes.

use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlockId, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedValueTransport, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_successors,
};
use semantic_vocabulary::{IntegerValue, PlaceId};
use target_vocabulary::LegalizedStructuralContract;
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};

/// Identifies the backing storage root of a memory access.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StorageRootId {
    StructuralParameter(PlaceId),
    DeclaredPlace(PlaceId),
    LocalStorageSlot(LocalStorageSlotId),
    FrameStorageSlot(FrameStorageSlotId),
}

/// Monotonic storage epoch observed by a memory access within a loop body.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct StorageVersionId(pub u32);

/// Affine byte displacement from a `StorageRootId` across iterations `k = 0, 1, ...`
/// of a counted loop: `offset(k) = base_offset + k * stride` (or `symbolic_stride`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AffineByteOffset {
    /// Constant byte displacement from the storage root at iteration 0.
    pub base_offset: i64,
    /// Constant per-iteration byte stride (`Some(0)` if loop-invariant, `None` if runtime/unknown).
    pub stride: Option<i64>,
    /// Optional loop-invariant register holding a runtime per-iteration byte stride
    /// (e.g. 2D row stride in strided pointer-inducted loops).
    pub symbolic_stride: Option<VirtualRegisterId>,
}

impl AffineByteOffset {
    pub const fn invariant(base_offset: i64) -> Self {
        Self {
            base_offset,
            stride: Some(0),
            symbolic_stride: None,
        }
    }

    pub const fn strided(base_offset: i64, stride: i64) -> Self {
        Self {
            base_offset,
            stride: Some(stride),
            symbolic_stride: None,
        }
    }

    pub const fn symbolic(base_offset: i64, symbolic_stride: VirtualRegisterId) -> Self {
        Self {
            base_offset,
            stride: None,
            symbolic_stride: Some(symbolic_stride),
        }
    }

    pub fn offset_by(self, delta: i64) -> Option<Self> {
        Some(Self {
            base_offset: self.base_offset.checked_add(delta)?,
            stride: self.stride,
            symbolic_stride: self.symbolic_stride,
        })
    }
}

/// Direction of a memory access.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AccessKind {
    Read,
    Write,
    ReadWrite,
}

impl AccessKind {
    pub const fn is_write(self) -> bool {
        match self {
            Self::Read => false,
            Self::Write | Self::ReadWrite => true,
        }
    }
}

/// Proven backing-storage footprint of one memory-accessing instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AccessFootprint {
    pub instruction: SelectedInstructionId,
    pub root: StorageRootId,
    pub storage_version: StorageVersionId,
    pub displacement: AffineByteOffset,
    pub width: u32,
    pub access: AccessKind,
}

/// A memory-accessing instruction whose backing-storage root or affine offset
/// could not be proven; callers must treat any unresolved access fail-closed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct UnresolvedMemoryAccess {
    pub instruction: SelectedInstructionId,
    pub access: AccessKind,
}

/// Complete provenance report for memory accesses in a counted loop body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoopAccessFootprints {
    pub footprints: Vec<AccessFootprint>,
    pub unresolved: Vec<UnresolvedMemoryAccess>,
}

impl LoopAccessFootprints {
    /// Returns `true` iff every memory access in the loop resolved to a proven footprint.
    pub fn is_complete(&self) -> bool {
        self.unresolved.is_empty()
    }

    /// Returns `true` iff all accesses resolved AND every pair involving at least one
    /// write (including self-dependence of a write across iterations) is proven disjoint
    /// across iterations.
    pub fn all_write_conflicts_disjoint_across_iterations(
        &self,
        structural: Option<&LegalizedStructuralContract>,
    ) -> bool {
        if !self.unresolved.is_empty() {
            return false;
        }
        for (left_index, left) in self.footprints.iter().enumerate() {
            if left.access.is_write()
                && !footprints_disjoint_across_iterations(left, left, structural)
            {
                return false;
            }
            for right in &self.footprints[left_index + 1..] {
                if (left.access.is_write() || right.access.is_write())
                    && !footprints_disjoint_across_iterations(left, right, structural)
                {
                    return false;
                }
            }
        }
        true
    }
}

/// Returns `true` iff `left` and `right` are proven non-conflicting within the
/// same iteration `k`. Read-read pairs never conflict. Refuses fail-closed on
/// unknown strides, differing strides, zero widths, or unproved root disjointness.
pub fn footprints_disjoint_same_iteration(
    left: &AccessFootprint,
    right: &AccessFootprint,
    structural: Option<&LegalizedStructuralContract>,
) -> bool {
    if !left.access.is_write() && !right.access.is_write() {
        return true;
    }
    if left.width == 0 || right.width == 0 {
        return false;
    }
    if left.root != right.root {
        return roots_proven_disjoint(left.root, left.access, right.root, right.access, structural);
    }
    // Same root: both accesses must move in lockstep (identical known stride or
    // identical symbolic stride register) so the relative byte separation is invariant.
    let same_lockstep = match (
        left.displacement.stride,
        right.displacement.stride,
        left.displacement.symbolic_stride,
        right.displacement.symbolic_stride,
    ) {
        (Some(left_stride), Some(right_stride), None, None) => left_stride == right_stride,
        (None, None, Some(left_sym), Some(right_sym)) => left_sym == right_sym,
        _ => false,
    };
    if !same_lockstep {
        return false;
    }
    let left_start = i128::from(left.displacement.base_offset);
    let left_end = left_start + i128::from(left.width);
    let right_start = i128::from(right.displacement.base_offset);
    let right_end = right_start + i128::from(right.width);
    left_end <= right_start || right_end <= left_start
}

/// Returns `true` iff `left` at iteration `k1` and `right` at iteration `k2` are
/// proven non-conflicting for all iterations (and for `k1 != k2` when `left` and
/// `right` are the same instruction). Refuses fail-closed on unknown/symbolic or
/// differing strides, zero stride on the same root, zero widths, or unproved roots.
pub fn footprints_disjoint_across_iterations(
    left: &AccessFootprint,
    right: &AccessFootprint,
    structural: Option<&LegalizedStructuralContract>,
) -> bool {
    if !left.access.is_write() && !right.access.is_write() {
        return true;
    }
    if left.width == 0 || right.width == 0 {
        return false;
    }
    if left.root != right.root {
        return roots_proven_disjoint(left.root, left.access, right.root, right.access, structural);
    }
    // Same root across arbitrary iterations requires matching non-zero constant stride.
    if left.displacement.symbolic_stride.is_some() || right.displacement.symbolic_stride.is_some() {
        return false;
    }
    let (Some(left_stride), Some(right_stride)) =
        (left.displacement.stride, right.displacement.stride)
    else {
        return false;
    };
    if left_stride == 0 || left_stride != right_stride {
        return false;
    }
    let period = i128::from(left_stride).abs();
    let left_width = i128::from(left.width);
    let right_width = i128::from(right.width);

    if left.instruction == right.instruction {
        // Same footprint across distinct iterations `k1 != k2`: disjoint iff `|stride| >= width`.
        return period >= left_width;
    }

    // Two distinct footprints with identical period `P = |stride|`:
    // `[a + k1*P, a + k1*P + wa)` and `[b + k2*P, b + k2*P + wb)` are disjoint for all
    // integer `k1, k2` iff `wa + wb <= P`, `(b - a) mod P >= wa`, and `(a - b) mod P >= wb`.
    if left_width + right_width > period {
        return false;
    }
    let left_base = i128::from(left.displacement.base_offset);
    let right_base = i128::from(right.displacement.base_offset);
    let forward_gap = (right_base - left_base).rem_euclid(period);
    let backward_gap = (left_base - right_base).rem_euclid(period);
    forward_gap >= left_width && backward_gap >= right_width
}

fn roots_proven_disjoint(
    left_root: StorageRootId,
    left_access: AccessKind,
    right_root: StorageRootId,
    right_access: AccessKind,
    structural: Option<&LegalizedStructuralContract>,
) -> bool {
    if left_root == right_root {
        return false;
    }
    match (left_root, right_root) {
        (StorageRootId::LocalStorageSlot(_), StorageRootId::LocalStorageSlot(_))
        | (StorageRootId::FrameStorageSlot(_), StorageRootId::FrameStorageSlot(_))
        | (
            StorageRootId::LocalStorageSlot(_) | StorageRootId::FrameStorageSlot(_),
            StorageRootId::StructuralParameter(_),
        )
        | (
            StorageRootId::StructuralParameter(_),
            StorageRootId::LocalStorageSlot(_) | StorageRootId::FrameStorageSlot(_),
        ) => true,
        // A local storage slot may lower onto a frame slot or back a declared place; fail closed.
        (StorageRootId::LocalStorageSlot(_), StorageRootId::FrameStorageSlot(_))
        | (StorageRootId::FrameStorageSlot(_), StorageRootId::LocalStorageSlot(_))
        | (
            StorageRootId::DeclaredPlace(_),
            StorageRootId::LocalStorageSlot(_) | StorageRootId::FrameStorageSlot(_),
        )
        | (
            StorageRootId::LocalStorageSlot(_) | StorageRootId::FrameStorageSlot(_),
            StorageRootId::DeclaredPlace(_),
        ) => false,
        (
            StorageRootId::StructuralParameter(left_place),
            StorageRootId::StructuralParameter(right_place),
        ) => {
            let Some(contract) = structural else {
                return false;
            };
            let left_exclusive = left_access.is_write()
                && place_is_exclusive_parameter(contract, left_place)
                && place_is_declared_in_contract(contract, right_place);
            let right_exclusive = right_access.is_write()
                && place_is_exclusive_parameter(contract, right_place)
                && place_is_declared_in_contract(contract, left_place);
            left_exclusive || right_exclusive
        }
        (
            StorageRootId::StructuralParameter(param_place),
            StorageRootId::DeclaredPlace(local_place),
        )
        | (
            StorageRootId::DeclaredPlace(local_place),
            StorageRootId::StructuralParameter(param_place),
        ) => {
            let Some(contract) = structural else {
                return false;
            };
            place_is_exclusive_parameter(contract, param_place)
                && place_is_declared_in_contract(contract, local_place)
        }
        (StorageRootId::DeclaredPlace(_), StorageRootId::DeclaredPlace(_)) => {
            // Two distinct declared local places are non-overlapping locals only if both exist
            // in the structural contract and neither aliases a view over the other; fail closed
            // unless backed by distinct local/frame slots.
            false
        }
    }
}

fn place_is_exclusive_parameter(contract: &LegalizedStructuralContract, place: PlaceId) -> bool {
    let Some(parameter) = contract
        .parameters
        .iter()
        .find(|candidate| candidate.semantic.place == place)
    else {
        return false;
    };
    if matches!(
        parameter.semantic.access,
        StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
            | StructuralAccess::Owned
    ) {
        return true;
    }
    contract
        .structural_type(parameter.semantic.structural_type)
        .is_some_and(|declaration| {
            matches!(
                declaration.shape,
                StructuralTypeShape::ElementView {
                    access: Some(
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ),
                    ..
                } | StructuralTypeShape::ByteSequence(
                    ByteSequenceCarrier::BorrowedView {
                        access: Some(
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        ),
                    } | ByteSequenceCarrier::BoundedView {
                        access: Some(
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                        ),
                        ..
                    }
                )
            )
        })
}

fn place_is_declared_in_contract(contract: &LegalizedStructuralContract, place: PlaceId) -> bool {
    contract
        .parameters
        .iter()
        .any(|parameter| parameter.semantic.place == place)
        || contract
            .structural_places
            .iter()
            .any(|declared| declared.id == place)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TrackedValue {
    Unknown,
    Constant(i64),
    ScalarAffine {
        base: i64,
        stride: i64,
    },
    Pointer {
        root: StorageRootId,
        displacement: AffineByteOffset,
    },
}

/// Analyze backing-storage provenance and affine/strided footprints for all memory
/// accesses inside a counted loop (`header`, `body_blocks`, `latch`).
pub fn analyze_loop_access_footprints(
    function: &SelectedFunction,
    header: SelectedBlockId,
    body_blocks: &[SelectedBlockId],
    latch: SelectedBlockId,
) -> LoopAccessFootprints {
    let vreg_table_len = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let block_table_len = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize + 1)
        .max()
        .unwrap_or(0);

    let mut in_loop = vec![false; block_table_len];
    for &block_id in std::iter::once(&header)
        .chain(body_blocks.iter())
        .chain(std::iter::once(&latch))
    {
        if let Some(slot) = in_loop.get_mut(block_id.0 as usize) {
            *slot = true;
        }
    }

    // 1. Seed pre-loop known values (constants, structural parameter bases, frame addresses,
    //    and non-loop pointer arithmetic) in block order for blocks outside the loop.
    let mut values = vec![TrackedValue::Unknown; vreg_table_len];
    seed_entry_vreg_origins(function, &mut values);
    for block in &function.blocks {
        if in_loop.get(block.id.0 as usize).copied().unwrap_or(false) {
            continue;
        }
        for instruction in &block.instructions {
            eval_preloop_instruction(function, instruction, &mut values);
        }
    }

    // 2. Identify loop-carried induction variables from `latch -> header` edge bindings.
    let mut loop_defined = vec![false; vreg_table_len];
    for &block_id in std::iter::once(&header)
        .chain(body_blocks.iter())
        .chain(std::iter::once(&latch))
    {
        if let Some(block) = function.block(block_id) {
            for instruction in &block.instructions {
                for defined in instruction.vreg_defs() {
                    if let Some(slot) = loop_defined.get_mut(defined.0 as usize) {
                        *slot = true;
                    }
                }
            }
        }
    }
    // Also mark header parameters bound on the latch edge as loop-defined.
    let mut latch_bindings: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    if let Some(latch_block) = function.block(latch) {
        for successor in terminator_successors(&latch_block.terminator) {
            if successor.block != header {
                continue;
            }
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    latch_bindings.push((argument, parameter));
                    if let Some(slot) = loop_defined.get_mut(parameter.0 as usize) {
                        *slot = true;
                    }
                }
            }
        }
    }

    // Collect preheader initial values for header parameters from edges entering `header` from outside the loop.
    let mut preheader_init: Vec<Option<VirtualRegisterId>> = vec![None; vreg_table_len];
    let mut preheader_ambiguous = vec![false; vreg_table_len];
    for block in &function.blocks {
        if in_loop.get(block.id.0 as usize).copied().unwrap_or(false) {
            continue;
        }
        for successor in terminator_successors(&block.terminator) {
            if successor.block != header {
                continue;
            }
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    let slot = parameter.0 as usize;
                    if slot < vreg_table_len {
                        match preheader_init[slot] {
                            None => preheader_init[slot] = Some(argument),
                            Some(existing) if existing == argument => {}
                            Some(_) => preheader_ambiguous[slot] = true,
                        }
                    }
                }
            }
        }
    }

    // Build deduplicated ordered list of blocks in the loop (`header`, `body_blocks`, `latch`).
    let mut ordered_blocks: Vec<SelectedBlockId> = Vec::with_capacity(body_blocks.len() + 2);
    ordered_blocks.push(header);
    for &block_id in body_blocks {
        if !ordered_blocks.contains(&block_id) {
            ordered_blocks.push(block_id);
        }
    }
    if !ordered_blocks.contains(&latch) {
        ordered_blocks.push(latch);
    }

    // Resolve each latch-carried induction variable (`parameter <- step(parameter)`).
    for &(latch_argument, header_parameter) in &latch_bindings {
        let param_slot = header_parameter.0 as usize;
        if param_slot >= vreg_table_len || preheader_ambiguous[param_slot] {
            continue;
        }
        let init_value = match preheader_init[param_slot] {
            Some(init_reg) => values
                .get(init_reg.0 as usize)
                .copied()
                .unwrap_or(TrackedValue::Unknown),
            None => TrackedValue::Unknown,
        };
        if let Some(step) = find_induction_step(
            function,
            &ordered_blocks,
            header_parameter,
            latch_argument,
            &values,
            &loop_defined,
        ) {
            values[param_slot] = match (init_value, step) {
                (TrackedValue::Constant(base), InductionStep::Constant(delta)) => {
                    TrackedValue::ScalarAffine {
                        base,
                        stride: delta,
                    }
                }
                (TrackedValue::Unknown, InductionStep::Constant(delta)) => {
                    // Even if the initial scalar counter is unknown, its delta is known,
                    // though base is unknown -> keep Unknown (fail-closed) unless pointer root is known.
                    let _ = delta;
                    TrackedValue::Unknown
                }
                (
                    TrackedValue::Pointer {
                        root,
                        displacement:
                            AffineByteOffset {
                                base_offset,
                                stride: Some(0),
                                symbolic_stride: None,
                            },
                    },
                    InductionStep::Constant(delta),
                ) => TrackedValue::Pointer {
                    root,
                    displacement: AffineByteOffset::strided(base_offset, delta),
                },
                (
                    TrackedValue::Pointer {
                        root,
                        displacement:
                            AffineByteOffset {
                                base_offset,
                                stride: Some(0),
                                symbolic_stride: None,
                            },
                    },
                    InductionStep::Symbolic(stride_register),
                ) => TrackedValue::Pointer {
                    root,
                    displacement: AffineByteOffset::symbolic(base_offset, stride_register),
                },
                _ => TrackedValue::Unknown,
            };
        }
    }

    // 3. Walk the loop blocks in order, tracking derived affine values and recording footprints.
    let mut footprints = Vec::new();
    let mut unresolved = Vec::new();
    let mut current_version = StorageVersionId(0);

    for block_id in ordered_blocks {
        let Some(block) = function.block(block_id) else {
            continue;
        };
        for instruction in &block.instructions {
            if let Some(memory_op) = classify_memory_instruction(instruction) {
                let version = current_version;
                match resolve_memory_footprint(function, instruction, memory_op, &values, version) {
                    Some(footprint) => footprints.push(footprint),
                    None => unresolved.push(UnresolvedMemoryAccess {
                        instruction: instruction.id,
                        access: memory_op.access,
                    }),
                }
                if memory_op.access.is_write() {
                    current_version = StorageVersionId(current_version.0.saturating_add(1));
                }
            } else if is_barrier_or_call(instruction.kind) {
                current_version = StorageVersionId(current_version.0.saturating_add(1));
                unresolved.push(UnresolvedMemoryAccess {
                    instruction: instruction.id,
                    access: AccessKind::ReadWrite,
                });
            }
            eval_loop_instruction(function, instruction, &mut values);
        }
    }

    LoopAccessFootprints {
        footprints,
        unresolved,
    }
}

fn seed_entry_vreg_origins(function: &SelectedFunction, values: &mut [TrackedValue]) {
    let structural = function.structural.as_ref();
    for register in &function.virtual_registers {
        let slot = register.id.0 as usize;
        if slot >= values.len() {
            continue;
        }
        match register.origin {
            VirtualRegisterOrigin::StructuralParameter { place, .. } => {
                values[slot] = TrackedValue::Pointer {
                    root: StorageRootId::StructuralParameter(place),
                    displacement: AffineByteOffset::invariant(0),
                };
            }
            VirtualRegisterOrigin::StructuralObservation { place, .. }
            | VirtualRegisterOrigin::AbiTransport { place, .. } => {
                let root = classify_place_root(structural, place);
                values[slot] = TrackedValue::Pointer {
                    root,
                    displacement: AffineByteOffset::invariant(0),
                };
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }
}

fn classify_place_root(
    structural: Option<&LegalizedStructuralContract>,
    place: PlaceId,
) -> StorageRootId {
    if let Some(contract) = structural
        && contract
            .parameters
            .iter()
            .any(|parameter| parameter.semantic.place == place)
    {
        return StorageRootId::StructuralParameter(place);
    }
    StorageRootId::DeclaredPlace(place)
}

fn integer_value_as_i64(value: IntegerValue) -> Option<i64> {
    match value {
        IntegerValue::Unsigned(raw) => i64::try_from(raw).ok(),
        IntegerValue::Signed(raw) => i64::try_from(raw).ok(),
    }
}

fn read_value(values: &[TrackedValue], register: VirtualRegisterId) -> TrackedValue {
    values
        .get(register.0 as usize)
        .copied()
        .unwrap_or(TrackedValue::Unknown)
}

fn write_value(values: &mut [TrackedValue], register: VirtualRegisterId, value: TrackedValue) {
    if let Some(slot) = values.get_mut(register.0 as usize) {
        *slot = value;
    }
}

fn eval_preloop_instruction(
    function: &SelectedFunction,
    instruction: &SelectedInstruction,
    values: &mut [TrackedValue],
) {
    // Handle descriptor base-pointer load (`Load64 { byte_offset: 0 }` with `SelectedMemoryAccess`)
    // before general arithmetic so view descriptors resolve to their backing place root.
    if matches!(
        instruction.kind,
        SelectedInstructionKind::Load64 { byte_offset: 0 }
    ) && let Some(output) = single_def(instruction)
    {
        if let Some(access) = function.memory_access(instruction.id) {
            let root = classify_place_root(function.structural.as_ref(), access.place);
            write_value(
                values,
                output,
                TrackedValue::Pointer {
                    root,
                    displacement: AffineByteOffset::invariant(0),
                },
            );
            return;
        }
        if let Some(base) = single_use(instruction)
            && let TrackedValue::Pointer { root, .. } = read_value(values, base)
        {
            write_value(
                values,
                output,
                TrackedValue::Pointer {
                    root,
                    displacement: AffineByteOffset::invariant(0),
                },
            );
            return;
        }
    }
    eval_affine_instruction(instruction, values);
}

fn eval_loop_instruction(
    function: &SelectedFunction,
    instruction: &SelectedInstruction,
    values: &mut [TrackedValue],
) {
    // Preserve descriptor-pointer forwarding inside loops if a view base is reloaded.
    if matches!(
        instruction.kind,
        SelectedInstructionKind::Load64 { byte_offset: 0 }
    ) && let Some(output) = single_def(instruction)
        && let Some(access) = function.memory_access(instruction.id)
    {
        let root = classify_place_root(function.structural.as_ref(), access.place);
        write_value(
            values,
            output,
            TrackedValue::Pointer {
                root,
                displacement: AffineByteOffset::invariant(0),
            },
        );
        return;
    }
    eval_affine_instruction(instruction, values);
}

fn eval_affine_instruction(instruction: &SelectedInstruction, values: &mut [TrackedValue]) {
    let Some(output) = single_def(instruction) else {
        for defined in instruction.vreg_defs() {
            write_value(values, defined, TrackedValue::Unknown);
        }
        return;
    };

    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog
    // for affine pointer and scalar induction arithmetic.
    #[allow(clippy::wildcard_enum_match_arm)]
    let computed = match instruction.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            integer_value_as_i64(value).map_or(TrackedValue::Unknown, TrackedValue::Constant)
        }
        SelectedInstructionKind::FrameAddress { slot, byte_offset } => TrackedValue::Pointer {
            root: StorageRootId::FrameStorageSlot(slot),
            displacement: AffineByteOffset::invariant(i64::from(byte_offset)),
        },
        SelectedInstructionKind::CopyI64 => {
            single_use(instruction).map_or(TrackedValue::Unknown, |input| read_value(values, input))
        }
        SelectedInstructionKind::AddressOffset { byte_offset } => single_use(instruction)
            .map_or(TrackedValue::Unknown, |input| {
                add_constant_to_tracked(read_value(values, input), i64::from(byte_offset))
            }),
        SelectedInstructionKind::WrappingAddI64Immediate { offset } => single_use(instruction)
            .map_or(TrackedValue::Unknown, |input| {
                add_constant_to_tracked(read_value(values, input), i64::from(offset))
            }),
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
            match (single_use(instruction), integer_value_as_i64(immediate)) {
                (Some(input), Some(delta)) => {
                    add_constant_to_tracked(read_value(values, input), delta)
                }
                _ => TrackedValue::Unknown,
            }
        }
        SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
        | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } => {
            match (
                single_use(instruction),
                integer_value_as_i64(immediate).and_then(i64::checked_neg),
            ) {
                (Some(input), Some(delta)) => {
                    add_constant_to_tracked(read_value(values, input), delta)
                }
                _ => TrackedValue::Unknown,
            }
        }
        SelectedInstructionKind::ShiftLeftI64Immediate { shift } if shift < 63 => {
            single_use(instruction).map_or(TrackedValue::Unknown, |input| {
                scale_tracked(read_value(values, input), 1i64 << shift)
            })
        }
        SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate }
        | SelectedInstructionKind::ExactMultiplyI64Immediate { immediate, .. } => {
            single_use(instruction).map_or(TrackedValue::Unknown, |input| {
                scale_tracked(read_value(values, input), i64::from(immediate))
            })
        }
        SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::ByteViewAddress => {
            let mut uses = instruction.vreg_uses();
            match (uses.next(), uses.next(), uses.next()) {
                (Some(left), Some(right), None) => {
                    add_tracked_values(read_value(values, left), read_value(values, right))
                }
                _ => TrackedValue::Unknown,
            }
        }
        SelectedInstructionKind::AddShiftedLeftI64 { shift } if shift < 63 => {
            let mut uses = instruction.vreg_uses();
            match (uses.next(), uses.next(), uses.next()) {
                (Some(base), Some(index), None) => {
                    let scaled = scale_tracked(read_value(values, index), 1i64 << shift);
                    add_tracked_values(read_value(values, base), scaled)
                }
                _ => TrackedValue::Unknown,
            }
        }
        _ => TrackedValue::Unknown,
    };
    write_value(values, output, computed);
}

fn add_constant_to_tracked(value: TrackedValue, delta: i64) -> TrackedValue {
    match value {
        TrackedValue::Constant(base) => base
            .checked_add(delta)
            .map_or(TrackedValue::Unknown, TrackedValue::Constant),
        TrackedValue::ScalarAffine { base, stride } => {
            base.checked_add(delta)
                .map_or(TrackedValue::Unknown, |shifted| {
                    TrackedValue::ScalarAffine {
                        base: shifted,
                        stride,
                    }
                })
        }
        TrackedValue::Pointer { root, displacement } => {
            displacement
                .offset_by(delta)
                .map_or(TrackedValue::Unknown, |shifted| TrackedValue::Pointer {
                    root,
                    displacement: shifted,
                })
        }
        TrackedValue::Unknown => TrackedValue::Unknown,
    }
}

fn scale_tracked(value: TrackedValue, factor: i64) -> TrackedValue {
    match value {
        TrackedValue::Constant(base) => base
            .checked_mul(factor)
            .map_or(TrackedValue::Unknown, TrackedValue::Constant),
        TrackedValue::ScalarAffine { base, stride } => {
            match (base.checked_mul(factor), stride.checked_mul(factor)) {
                (Some(scaled_base), Some(scaled_stride)) => TrackedValue::ScalarAffine {
                    base: scaled_base,
                    stride: scaled_stride,
                },
                _ => TrackedValue::Unknown,
            }
        }
        TrackedValue::Pointer { .. } | TrackedValue::Unknown => TrackedValue::Unknown,
    }
}

fn add_tracked_values(left: TrackedValue, right: TrackedValue) -> TrackedValue {
    match (left, right) {
        (TrackedValue::Constant(left_val), TrackedValue::Constant(right_val)) => left_val
            .checked_add(right_val)
            .map_or(TrackedValue::Unknown, TrackedValue::Constant),
        (other, TrackedValue::Constant(delta)) | (TrackedValue::Constant(delta), other) => {
            add_constant_to_tracked(other, delta)
        }
        (
            TrackedValue::ScalarAffine {
                base: left_base,
                stride: left_stride,
            },
            TrackedValue::ScalarAffine {
                base: right_base,
                stride: right_stride,
            },
        ) => match (
            left_base.checked_add(right_base),
            left_stride.checked_add(right_stride),
        ) {
            (Some(base), Some(stride)) => TrackedValue::ScalarAffine { base, stride },
            _ => TrackedValue::Unknown,
        },
        (
            TrackedValue::Pointer {
                root,
                displacement:
                    AffineByteOffset {
                        base_offset,
                        stride: Some(ptr_stride),
                        symbolic_stride: None,
                    },
            },
            TrackedValue::ScalarAffine { base, stride },
        )
        | (
            TrackedValue::ScalarAffine { base, stride },
            TrackedValue::Pointer {
                root,
                displacement:
                    AffineByteOffset {
                        base_offset,
                        stride: Some(ptr_stride),
                        symbolic_stride: None,
                    },
            },
        ) => match (
            base_offset.checked_add(base),
            ptr_stride.checked_add(stride),
        ) {
            (Some(combined_base), Some(combined_stride)) => TrackedValue::Pointer {
                root,
                displacement: AffineByteOffset::strided(combined_base, combined_stride),
            },
            _ => TrackedValue::Unknown,
        },
        _ => TrackedValue::Unknown,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InductionStep {
    Constant(i64),
    Symbolic(VirtualRegisterId),
}

fn find_induction_step(
    function: &SelectedFunction,
    loop_blocks: &[SelectedBlockId],
    header_parameter: VirtualRegisterId,
    latch_argument: VirtualRegisterId,
    preloop_values: &[TrackedValue],
    loop_defined: &[bool],
) -> Option<InductionStep> {
    // Search deduplicated loop blocks for the single instruction defining `latch_argument` as `header_parameter + step`.
    let mut defining_instruction: Option<&SelectedInstruction> = None;
    for &block_id in loop_blocks {
        let Some(block) = function.block(block_id) else {
            continue;
        };
        for instruction in &block.instructions {
            if instruction
                .vreg_defs()
                .any(|defined| defined == latch_argument)
            {
                if defining_instruction.is_some() {
                    return None;
                }
                defining_instruction = Some(instruction);
            }
        }
    }
    let instruction = defining_instruction?;
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog
    // for loop induction updates.
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        SelectedInstructionKind::AddressOffset { byte_offset } => (single_use(instruction)
            == Some(header_parameter))
        .then_some(InductionStep::Constant(i64::from(byte_offset))),
        SelectedInstructionKind::WrappingAddI64Immediate { offset } => (single_use(instruction)
            == Some(header_parameter))
        .then_some(InductionStep::Constant(i64::from(offset))),
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
            if single_use(instruction) == Some(header_parameter) {
                integer_value_as_i64(immediate).map(InductionStep::Constant)
            } else {
                None
            }
        }
        SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
        | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } => {
            if single_use(instruction) == Some(header_parameter) {
                integer_value_as_i64(immediate)
                    .and_then(i64::checked_neg)
                    .map(InductionStep::Constant)
            } else {
                None
            }
        }
        SelectedInstructionKind::WrappingAddI64 | SelectedInstructionKind::ExactAddI64 { .. } => {
            let mut uses = instruction.vreg_uses();
            let (Some(left), Some(right), None) = (uses.next(), uses.next(), uses.next()) else {
                return None;
            };
            let other = if left == header_parameter {
                right
            } else if right == header_parameter {
                left
            } else {
                return None;
            };
            if let TrackedValue::Constant(delta) = read_value(preloop_values, other) {
                return Some(InductionStep::Constant(delta));
            }
            // Loop-invariant symbolic stride register (defined outside the loop).
            let is_loop_invariant = matches!(loop_defined.get(other.0 as usize), Some(false));
            is_loop_invariant.then_some(InductionStep::Symbolic(other))
        }
        _ => None,
    }
}

#[derive(Debug, Clone, Copy)]
struct MemoryOpInfo {
    access: AccessKind,
    width: u32,
    addressing: MemoryAddressing,
}

#[derive(Debug, Clone, Copy)]
enum MemoryAddressing {
    BaseOffset {
        base_use_index: usize,
        byte_offset: i64,
    },
    Indexed {
        base_use_index: usize,
        index_use_index: usize,
        scale: i64,
        byte_offset: i64,
    },
    FrameSlot {
        slot: FrameStorageSlotId,
        byte_offset: i64,
    },
}

fn classify_memory_instruction(instruction: &SelectedInstruction) -> Option<MemoryOpInfo> {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog
    // for scalar, packed, and frame loads and stores.
    #[allow(clippy::wildcard_enum_match_arm)]
    match instruction.kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 1,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Load16 { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 2,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Load32 { byte_offset }
        | SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 4,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Load64 { byte_offset }
        | SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 8,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Load64Pair { byte_offset }
        | SelectedInstructionKind::PackedLoad128 { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 16,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedLoad128Pair { byte_offset }
        | SelectedInstructionKind::PackedLoad256 { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 32,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::LoadPacked { byte_offset, width } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: u32::from(width.byte_size()),
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Load8Indexed => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 1,
            addressing: MemoryAddressing::Indexed {
                base_use_index: 0,
                index_use_index: 1,
                scale: 1,
                byte_offset: 0,
            },
        }),
        SelectedInstructionKind::Load16Indexed => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 2,
            addressing: MemoryAddressing::Indexed {
                base_use_index: 0,
                index_use_index: 1,
                scale: 2,
                byte_offset: 0,
            },
        }),
        SelectedInstructionKind::Load32Indexed
        | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 4,
            addressing: MemoryAddressing::Indexed {
                base_use_index: 0,
                index_use_index: 1,
                scale: 4,
                byte_offset: 0,
            },
        }),
        SelectedInstructionKind::Load64Indexed => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 8,
            addressing: MemoryAddressing::Indexed {
                base_use_index: 0,
                index_use_index: 1,
                scale: 8,
                byte_offset: 0,
            },
        }),
        SelectedInstructionKind::LoadIndexed {
            byte_offset,
            byte_size,
            scale,
            ..
        } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: u32::from(byte_size),
            addressing: MemoryAddressing::Indexed {
                base_use_index: 0,
                index_use_index: 1,
                scale: i64::from(scale),
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedLoad128Indexed { byte_offset, scale } => {
            Some(MemoryOpInfo {
                access: AccessKind::Read,
                width: 16,
                addressing: MemoryAddressing::Indexed {
                    base_use_index: 0,
                    index_use_index: 1,
                    scale: i64::from(scale),
                    byte_offset: i64::from(byte_offset),
                },
            })
        }
        SelectedInstructionKind::PackedLoad256Indexed { byte_offset, scale } => {
            Some(MemoryOpInfo {
                access: AccessKind::Read,
                width: 32,
                addressing: MemoryAddressing::Indexed {
                    base_use_index: 0,
                    index_use_index: 1,
                    scale: i64::from(scale),
                    byte_offset: i64::from(byte_offset),
                },
            })
        }
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: u32::from(byte_size),
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::StorePacked { byte_offset, width } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: u32::from(width.byte_size()),
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedStore32 { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 4,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedStore64 { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 8,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Store64Pair { byte_offset }
        | SelectedInstructionKind::PackedStore128 { byte_offset }
        | SelectedInstructionKind::PackedStore128Streaming { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 16,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedStore128Pair { byte_offset, .. }
        | SelectedInstructionKind::PackedStore256 { byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 32,
            addressing: MemoryAddressing::BaseOffset {
                base_use_index: 0,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::StoreIndexed {
            byte_offset,
            byte_size,
            scale,
        } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: u32::from(byte_size),
            addressing: MemoryAddressing::Indexed {
                base_use_index: 0,
                index_use_index: 1,
                scale: i64::from(scale),
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedStore128Indexed { byte_offset, scale } => {
            Some(MemoryOpInfo {
                access: AccessKind::Write,
                width: 16,
                addressing: MemoryAddressing::Indexed {
                    base_use_index: 0,
                    index_use_index: 1,
                    scale: i64::from(scale),
                    byte_offset: i64::from(byte_offset),
                },
            })
        }
        SelectedInstructionKind::PackedStore256Indexed { byte_offset, scale } => {
            Some(MemoryOpInfo {
                access: AccessKind::Write,
                width: 32,
                addressing: MemoryAddressing::Indexed {
                    base_use_index: 0,
                    index_use_index: 1,
                    scale: i64::from(scale),
                    byte_offset: i64::from(byte_offset),
                },
            })
        }
        SelectedInstructionKind::Load8Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 1,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Load16Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 2,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Load32Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 4,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Load64Frame { slot, byte_offset }
        | SelectedInstructionKind::LoadFloat64Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 8,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedLoad256Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 32,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedLoad512Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 64,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedLoad128Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Read,
            width: 16,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Store8Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 1,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Store16Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 2,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Store32Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 4,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::Store64 { slot, byte_offset }
        | SelectedInstructionKind::StoreFloat64Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 8,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedStore256Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 32,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedStore512Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 64,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        SelectedInstructionKind::PackedStore128Frame { slot, byte_offset } => Some(MemoryOpInfo {
            access: AccessKind::Write,
            width: 16,
            addressing: MemoryAddressing::FrameSlot {
                slot,
                byte_offset: i64::from(byte_offset),
            },
        }),
        _ => None,
    }
}

fn is_barrier_or_call(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::CallAggregate { .. }
            | SelectedInstructionKind::NormalizedForeignCall { .. }
            | SelectedInstructionKind::AtomicFence
    )
}

fn resolve_memory_footprint(
    function: &SelectedFunction,
    instruction: &SelectedInstruction,
    info: MemoryOpInfo,
    values: &[TrackedValue],
    storage_version: StorageVersionId,
) -> Option<AccessFootprint> {
    let uses: Vec<VirtualRegisterId> = instruction.vreg_uses().collect();
    match info.addressing {
        MemoryAddressing::FrameSlot { slot, byte_offset } => Some(AccessFootprint {
            instruction: instruction.id,
            root: StorageRootId::FrameStorageSlot(slot),
            storage_version,
            displacement: AffineByteOffset::invariant(byte_offset),
            width: info.width,
            access: info.access,
        }),
        MemoryAddressing::BaseOffset {
            base_use_index,
            byte_offset,
        } => {
            let base_reg = *uses.get(base_use_index)?;
            let TrackedValue::Pointer { root, displacement } = read_value(values, base_reg) else {
                return None;
            };
            let adjusted = displacement.offset_by(byte_offset)?;
            Some(AccessFootprint {
                instruction: instruction.id,
                root,
                storage_version,
                displacement: adjusted,
                width: info.width,
                access: info.access,
            })
        }
        MemoryAddressing::Indexed {
            base_use_index,
            index_use_index,
            scale,
            byte_offset,
        } => {
            let base_reg = *uses.get(base_use_index)?;
            let index_reg = *uses.get(index_use_index)?;
            let base_tracked = match read_value(values, base_reg) {
                TrackedValue::Pointer { root, displacement } => {
                    TrackedValue::Pointer { root, displacement }
                }
                TrackedValue::Unknown
                | TrackedValue::Constant(_)
                | TrackedValue::ScalarAffine { .. } => {
                    let access = function.memory_access(instruction.id)?;
                    let root = classify_place_root(function.structural.as_ref(), access.place);
                    TrackedValue::Pointer {
                        root,
                        displacement: AffineByteOffset::invariant(0),
                    }
                }
            };
            let scaled_index = scale_tracked(read_value(values, index_reg), scale);
            let combined = add_tracked_values(base_tracked, scaled_index);
            let TrackedValue::Pointer { root, displacement } =
                add_constant_to_tracked(combined, byte_offset)
            else {
                return None;
            };
            Some(AccessFootprint {
                instruction: instruction.id,
                root,
                storage_version,
                displacement,
                width: info.width,
                access: info.access,
            })
        }
    }
}

fn single_def(instruction: &SelectedInstruction) -> Option<VirtualRegisterId> {
    let mut defs = instruction.vreg_defs();
    let output = defs.next()?;
    defs.next().is_none().then_some(output)
}

fn single_use(instruction: &SelectedInstruction) -> Option<VirtualRegisterId> {
    let mut uses = instruction.vreg_uses();
    let input = uses.next()?;
    uses.next().is_none().then_some(input)
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_operands::values::ValueBinding;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstructionProvenance, SelectedInstructionProvenanceData, SelectedOperand,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding,
        VirtualRegister,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, StructuralPlaceKind,
        StructuralTypeId, ValueId,
    };
    use std::sync::Arc;
    use target_vocabulary::{
        LegalizedCallUnitParameter, TargetStructuralParameter, TerminalPsiProvenance,
    };
    use terminal_psi::{
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
    };

    fn place_id(raw: u64) -> PlaceId {
        PlaceId::new(raw).unwrap()
    }

    fn block_id(raw: u32) -> SelectedBlockId {
        SelectedBlockId(raw)
    }

    fn source_block(raw: u64) -> BlockId {
        BlockId::new(raw).unwrap()
    }

    fn u64_scalar() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn operand(index: u16, register: u32, access: RegisterOperandAccess) -> SelectedOperand {
        SelectedOperand {
            operand: index,
            virtual_register: VirtualRegisterId(register),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn empty_provenance() -> SelectedInstructionProvenance {
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: Vec::new(),
            edges: Vec::new(),
            work: Vec::new(),
            obligations: Vec::new(),
            values: Vec::new(),
        })
    }

    fn instruction(
        id: u32,
        kind: SelectedInstructionKind,
        operands: Vec<SelectedOperand>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: empty_provenance(),
        }
    }

    fn binding(argument: u32, parameter: u32) -> SelectedValueBinding {
        SelectedValueBinding {
            semantic: ValueBinding {
                argument: ValueId::new(u64::from(argument) + 1).unwrap(),
                parameter: ValueId::new(u64::from(parameter) + 1).unwrap(),
                scalar_type: u64_scalar(),
            },
            transport: SelectedValueTransport::Registers {
                argument: VirtualRegisterId(argument),
                parameter: VirtualRegisterId(parameter),
            },
        }
    }

    fn successor(target: u32, bindings: Vec<SelectedValueBinding>) -> SelectedSuccessor {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(u64::from(target) + 1).unwrap()),
            block: block_id(target),
            source_target: source_block(u64::from(target) + 1),
            bindings,
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        }
    }

    fn structural_contract_with_params(
        params: &[(u64, StructuralAccess)],
    ) -> LegalizedStructuralContract {
        let structural_type = StructuralTypeId::new(1).unwrap();
        let shape = calling_conventions::ValueShape::for_integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )
        .unwrap();
        let parameters = params
            .iter()
            .enumerate()
            .map(
                |(ordinal, &(raw_place, access))| LegalizedCallUnitParameter {
                    semantic: StructuralParameterDeclaration {
                        place: place_id(raw_place),
                        position: ordinal as u32,
                        structural_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                    },
                    target: TargetStructuralParameter {
                        place: place_id(raw_place),
                        structural_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access,
                        projected_qualifications: Default::default(),
                        shape,
                        placement: calling_conventions::ValuePlacement {
                            shape,
                            locations: Vec::new(),
                        },
                    },
                },
            )
            .collect();
        let structural_places = params
            .iter()
            .enumerate()
            .map(|(ordinal, &(raw_place, _))| StructuralPlaceDeclaration {
                id: place_id(raw_place),
                kind: StructuralPlaceKind::Parameter {
                    position: ordinal as u32,
                },
            })
            .collect();
        LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters,
            structural_places,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
        }
    }

    #[test]
    fn distinct_roots_disjoint_with_exclusive_dst_and_refused_without_exclusivity() {
        let exclusive_contract = structural_contract_with_params(&[
            (1, StructuralAccess::MutableBorrow),
            (2, StructuralAccess::SharedBorrow),
        ]);
        let shared_only_contract = structural_contract_with_params(&[
            (1, StructuralAccess::SharedBorrow),
            (2, StructuralAccess::SharedBorrow),
        ]);

        let write_dst = AccessFootprint {
            instruction: SelectedInstructionId(10),
            root: StorageRootId::StructuralParameter(place_id(1)),
            storage_version: StorageVersionId(0),
            displacement: AffineByteOffset::strided(0, 16),
            width: 16,
            access: AccessKind::Write,
        };
        let read_src = AccessFootprint {
            instruction: SelectedInstructionId(11),
            root: StorageRootId::StructuralParameter(place_id(2)),
            storage_version: StorageVersionId(0),
            displacement: AffineByteOffset::strided(0, 16),
            width: 16,
            access: AccessKind::Read,
        };

        // Positive: exclusive dst parameter vs distinct src parameter.
        assert!(footprints_disjoint_same_iteration(
            &write_dst,
            &read_src,
            Some(&exclusive_contract)
        ));
        assert!(footprints_disjoint_across_iterations(
            &write_dst,
            &read_src,
            Some(&exclusive_contract)
        ));

        // Negative: without exclusivity or without structural contract, fail closed!
        assert!(!footprints_disjoint_same_iteration(
            &write_dst,
            &read_src,
            Some(&shared_only_contract)
        ));
        assert!(!footprints_disjoint_across_iterations(
            &write_dst, &read_src, None
        ));
    }

    #[test]
    fn same_root_disjoint_and_overlapping_affine_offsets_and_unknown_stride() {
        let root = StorageRootId::StructuralParameter(place_id(1));

        // Non-overlapping interleaved lanes: [0 + 16k, 8 + 16k) vs [8 + 16k, 16 + 16k).
        let low_half = AccessFootprint {
            instruction: SelectedInstructionId(1),
            root,
            storage_version: StorageVersionId(0),
            displacement: AffineByteOffset::strided(0, 16),
            width: 8,
            access: AccessKind::Read,
        };
        let high_half = AccessFootprint {
            instruction: SelectedInstructionId(2),
            root,
            storage_version: StorageVersionId(0),
            displacement: AffineByteOffset::strided(8, 16),
            width: 8,
            access: AccessKind::Write,
        };
        assert!(footprints_disjoint_same_iteration(
            &low_half, &high_half, None
        ));
        assert!(footprints_disjoint_across_iterations(
            &low_half, &high_half, None
        ));

        // Loop-carried overlap: stride 8, [0 + 8k, 8 + 8k) vs [8 + 8k, 16 + 8k).
        // Same-iteration is disjoint, but iteration k+1 of `prev` overlaps iteration k of `next`!
        let prev = AccessFootprint {
            instruction: SelectedInstructionId(3),
            root,
            storage_version: StorageVersionId(0),
            displacement: AffineByteOffset::strided(0, 8),
            width: 8,
            access: AccessKind::Read,
        };
        let next = AccessFootprint {
            instruction: SelectedInstructionId(4),
            root,
            storage_version: StorageVersionId(0),
            displacement: AffineByteOffset::strided(8, 8),
            width: 8,
            access: AccessKind::Write,
        };
        assert!(footprints_disjoint_same_iteration(&prev, &next, None));
        assert!(!footprints_disjoint_across_iterations(&prev, &next, None));

        // Unknown / symbolic stride must refuse across iterations (fail closed).
        let symbolic_read = AccessFootprint {
            instruction: SelectedInstructionId(5),
            root,
            storage_version: StorageVersionId(0),
            displacement: AffineByteOffset::symbolic(0, VirtualRegisterId(9)),
            width: 16,
            access: AccessKind::Read,
        };
        let symbolic_write = AccessFootprint {
            instruction: SelectedInstructionId(6),
            root,
            storage_version: StorageVersionId(0),
            displacement: AffineByteOffset::symbolic(16, VirtualRegisterId(9)),
            width: 16,
            access: AccessKind::Write,
        };
        assert!(footprints_disjoint_same_iteration(
            &symbolic_read,
            &symbolic_write,
            None
        ));
        assert!(!footprints_disjoint_across_iterations(
            &symbolic_read,
            &symbolic_write,
            None
        ));
    }

    #[test]
    fn analyzes_pointer_inducted_counted_loop_footprints_and_storage_versions() {
        let contract = structural_contract_with_params(&[
            (1, StructuralAccess::MutableBorrow),
            (2, StructuralAccess::SharedBorrow),
        ]);
        // v0: dst param (place 1), v1: src param (place 2)
        // v2: dst_ptr (loop header param), v3: src_ptr (loop header param)
        // v4: loaded vector, v5: dst_ptr_next = dst_ptr + 16, v6: src_ptr_next = src_ptr + 16
        let vregs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: u64_scalar(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_id(1),
                    parameter_index: 0,
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: u64_scalar(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: place_id(2),
                    parameter_index: 1,
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: u64_scalar(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::BlockParameter {
                    block: block_id(1),
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 0,
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: u64_scalar(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::BlockParameter {
                    block: block_id(1),
                    source_value: ValueId::new(4).unwrap(),
                    parameter_index: 1,
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(4),
                scalar_type: u64_scalar(),
                class: RegisterClassId(1),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(5).unwrap(),
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(5),
                scalar_type: u64_scalar(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(6).unwrap(),
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(6),
                scalar_type: u64_scalar(),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(7).unwrap(),
                },
                entry_fixed_view: None,
                definition_site: None,
            },
        ];

        // bb0 (preheader): jump bb1(v2=v0, v3=v1)
        // bb1 (header/body/latch):
        //   v4 = PackedLoad128(v3, +0)
        //   PackedStore128(v2, v4, +0)
        //   v5 = AddressOffset(v2, +16)
        //   v6 = AddressOffset(v3, +16)
        //   branch -> bb1(v2=v5, v3=v6) or bb2
        // bb2 (exit): return
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: Vec::new(),
                },
                structural: Some(contract.clone()),
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: block_id(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: block_id(0),
                    origin: SelectedBlockOrigin::Source(source_block(1)),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: instruction(0, SelectedInstructionKind::Jump, Vec::new()),
                        successor: successor(1, vec![binding(0, 2), binding(1, 3)]),
                    },
                },
                SelectedBlock {
                    id: block_id(1),
                    origin: SelectedBlockOrigin::Source(source_block(2)),
                    instructions: vec![
                        instruction(
                            1,
                            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                            vec![
                                operand(0, 3, RegisterOperandAccess::Use),
                                operand(1, 4, RegisterOperandAccess::Def),
                            ],
                        ),
                        instruction(
                            2,
                            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                            vec![
                                operand(0, 2, RegisterOperandAccess::Use),
                                operand(1, 4, RegisterOperandAccess::Use),
                            ],
                        ),
                        instruction(
                            3,
                            SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                            vec![
                                operand(0, 2, RegisterOperandAccess::Use),
                                operand(1, 5, RegisterOperandAccess::Def),
                            ],
                        ),
                        instruction(
                            4,
                            SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                            vec![
                                operand(0, 3, RegisterOperandAccess::Use),
                                operand(1, 6, RegisterOperandAccess::Def),
                            ],
                        ),
                    ],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: instruction(
                            5,
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            Vec::new(),
                        ),
                        when_nonzero: successor(1, vec![binding(5, 2), binding(6, 3)]),
                        when_zero: successor(2, Vec::new()),
                    },
                },
                SelectedBlock {
                    id: block_id(2),
                    origin: SelectedBlockOrigin::Source(source_block(3)),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: instruction(
                            6,
                            SelectedInstructionKind::ReturnUnit,
                            Vec::new(),
                        ),
                        psi_return_edge: EdgeId::new(99).unwrap(),
                    },
                },
            ]),
        };

        let result =
            analyze_loop_access_footprints(&function, block_id(1), &[block_id(1)], block_id(1));
        assert!(result.is_complete());
        assert_eq!(result.footprints.len(), 2);

        assert_eq!(
            result.footprints[0],
            AccessFootprint {
                instruction: SelectedInstructionId(1),
                root: StorageRootId::StructuralParameter(place_id(2)),
                storage_version: StorageVersionId(0),
                displacement: AffineByteOffset::strided(0, 16),
                width: 16,
                access: AccessKind::Read,
            }
        );
        assert_eq!(
            result.footprints[1],
            AccessFootprint {
                instruction: SelectedInstructionId(2),
                root: StorageRootId::StructuralParameter(place_id(1)),
                storage_version: StorageVersionId(0),
                displacement: AffineByteOffset::strided(0, 16),
                width: 16,
                access: AccessKind::Write,
            }
        );
        assert!(result.all_write_conflicts_disjoint_across_iterations(Some(&contract)));
    }
}
