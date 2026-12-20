// Scalar float register promotion: we lift `NearestIeeeFloatArithmetic` and
// `BitsToFloat*`/`Float*ToBits` chains into `VECTOR128`/`FLOAT64` registers,
// fold scalar float loads/stores and 4-lane `f32` horizontal sums, and
// promote loop-carried scalar float `BlockParameter`s within the shared
// vector-parameter budget.

use super::*;
use selected_instructions::IeeeFloatArithmeticOperation as FloatOp;
use selected_instructions::scratch::{StampMap, StampSet};
use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;

/// Compact sorted vector map with O(1) in-order append, cache-friendly binary
/// search, contiguous `retain`, and deterministic iteration.
#[derive(Clone)]
struct SortedFlatMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K, V> Default for SortedFlatMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> SortedFlatMap<K, V> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn clear(&mut self) {
        self.entries.clear();
    }

    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().map(|(k, v)| (k, v))
    }

    fn retain(&mut self, mut predicate: impl FnMut(&K, &mut V) -> bool) {
        self.entries.retain_mut(|(k, v)| predicate(k, v));
    }
}

impl<K: Ord, V> SortedFlatMap<K, V> {
    fn get(&self, key: &K) -> Option<&V> {
        let idx = self.entries.partition_point(|(k, _)| k < key);
        self.entries
            .get(idx)
            .filter(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    fn insert(&mut self, key: K, value: V) {
        if let Some((last_key, last_value)) = self.entries.last_mut() {
            match (*last_key).cmp(&key) {
                std::cmp::Ordering::Less => {
                    self.entries.push((key, value));
                    return;
                }
                std::cmp::Ordering::Equal => {
                    *last_value = value;
                    return;
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.entries.push((key, value));
            return;
        }
        let idx = self.entries.partition_point(|(k, _)| k < &key);
        if let Some((existing_key, existing_value)) = self.entries.get_mut(idx)
            && *existing_key == key
        {
            *existing_value = value;
        } else {
            self.entries.insert(idx, (key, value));
        }
    }

    fn remove(&mut self, key: &K) -> Option<V> {
        let idx = self.entries.partition_point(|(k, _)| k < key);
        if self.entries.get(idx).is_some_and(|(k, _)| k == key) {
            Some(self.entries.remove(idx).1)
        } else {
            None
        }
    }

    #[inline]
    fn range_from(&self, mut before: impl FnMut(&K) -> bool) -> &[(K, V)] {
        let start_index = self.entries.partition_point(|(key, _)| before(key));
        &self.entries[start_index..]
    }
}

#[derive(Clone, Copy)]
enum PendingScalarAddr {
    Offset {
        base: VirtualRegisterId,
        byte_offset: u32,
    },
    Indexed {
        base: VirtualRegisterId,
        index: VirtualRegisterId,
        shift: u8,
    },
}

#[derive(Clone, Copy)]
struct PendingScalarLoad {
    load_id: SelectedInstructionId,
    out_idx: usize,
    addr: PendingScalarAddr,
    double: bool,
}

#[derive(Clone, Copy)]
struct ScalarFloatKeys<'a> {
    binary_key: RegisterConstraintKey,
    binary_row: &'a RegisterInstructionConstraint,
    unary_key: RegisterConstraintKey,
    unary_row: &'a RegisterInstructionConstraint,
    compare_key: RegisterConstraintKey,
    compare_row: &'a RegisterInstructionConstraint,
    bits_use_vec128: bool,
    bits_use_float64: bool,
    scalar_float_class: RegisterClassId,
    scalar_float_scalar_type: ScalarType,
    scalar_copy: Option<(RegisterConstraintKey, &'a RegisterInstructionConstraint)>,
    gpr_to_vec32_kind: SelectedInstructionKind,
    gpr_to_vec32_key: RegisterConstraintKey,
    gpr_to_vec32_row: &'a RegisterInstructionConstraint,
    vec32_to_gpr_kind: SelectedInstructionKind,
    vec32_to_gpr_key: RegisterConstraintKey,
    vec32_to_gpr_row: &'a RegisterInstructionConstraint,
    gpr_to_vec64_kind: SelectedInstructionKind,
    gpr_to_vec64_key: RegisterConstraintKey,
    gpr_to_vec64_row: &'a RegisterInstructionConstraint,
    vec64_to_gpr_kind: SelectedInstructionKind,
    vec64_to_gpr_key: RegisterConstraintKey,
    vec64_to_gpr_row: &'a RegisterInstructionConstraint,
    load_32_key: RegisterConstraintKey,
    load_32_row: &'a RegisterInstructionConstraint,
    load_64_key: RegisterConstraintKey,
    load_64_row: &'a RegisterInstructionConstraint,
    store_32_key: RegisterConstraintKey,
    store_32_row: &'a RegisterInstructionConstraint,
    store_64_key: RegisterConstraintKey,
    store_64_row: &'a RegisterInstructionConstraint,
    copy_128: Option<(RegisterConstraintKey, &'a RegisterInstructionConstraint)>,
    shuffle_u32x4: Option<(RegisterConstraintKey, &'a RegisterInstructionConstraint)>,
    add_f32x4: Option<(RegisterConstraintKey, &'a RegisterInstructionConstraint)>,
    float64_to_vec128: Option<(RegisterConstraintKey, &'a RegisterInstructionConstraint)>,
    vec128_to_float64: Option<(RegisterConstraintKey, &'a RegisterInstructionConstraint)>,
    copy_float64: Option<(RegisterConstraintKey, &'a RegisterInstructionConstraint)>,
    gpr64_class: RegisterClassId,
    extend_i64_key: RegisterConstraintKey,
    extend_i64_row: &'a RegisterInstructionConstraint,
    add_i64_key: RegisterConstraintKey,
    add_i64_row: &'a RegisterInstructionConstraint,
}

impl<'a> ScalarFloatKeys<'a> {
    fn resolve(
        environment: &'a ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
        packed_keys: &PackedRegKeys,
        vec128_class: RegisterClassId,
    ) -> Option<Self> {
        let binary_key = keys.scalar_float_binary_reg?;
        let unary_key = keys.scalar_float_unary_reg?;
        let compare_key = keys.scalar_float_compare_reg?;

        let binary_row = environment.constraint(binary_key)?;
        let unary_row = environment.constraint(unary_key)?;
        let compare_row = environment.constraint(compare_key)?;
        let load_32_row = environment.constraint(packed_keys.load_32)?;
        let load_64_row = environment.constraint(packed_keys.load_64)?;
        let store_32_row = environment.constraint(packed_keys.store_32)?;
        let store_64_row = environment.constraint(packed_keys.store_64)?;

        // On x86-64, BitsToFloat*/Float*ToBits operate directly on VECTOR128 (xmm).
        // On AArch64, those bit-transfer instructions use FLOAT64 (d), so we bridge
        // GPR64 <-> VECTOR128 via PackedFromGpr64ZeroExtend / PackedToGpr64 (`fmov d, x` / `fmov x, d`).
        let bits_use_vec128 = if let (
            Some(bits_to_f32_key),
            Some(f32_to_bits_key),
            Some(bits_to_f64_key),
            Some(f64_to_bits_key),
        ) = (
            keys.bits_to_float32,
            keys.float32_to_bits,
            keys.bits_to_float64,
            keys.float64_to_bits,
        ) && let (
            Some(bits_to_f32_row),
            Some(f32_to_bits_row),
            Some(bits_to_f64_row),
            Some(f64_to_bits_row),
        ) = (
            environment.constraint(bits_to_f32_key),
            environment.constraint(f32_to_bits_key),
            environment.constraint(bits_to_f64_key),
            environment.constraint(f64_to_bits_key),
        ) && bits_to_f32_row.operands.get(1)?.class == vec128_class
            && f32_to_bits_row.operands.first()?.class == vec128_class
            && bits_to_f64_row.operands.get(1)?.class == vec128_class
            && f64_to_bits_row.operands.first()?.class == vec128_class
        {
            Some((
                bits_to_f32_key,
                bits_to_f32_row,
                f32_to_bits_key,
                f32_to_bits_row,
                bits_to_f64_key,
                bits_to_f64_row,
                f64_to_bits_key,
                f64_to_bits_row,
            ))
        } else {
            None
        };

        // On AArch64, BitsToFloat*/Float*ToBits and ScalarFloat*Reg use FLOAT64 (d0..d31)
        // while PackedLoad/Store32/64 use VECTOR128 (v0..v31), bridged with 0-byte (when
        // allocated to the same index) Float64ToVector128 / Vector128ToFloat64.
        let (
            bits_use_float64,
            float64_to_vec128,
            vec128_to_float64,
            copy_float64,
            float64_bit_rows,
        ) = if bits_use_vec128.is_none()
            && let (
                Some(f2v_key),
                Some(v2f_key),
                Some(b2f32_key),
                Some(f322b_key),
                Some(b2f64_key),
                Some(f642b_key),
            ) = (
                keys.float64_to_vector128,
                keys.vector128_to_float64,
                keys.bits_to_float32,
                keys.float32_to_bits,
                keys.bits_to_float64,
                keys.float64_to_bits,
            )
            && let (
                Some(f2v_row),
                Some(v2f_row),
                Some(b2f32_row),
                Some(f322b_row),
                Some(b2f64_row),
                Some(f642b_row),
            ) = (
                environment.constraint(f2v_key),
                environment.constraint(v2f_key),
                environment.constraint(b2f32_key),
                environment.constraint(f322b_key),
                environment.constraint(b2f64_key),
                environment.constraint(f642b_key),
            )
            && f2v_row.operands.len() == 2
            && v2f_row.operands.len() == 2
            && f2v_row.operands[1].class == vec128_class
            && v2f_row.operands[0].class == vec128_class
            && f2v_row.operands[0].class == v2f_row.operands[1].class
            && b2f32_row.operands.get(1)?.class == f2v_row.operands[0].class
            && f322b_row.operands.first()?.class == f2v_row.operands[0].class
            && b2f64_row.operands.get(1)?.class == f2v_row.operands[0].class
            && f642b_row.operands.first()?.class == f2v_row.operands[0].class
        {
            let copy_f64 = keys.copy_float64.and_then(|k| {
                let row = environment.constraint(k)?;
                (row.operands.len() == 2
                    && row.operands[0].class == f2v_row.operands[0].class
                    && row.operands[1].class == f2v_row.operands[0].class)
                    .then_some((k, row))
            });
            (
                true,
                Some((f2v_key, f2v_row)),
                Some((v2f_key, v2f_row)),
                copy_f64,
                Some((
                    f2v_row.operands[0].class,
                    b2f32_key,
                    b2f32_row,
                    f322b_key,
                    f322b_row,
                    b2f64_key,
                    b2f64_row,
                    f642b_key,
                    f642b_row,
                )),
            )
        } else {
            (false, None, None, None, None)
        };

        let (
            bits_use_vec128_flag,
            scalar_float_class,
            scalar_float_scalar_type,
            gpr_to_vec32_kind,
            gpr_to_vec32_key,
            gpr_to_vec32_row,
            vec32_to_gpr_kind,
            vec32_to_gpr_key,
            vec32_to_gpr_row,
            gpr_to_vec64_kind,
            gpr_to_vec64_key,
            gpr_to_vec64_row,
            vec64_to_gpr_kind,
            vec64_to_gpr_key,
            vec64_to_gpr_row,
        ) = if let Some((
            bits_to_f32_key,
            bits_to_f32_row,
            f32_to_bits_key,
            f32_to_bits_row,
            bits_to_f64_key,
            bits_to_f64_row,
            f64_to_bits_key,
            f64_to_bits_row,
        )) = bits_use_vec128
        {
            (
                true,
                vec128_class,
                packed_vector_scalar_type(),
                SelectedInstructionKind::BitsToFloat32,
                bits_to_f32_key,
                bits_to_f32_row,
                SelectedInstructionKind::Float32ToBits,
                f32_to_bits_key,
                f32_to_bits_row,
                SelectedInstructionKind::BitsToFloat64,
                bits_to_f64_key,
                bits_to_f64_row,
                SelectedInstructionKind::Float64ToBits,
                f64_to_bits_key,
                f64_to_bits_row,
            )
        } else if let Some((
            f64_class,
            bits_to_f32_key,
            bits_to_f32_row,
            f32_to_bits_key,
            f32_to_bits_row,
            bits_to_f64_key,
            bits_to_f64_row,
            f64_to_bits_key,
            f64_to_bits_row,
        )) = float64_bit_rows
        {
            (
                false,
                f64_class,
                ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary64),
                SelectedInstructionKind::BitsToFloat32,
                bits_to_f32_key,
                bits_to_f32_row,
                SelectedInstructionKind::Float32ToBits,
                f32_to_bits_key,
                f32_to_bits_row,
                SelectedInstructionKind::BitsToFloat64,
                bits_to_f64_key,
                bits_to_f64_row,
                SelectedInstructionKind::Float64ToBits,
                f64_to_bits_key,
                f64_to_bits_row,
            )
        } else {
            let from_gpr_key = packed_keys.from_gpr64_zero_extend;
            let to_gpr_key = keys.packed_to_gpr64?;
            let from_gpr_row = environment.constraint(from_gpr_key)?;
            let to_gpr_row = environment.constraint(to_gpr_key)?;
            if from_gpr_row.operands.get(1)?.class != vec128_class
                || to_gpr_row.operands.first()?.class != vec128_class
            {
                return None;
            }
            (
                false,
                vec128_class,
                packed_vector_scalar_type(),
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                from_gpr_key,
                from_gpr_row,
                SelectedInstructionKind::PackedToGpr64,
                to_gpr_key,
                to_gpr_row,
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                from_gpr_key,
                from_gpr_row,
                SelectedInstructionKind::PackedToGpr64,
                to_gpr_key,
                to_gpr_row,
            )
        };
        if binary_row.operands.len() != 3
            || binary_row.operands[0].class != scalar_float_class
            || binary_row.operands[1].class != scalar_float_class
            || binary_row.operands[2].class != scalar_float_class
            || unary_row.operands.len() != 2
            || unary_row.operands[0].class != scalar_float_class
            || unary_row.operands[1].class != scalar_float_class
            || compare_row.operands.len() != 3
            || compare_row.operands[0].class != scalar_float_class
            || compare_row.operands[1].class != scalar_float_class
        {
            return None;
        }
        let copy_128 = packed_keys
            .copy_128_reg
            .and_then(|k| Some((k, environment.constraint(k)?)));
        let shuffle_u32x4 = (scalar_float_class == vec128_class)
            .then(|| {
                packed_keys
                    .shuffle_u32x4_reg
                    .and_then(|k| Some((k, environment.constraint(k)?)))
            })
            .flatten();
        let add_f32x4 = (scalar_float_class == vec128_class)
            .then(|| {
                packed_keys
                    .add_f32x4_reg
                    .and_then(|k| Some((k, environment.constraint(k)?)))
            })
            .flatten();
        let scalar_copy = if scalar_float_class == vec128_class {
            copy_128
        } else {
            copy_float64
        };
        let extend_i64_row = environment.constraint(keys.extend_integer_word)?;
        let add_i64_row = environment.constraint(keys.add_i64)?;
        let gpr64_class = extend_i64_row.operands.first()?.class;

        Some(Self {
            binary_key,
            binary_row,
            unary_key,
            unary_row,
            compare_key,
            compare_row,
            bits_use_vec128: bits_use_vec128_flag,
            bits_use_float64,
            scalar_float_class,
            scalar_float_scalar_type,
            scalar_copy,
            gpr_to_vec32_kind,
            gpr_to_vec32_key,
            gpr_to_vec32_row,
            vec32_to_gpr_kind,
            vec32_to_gpr_key,
            vec32_to_gpr_row,
            gpr_to_vec64_kind,
            gpr_to_vec64_key,
            gpr_to_vec64_row,
            vec64_to_gpr_kind,
            vec64_to_gpr_key,
            vec64_to_gpr_row,
            load_32_key: packed_keys.load_32,
            load_32_row,
            load_64_key: packed_keys.load_64,
            load_64_row,
            store_32_key: packed_keys.store_32,
            store_32_row,
            store_64_key: packed_keys.store_64,
            store_64_row,
            copy_128,
            shuffle_u32x4,
            add_f32x4,
            float64_to_vec128,
            vec128_to_float64,
            copy_float64,
            gpr64_class,
            extend_i64_key: keys.extend_integer_word,
            extend_i64_row,
            add_i64_key: keys.add_i64,
            add_i64_row,
        })
    }
}

fn has_fixed_or_tied(inst: &SelectedInstruction) -> bool {
    inst.operands.iter().any(|o| {
        o.fixed_view.is_some()
            || o.tied_to.is_some()
            || (o.access != RegisterOperandAccess::Def && o.early_clobber)
    })
}

fn row_preserves_implicit_effects(
    inst: &SelectedInstruction,
    target_row: &RegisterInstructionConstraint,
) -> bool {
    inst.implicit_defs
        .iter()
        .all(|u| target_row.implicit_defs.contains(u))
        && inst
            .implicit_uses
            .iter()
            .all(|u| target_row.implicit_uses.contains(u))
}

fn alloc_gpr64_vreg(
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    gpr64_class: RegisterClassId,
    inst_id: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg_id);
    *next_vreg_id += 1;
    added_vregs.push(VirtualRegister {
        id,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"),
        ),
        class: gpr64_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: inst_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn alloc_scalar_float_vreg(
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    sf: &ScalarFloatKeys<'_>,
    inst_id: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg_id);
    *next_vreg_id += 1;
    added_vregs.push(VirtualRegister {
        id,
        scalar_type: sf.scalar_float_scalar_type,
        class: sf.scalar_float_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: inst_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn alloc_vec128_vreg(
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    vec128_class: RegisterClassId,
    inst_id: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg_id);
    *next_vreg_id += 1;
    added_vregs.push(VirtualRegister {
        id,
        scalar_type: packed_vector_scalar_type(),
        class: vec128_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: inst_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn build_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    vregs: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint: key,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance,
    }
}

fn is_supported_binary(op: FloatOp) -> bool {
    matches!(
        op,
        FloatOp::Add
            | FloatOp::Subtract
            | FloatOp::Multiply
            | FloatOp::Divide
            | FloatOp::Minimum
            | FloatOp::Maximum
    )
}

fn is_supported_unary(op: FloatOp) -> bool {
    matches!(op, FloatOp::SquareRoot | FloatOp::ConvertFormat)
}

fn is_supported_compare(op: FloatOp) -> bool {
    matches!(
        op,
        FloatOp::Compare(
            Rel::Equal
                | Rel::NotEqual
                | Rel::Less
                | Rel::LessOrEqual
                | Rel::Greater
                | Rel::GreaterOrEqual
        )
    )
}

#[derive(Clone, Copy)]
struct FloatBlockParam {
    orig_param_idx: usize,
    param_gpr: VirtualRegisterId,
    double: bool,
    param_xmm: VirtualRegisterId,
    param_source_value: ValueId,
}

fn ranges_overlap(off_a: u32, len_a: u32, off_b: u32, len_b: u32) -> bool {
    let end_a = u64::from(off_a) + u64::from(len_a);
    let end_b = u64::from(off_b) + u64::from(len_b);
    u64::from(off_a) < end_b && u64::from(off_b) < end_a
}

/// Matches a 4-lane binary32 horizontal sum tree `((a0 + a1) + (b0 + b1))`
/// over one `Lanes<f32, 4>` vector, returning `(shuf1_ctrl, swap_vaddps, shuf2_ctrl, swap_vaddss)`
/// that preserves exact IEEE-754 operand order.
fn match_f32x4_hsum_tree(a: (u8, u8), b: (u8, u8)) -> Option<(u8, bool, u8, bool)> {
    match (a, b) {
        ((0, 2), (1, 3)) => Some((0x0e, false, 0x01, false)),
        ((1, 3), (0, 2)) => Some((0x0e, false, 0x01, true)),
        ((2, 0), (3, 1)) => Some((0x0e, true, 0x01, false)),
        ((3, 1), (2, 0)) => Some((0x0e, true, 0x01, true)),
        ((0, 1), (2, 3)) => Some((0xb1, false, 0x02, false)),
        ((2, 3), (0, 1)) => Some((0xb1, false, 0x02, true)),
        ((1, 0), (3, 2)) => Some((0xb1, true, 0x02, false)),
        ((3, 2), (1, 0)) => Some((0xb1, true, 0x02, true)),
        _ => None,
    }
}

fn collect_non_escaping_frame_addrs(
    function: &SelectedFunction,
    is_non_escaping_slot: &impl Fn(LocalStorageSlotId) -> bool,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
) -> StampMap<(LocalStorageSlotId, u32)> {
    let mut map: StampMap<(LocalStorageSlotId, u32)> = StampMap::new();
    let mut roots: Vec<VirtualRegisterId> = Vec::new();
    let mut prop_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Frame-pointer roots and propagation track only FrameAddress, AddressOffset, and CopyI64.
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1 && is_non_escaping_slot(slot) => {
                    let dst = inst.operands[0].virtual_register;
                    if !is_multi_def(dst) && !map.contains_key(dst.0) {
                        map.insert(dst.0, (slot, byte_offset));
                        roots.push(dst);
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        prop_edges.push((src, dst, byte_offset));
                    }
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        prop_edges.push((src, dst, 0));
                    }
                }
                _ => {}
            }
        }
    }
    propagate_frame_addr_edges_worklist(roots, &mut prop_edges, &mut map);
    map
}

fn propagate_frame_addr_edges_worklist(
    mut worklist: Vec<VirtualRegisterId>,
    prop_edges: &mut [(VirtualRegisterId, VirtualRegisterId, u32)],
    map: &mut StampMap<(LocalStorageSlotId, u32)>,
) {
    if worklist.is_empty() || prop_edges.is_empty() {
        return;
    }
    if !prop_edges.is_sorted_by_key(|edge| edge.0.0) {
        prop_edges.sort_by_key(|edge| edge.0.0);
    }
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let src_vreg = worklist[head_index];
        head_index += 1;
        let Some(&(slot, base_offset)) = map.get(src_vreg.0) else {
            continue;
        };
        let start_edge = prop_edges.partition_point(|edge| edge.0.0 < src_vreg.0);
        for &(edge_src, dst_vreg, byte_offset) in &prop_edges[start_edge..] {
            if edge_src != src_vreg {
                break;
            }
            if !map.contains_key(dst_vreg.0)
                && let Some(sum) = base_offset.checked_add(byte_offset)
            {
                map.insert(dst_vreg.0, (slot, sum));
                worklist.push(dst_vreg);
            }
        }
    }
}

pub(super) fn promote_scalar_floats(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    is_non_escaping_slot: impl Fn(LocalStorageSlotId) -> bool,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    next_value_id: &mut u64,
    parameter_budget: &mut VectorParameterBudget,
    folded_ext_load_groups: &mut Vec<FoldedExtLoadGroup>,
) {
    if !function.boundary_settlements.is_empty() {
        return;
    }
    let Some(sf) = ScalarFloatKeys::resolve(environment, keys, packed_keys, vec128_class) else {
        return;
    };
    let check_packed_store_128 = sf.scalar_float_class == vec128_class;
    let has_candidate = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|inst| {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Fast pre-scan checks only instructions that can trigger scalar-float promotion rewrites.
            match inst.kind {
                SelectedInstructionKind::NearestIeeeFloatArithmetic { form } => {
                    is_supported_binary(form.operation)
                        || is_supported_unary(form.operation)
                        || is_supported_compare(form.operation)
                }
                SelectedInstructionKind::BitsToFloat32
                | SelectedInstructionKind::BitsToFloat64
                | SelectedInstructionKind::Float32ToBits
                | SelectedInstructionKind::Float64ToBits => true,
                SelectedInstructionKind::ScalarFloatBinaryReg { form } => {
                    form.is_binary32() && form.operation == FloatOp::Add
                }
                SelectedInstructionKind::PackedStore128 { .. } => check_packed_store_128,
                _ => false,
            }
        })
    });
    if !has_candidate {
        return;
    }

    let global_frame_addrs =
        collect_non_escaping_frame_addrs(function, &is_non_escaping_slot, &is_multi_def);

    let mut obligation_read_insts = InstSet::new();
    for access in &function.memory_accesses {
        if licm::is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction);
        }
    }

    let flag_units = environment
        .physical()
        .model()
        .view_named("condition_flags")
        .or_else(|| environment.physical().model().view_named("nzcv"))
        .map_or(&[][..], |view| view.units.as_slice());
    let touches_flags = |units: &[register_model::RegisterUnitId]| {
        !flag_units.is_empty() && units.iter().any(|u| flag_units.contains(u))
    };
    let row_clobbers_flags = |row: &RegisterInstructionConstraint| {
        touches_flags(&row.implicit_defs) || touches_flags(&row.clobbers)
    };
    let indexed_addr_clobbers_flags =
        row_clobbers_flags(sf.extend_i64_row) || row_clobbers_flags(sf.add_i64_row);
    let edge_materialization_clobbers_flags = row_clobbers_flags(sf.gpr_to_vec32_row)
        || row_clobbers_flags(sf.gpr_to_vec64_row)
        || row_clobbers_flags(sf.load_32_row)
        || row_clobbers_flags(sf.load_64_row)
        || sf.shuffle_u32x4.is_some_and(|(_, r)| row_clobbers_flags(r))
        || sf
            .vec128_to_float64
            .is_some_and(|(_, r)| row_clobbers_flags(r))
        || sf.scalar_copy.is_some_and(|(_, r)| row_clobbers_flags(r));
    let scalar_op_clobbers_flags = row_clobbers_flags(sf.binary_row)
        || row_clobbers_flags(sf.unary_row)
        || row_clobbers_flags(sf.compare_row)
        || row_clobbers_flags(sf.vec32_to_gpr_row)
        || row_clobbers_flags(sf.vec64_to_gpr_row)
        || row_clobbers_flags(sf.store_32_row)
        || row_clobbers_flags(sf.store_64_row)
        || sf.add_f32x4.is_some_and(|(_, r)| row_clobbers_flags(r))
        || sf.copy_128.is_some_and(|(_, r)| row_clobbers_flags(r))
        || sf.copy_float64.is_some_and(|(_, r)| row_clobbers_flags(r))
        || sf
            .float64_to_vec128
            .is_some_and(|(_, r)| row_clobbers_flags(r));
    let track_flags_liveness = !flag_units.is_empty()
        && (indexed_addr_clobbers_flags
            || edge_materialization_clobbers_flags
            || scalar_op_clobbers_flags);
    let flags_live_on_entry = if track_flags_liveness {
        strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units)
    } else {
        vec![false; function.blocks.len()]
    };

    let initial_next_vreg_id = *next_vreg_id;
    let mut added_vregs: Vec<VirtualRegister> = Vec::new();

    // Pass A: Discover promotable scalar float BlockParameters on loop/merge blocks
    // (exact same edge-shape contract as VecBlockParam in vector_promotion.rs).
    let block_count = function.blocks.len();
    let mut block_index_by_id: StampMap<usize> = StampMap::with_capacity(block_count);
    for (i, b) in function.blocks.iter().enumerate() {
        block_index_by_id.insert(b.id.0, i);
    }
    // Flat CSR representation of incoming edges per block.
    let mut incoming_counts: Vec<usize> = vec![0; block_count];
    let mut total_incoming = 0usize;
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            if let Some(&dst_idx) = block_index_by_id.get(succ.block.0) {
                incoming_counts[dst_idx] += 1;
                total_incoming += 1;
            }
        }
    }
    let mut incoming_offsets: Vec<usize> = Vec::with_capacity(block_count + 1);
    let mut running_offset = 0usize;
    for &count in &incoming_counts {
        incoming_offsets.push(running_offset);
        running_offset += count;
    }
    incoming_offsets.push(running_offset);
    let mut incoming_data: Vec<(usize, usize)> = vec![(0, 0); total_incoming];
    incoming_counts.copy_from_slice(&incoming_offsets[..block_count]);
    for (src_idx, block) in function.blocks.iter().enumerate() {
        for (edge_ord, succ) in terminator_successors(&block.terminator).iter().enumerate() {
            if let Some(&dst_idx) = block_index_by_id.get(succ.block.0) {
                let write_pos = incoming_counts[dst_idx];
                incoming_data[write_pos] = (src_idx, edge_ord);
                incoming_counts[dst_idx] = write_pos + 1;
            }
        }
    }

    // Only promote float BlockParameters that are actually consumed by a supported scalar float op
    // (or transitively feed another such BlockParameter), to avoid unnecessary conversions on
    // pass-through float values that never do arithmetic.
    let mut float_used_vregs = StampSet::new();
    let mut any_float_used = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::NearestIeeeFloatArithmetic { form } = inst.kind
                && (is_supported_binary(form.operation)
                    || is_supported_unary(form.operation)
                    || is_supported_compare(form.operation))
            {
                for op in &inst.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) {
                        float_used_vregs.insert(op.virtual_register.0);
                        any_float_used = true;
                    }
                }
            }
        }
    }

    let mut block_float_param_offsets: Vec<usize> = Vec::new();
    let mut block_float_params: Vec<FloatBlockParam> = Vec::new();
    const MAX_FLOAT_PARAMS_PER_BLOCK: usize = 6;
    if sf.scalar_copy.is_some() && any_float_used {
        const NO_PARAM: u32 = u32::MAX;
        let mut max_existing_param_by_block: Vec<u32> = vec![NO_PARAM; block_count];
        let mut vreg_classes: StampMap<RegisterClassId> =
            StampMap::with_capacity(function.virtual_registers.len());
        let mut all_float_candidates: Vec<(usize, usize, VirtualRegisterId, bool)> = Vec::new();
        for r in &function.virtual_registers {
            vreg_classes.insert(r.id.0, r.class);
            let VirtualRegisterOrigin::BlockParameter {
                block,
                parameter_index,
                ..
            } = r.origin
            else {
                continue;
            };
            let Some(&b_pos) = block_index_by_id.get(block.0) else {
                continue;
            };
            let param_u32 = u32::try_from(parameter_index).unwrap_or(NO_PARAM - 1);
            let slot_max = &mut max_existing_param_by_block[b_pos];
            *slot_max = if *slot_max == NO_PARAM {
                param_u32
            } else {
                (*slot_max).max(param_u32)
            };
            if float_used_vregs.contains(r.id.0)
                && !is_multi_def(r.id)
                && r.class == sf.gpr64_class
                && let ScalarType::IeeeFloat(fmt) = r.scalar_type
            {
                let double = fmt != semantic_vocabulary::IeeeFloatFormat::Binary32;
                all_float_candidates.push((b_pos, parameter_index, r.id, double));
            }
        }
        if !all_float_candidates.is_empty() {
            if !all_float_candidates
                .is_sorted_by_key(|&(b_pos, param_index, _, _)| (b_pos, param_index))
            {
                all_float_candidates
                    .sort_unstable_by_key(|&(b_pos, param_index, _, _)| (b_pos, param_index));
            }

            block_float_param_offsets.reserve(block_count + 1);
            block_float_param_offsets.push(0);
            let mut cand_cursor = 0usize;
            for b in 0..block_count {
                while cand_cursor < all_float_candidates.len()
                    && all_float_candidates[cand_cursor].0 < b
                {
                    cand_cursor += 1;
                }
                let cand_start = cand_cursor;
                while cand_cursor < all_float_candidates.len()
                    && all_float_candidates[cand_cursor].0 == b
                {
                    cand_cursor += 1;
                }
                if cand_start == cand_cursor {
                    block_float_param_offsets.push(block_float_params.len());
                    continue;
                }
                let block_id = function.blocks[b].id;
                let b_incoming = &incoming_data[incoming_offsets[b]..incoming_offsets[b + 1]];
                if block_id == function.entry_block || b_incoming.is_empty() {
                    block_float_param_offsets.push(block_float_params.len());
                    continue;
                }
                let SelectedBlockOrigin::Source(source_block) = function.blocks[b].origin else {
                    block_float_param_offsets.push(block_float_params.len());
                    continue;
                };
                let mut base_len: Option<usize> = None;
                let mut edges_ok = true;
                for &(pred, edge_ord) in b_incoming {
                    let pred_term = &function.blocks[pred].terminator;
                    if edge_materialization_clobbers_flags {
                        let pred_term_inst = terminator_instruction(pred_term);
                        let pred_flags_live_at_term = touches_flags(&pred_term_inst.implicit_uses)
                            || terminator_successors(pred_term).iter().any(|s| {
                                block_index_by_id
                                    .get(s.block.0)
                                    .is_some_and(|&succ_idx| flags_live_on_entry[succ_idx])
                            });
                        if pred_flags_live_at_term {
                            edges_ok = false;
                            break;
                        }
                    }
                    let succs = terminator_successors(pred_term);
                    let edge = &succs[edge_ord];
                    if !matches!(
                        edge.role,
                        SelectedSuccessorRole::Semantic
                            | SelectedSuccessorRole::EdgeTransferContinuation
                    ) || edge.structural_case.is_some()
                    {
                        edges_ok = false;
                        break;
                    }
                    if let Some(prev_len) = base_len {
                        if prev_len != edge.bindings.len() {
                            edges_ok = false;
                            break;
                        }
                    } else {
                        base_len = Some(edge.bindings.len());
                    }
                }
                let Some(base_len) = base_len.filter(|_| edges_ok) else {
                    block_float_param_offsets.push(block_float_params.len());
                    continue;
                };
                let max_slot = max_existing_param_by_block[b];
                let existing_params_ok = max_slot == NO_PARAM || (max_slot as usize) < base_len;
                if !existing_params_ok {
                    block_float_param_offsets.push(block_float_params.len());
                    continue;
                }

                let block_param_start = block_float_params.len();
                let mut param_idx = base_len;
                for &(_, orig_param_idx, param_gpr, double) in
                    &all_float_candidates[cand_start..cand_cursor]
                {
                    if orig_param_idx >= base_len {
                        continue;
                    }
                    let all_reg = b_incoming.iter().all(|&(pred, edge_ord)| {
                        let pred_term = &function.blocks[pred].terminator;
                        let pred_term_inst = terminator_instruction(pred_term);
                        let succs = terminator_successors(pred_term);
                        matches!(
                            succs[edge_ord].bindings[orig_param_idx].transport,
                            SelectedValueTransport::Registers {
                                argument,
                                parameter,
                            } if parameter == param_gpr
                                && vreg_classes.get(argument.0).copied() == Some(sf.gpr64_class)
                                && !pred_term_inst.operands.iter().any(|op| {
                                    op.virtual_register == argument
                                        && matches!(
                                            op.access,
                                            RegisterOperandAccess::Def
                                                | RegisterOperandAccess::UseDef
                                        )
                                })
                        )
                    });
                    if !all_reg {
                        continue;
                    }
                    if block_float_params.len() - block_param_start >= MAX_FLOAT_PARAMS_PER_BLOCK {
                        break;
                    }
                    let Ok(position) = u32::try_from(param_idx) else {
                        break;
                    };
                    if !parameter_budget.reserve(b) {
                        break;
                    }
                    let param_xmm = VirtualRegisterId(*next_vreg_id);
                    *next_vreg_id = next_vreg_id.saturating_add(1);
                    let param_source_value = alloc_value_id(next_value_id);
                    added_vregs.push(VirtualRegister {
                        id: param_xmm,
                        scalar_type: sf.scalar_float_scalar_type,
                        class: sf.scalar_float_class,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            source_value: param_source_value,
                            block: block_id,
                            parameter_index: param_idx,
                        },
                        definition_site: Some(ValueDefinitionSite::BlockParameter {
                            block: source_block,
                            position,
                        }),
                        entry_fixed_view: None,
                    });
                    block_float_params.push(FloatBlockParam {
                        orig_param_idx,
                        param_gpr,
                        double,
                        param_xmm,
                        param_source_value,
                    });
                    param_idx += 1;
                }
                block_float_param_offsets.push(block_float_params.len());
            }
            if block_float_params.is_empty() {
                block_float_param_offsets.clear();
            }
        }
    }

    let float_params_for_block = |b_idx: usize| -> &[FloatBlockParam] {
        if block_float_params.is_empty() {
            &[]
        } else {
            &block_float_params
                [block_float_param_offsets[b_idx]..block_float_param_offsets[b_idx + 1]]
        }
    };

    // In valid SSA, any block that uses a BlockParameter `param_gpr` is dominated by its
    // defining block, so its shadow `param_xmm` (defined at the exact same block entry) is
    // live and available at every use site across the loop body and exit blocks.
    let mut global_param_xmm: SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId> =
        SortedFlatMap::new();
    for fp in &block_float_params {
        global_param_xmm.insert((fp.param_gpr, fp.double), fp.param_xmm);
    }

    // Track GPR vregs with at least one non-float-promotable, width-mismatched,
    // cross-block, or edge-bound use (propagated backward across `CopyI64`) so
    // folding a `pending_loads` entry never steals non-empty provenance from a
    // load instruction that must survive for a GPR use.
    let mut load_def_block: StampMap<usize> = StampMap::new();
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::CopyI64
            ) && inst.operands.len() == 2
            {
                let dst = inst.operands[1].virtual_register;
                if !is_multi_def(dst) {
                    load_def_block.insert(dst.0, b_idx);
                }
            } else if matches!(
                inst.kind,
                SelectedInstructionKind::Load32Indexed | SelectedInstructionKind::Load64Indexed
            ) && inst.operands.len() == 3
            {
                let dst = inst.operands[2].virtual_register;
                if !is_multi_def(dst) {
                    load_def_block.insert(dst.0, b_idx);
                }
            }
        }
    }
    let mut non_f32_gpr_uses = StampSet::new();
    let mut non_f64_gpr_uses = StampSet::new();
    let mut copy_use_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let arch = environment.physical().model().architecture;
    let mark_both = |v: VirtualRegisterId, s32: &mut StampSet, s64: &mut StampSet| {
        s32.insert(v.0);
        s64.insert(v.0);
    };
    let mark_other_width =
        |v: VirtualRegisterId, double: bool, s32: &mut StampSet, s64: &mut StampSet| {
            if double {
                s32.insert(v.0);
            } else {
                s64.insert(v.0);
            }
        };
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            let mut cross_block_operand = false;
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) && load_def_block
                    .get(op.virtual_register.0)
                    .is_some_and(|&def_b| def_b != b_idx)
                {
                    mark_both(
                        op.virtual_register,
                        &mut non_f32_gpr_uses,
                        &mut non_f64_gpr_uses,
                    );
                    cross_block_operand = true;
                }
            }
            if !has_fixed_or_tied(inst) {
                #[allow(clippy::wildcard_enum_match_arm)]
                match inst.kind {
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                        if (is_supported_binary(form.operation)
                            || is_supported_compare(form.operation))
                            && inst.operands.len() == 3 =>
                    {
                        let double = !form.is_binary32();
                        mark_other_width(
                            inst.operands[0].virtual_register,
                            double,
                            &mut non_f32_gpr_uses,
                            &mut non_f64_gpr_uses,
                        );
                        mark_other_width(
                            inst.operands[1].virtual_register,
                            double,
                            &mut non_f32_gpr_uses,
                            &mut non_f64_gpr_uses,
                        );
                        continue;
                    }
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                        if is_supported_unary(form.operation) && inst.operands.len() == 2 =>
                    {
                        let dst_double = !form.is_binary32();
                        let src_double = if form.operation == FloatOp::SquareRoot {
                            dst_double
                        } else {
                            !dst_double
                        };
                        mark_other_width(
                            inst.operands[0].virtual_register,
                            src_double,
                            &mut non_f32_gpr_uses,
                            &mut non_f64_gpr_uses,
                        );
                        continue;
                    }
                    SelectedInstructionKind::BitsToFloat32
                        if (sf.bits_use_vec128 || sf.bits_use_float64)
                            && inst.operands.len() == 2 =>
                    {
                        non_f64_gpr_uses.insert(inst.operands[0].virtual_register.0);
                        continue;
                    }
                    SelectedInstructionKind::BitsToFloat64
                        if (sf.bits_use_vec128 || sf.bits_use_float64)
                            && inst.operands.len() == 2 =>
                    {
                        non_f32_gpr_uses.insert(inst.operands[0].virtual_register.0);
                        continue;
                    }
                    SelectedInstructionKind::CopyI64
                        if inst.operands.len() == 2 && !cross_block_operand =>
                    {
                        copy_use_edges.push((
                            inst.operands[0].virtual_register,
                            inst.operands[1].virtual_register,
                        ));
                        continue;
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size: byte_size @ (4 | 8),
                    } if inst.operands.len() == 2
                        && packed_mem_offset_supported(arch, byte_offset, u32::from(byte_size)) =>
                    {
                        mark_both(
                            inst.operands[0].virtual_register,
                            &mut non_f32_gpr_uses,
                            &mut non_f64_gpr_uses,
                        );
                        mark_other_width(
                            inst.operands[1].virtual_register,
                            byte_size == 8,
                            &mut non_f32_gpr_uses,
                            &mut non_f64_gpr_uses,
                        );
                        continue;
                    }
                    _ => {}
                }
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    mark_both(
                        op.virtual_register,
                        &mut non_f32_gpr_uses,
                        &mut non_f64_gpr_uses,
                    );
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if matches!(
                op.access,
                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
            ) {
                mark_both(
                    op.virtual_register,
                    &mut non_f32_gpr_uses,
                    &mut non_f64_gpr_uses,
                );
            }
        }
        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                    mark_both(argument, &mut non_f32_gpr_uses, &mut non_f64_gpr_uses);
                }
            }
            for sb in &succ.structural_bindings {
                match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: r,
                        ..
                    } => {
                        mark_both(r, &mut non_f32_gpr_uses, &mut non_f64_gpr_uses);
                    }
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Local(_),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Local(_),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer, ..
                } = case.source
                {
                    mark_both(pointer, &mut non_f32_gpr_uses, &mut non_f64_gpr_uses);
                }
                for payload in &case.payloads {
                    if let selected_instructions::SelectedCasePayloadTransport::Registers {
                        argument,
                        ..
                    } = payload.transport
                    {
                        mark_both(argument, &mut non_f32_gpr_uses, &mut non_f64_gpr_uses);
                    }
                }
            }
        }
    }
    if !copy_use_edges.is_empty() {
        copy_use_edges.sort_unstable_by_key(|&(_, dst)| dst.0);
        for set in [&mut non_f32_gpr_uses, &mut non_f64_gpr_uses] {
            let mut worklist: Vec<u32> = copy_use_edges
                .iter()
                .filter_map(|&(_, dst)| set.contains(dst.0).then_some(dst.0))
                .collect();
            while let Some(dst_id) = worklist.pop() {
                let start = copy_use_edges.partition_point(|&(_, dst)| dst.0 < dst_id);
                for &(src, dst) in &copy_use_edges[start..] {
                    if dst.0 != dst_id {
                        break;
                    }
                    if set.insert(src.0) {
                        worklist.push(src.0);
                    }
                }
            }
        }
    }

    // Pass B: Promote instructions per block (pre-seeded with shadow VECTOR128 BlockParameters,
    // and inheriting `gpr_to_xmm` across single-predecessor edges such as EdgeTransfer blocks
    // so loop back-edges pass promoted XMM registers directly with zero GPR<->XMM round-trips).
    let multi_block = block_count > 1;
    let mut exit_gpr_to_xmm: Vec<
        Option<SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId>>,
    > = if multi_block {
        vec![None; block_count]
    } else {
        Vec::new()
    };
    let mut exit_gpr_to_f64: Vec<
        Option<SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId>>,
    > = if multi_block {
        vec![None; block_count]
    } else {
        Vec::new()
    };
    // Compute a simple reverse postorder from entry_block so single predecessors are visited first.
    let mut rpo: Vec<usize> = Vec::with_capacity(block_count);
    let mut reachable = vec![false; block_count];
    if block_count == 1 {
        rpo.push(0);
        reachable[0] = true;
    } else if block_count > 1 {
        let entry_idx = block_index_by_id
            .get(function.entry_block.0)
            .copied()
            .unwrap_or(0);
        let mut stack: Vec<(usize, bool)> = vec![(entry_idx, false)];
        while let Some((u, expanded)) = stack.pop() {
            if expanded {
                rpo.push(u);
                continue;
            }
            if reachable[u] {
                continue;
            }
            reachable[u] = true;
            stack.push((u, true));
            for succ in terminator_successors(&function.blocks[u].terminator) {
                if let Some(&v) = block_index_by_id.get(succ.block.0)
                    && !reachable[v]
                {
                    stack.push((v, false));
                }
            }
        }
        rpo.reverse();
        for (i, &was_visited) in reachable.iter().enumerate() {
            if !was_visited {
                rpo.push(i);
            }
        }
    }

    let mut rebound_defs: SortedFlatMap<
        (VirtualRegisterId, SelectedInstructionId),
        SelectedInstructionId,
    > = SortedFlatMap::new();
    let mut edge_seen_args = StampSet::new();
    let mut block_defined_vregs = StampSet::new();
    let mut pending_loads: SortedFlatMap<VirtualRegisterId, PendingScalarLoad> =
        SortedFlatMap::new();
    let mut local_vec128_stores: SortedFlatMap<(LocalStorageSlotId, u32), VirtualRegisterId> =
        SortedFlatMap::new();
    let mut pending_vec_lanes: SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, u8)> =
        SortedFlatMap::new();
    let mut pending_lane_add: SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, u8, u8)> =
        SortedFlatMap::new();
    let mut shifted_by: SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, u8)> =
        SortedFlatMap::new();
    let mut shifted_vregs: SortedFlatMap<(VirtualRegisterId, u8), VirtualRegisterId> =
        SortedFlatMap::new();
    let mut indexed_addrs: SortedFlatMap<
        (VirtualRegisterId, VirtualRegisterId, u8),
        VirtualRegisterId,
    > = SortedFlatMap::new();
    let mut outgoing_targets: Vec<(usize, usize)> = Vec::new();

    for b_idx in rpo {
        let b_incoming = &incoming_data[incoming_offsets[b_idx]..incoming_offsets[b_idx + 1]];
        let mut gpr_to_xmm: SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId> =
            if multi_block
                && reachable[b_idx]
                && b_incoming.len() == 1
                && let Some(pred_map) = &exit_gpr_to_xmm[b_incoming[0].0]
            {
                pred_map.clone()
            } else {
                global_param_xmm.clone()
            };
        for fp in float_params_for_block(b_idx) {
            gpr_to_xmm.insert((fp.param_gpr, fp.double), fp.param_xmm);
        }
        let mut gpr_to_f64: SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId> =
            if multi_block
                && reachable[b_idx]
                && b_incoming.len() == 1
                && let Some(pred_map) = &exit_gpr_to_f64[b_incoming[0].0]
            {
                pred_map.clone()
            } else {
                SortedFlatMap::new()
            };
        pending_loads.clear();
        local_vec128_stores.clear();
        pending_vec_lanes.clear();
        pending_lane_add.clear();
        shifted_by.clear();
        shifted_vregs.clear();
        indexed_addrs.clear();
        let mut out: Vec<SelectedInstruction> =
            Vec::with_capacity(function.blocks[b_idx].instructions.len());

        let invalidate_vreg =
            |vreg: VirtualRegisterId,
             gpr_to_xmm: &mut SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId>,
             gpr_to_f64: &mut SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId>,
             pending_loads: &mut SortedFlatMap<VirtualRegisterId, PendingScalarLoad>,
             local_vec128_stores: &mut SortedFlatMap<
                (LocalStorageSlotId, u32),
                VirtualRegisterId,
            >,
             pending_vec_lanes: &mut SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, u8)>,
             pending_lane_add: &mut SortedFlatMap<
                VirtualRegisterId,
                (VirtualRegisterId, u8, u8),
            >,
             shifted_by: &mut SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, u8)>,
             shifted_vregs: &mut SortedFlatMap<(VirtualRegisterId, u8), VirtualRegisterId>,
             indexed_addrs: &mut SortedFlatMap<
                (VirtualRegisterId, VirtualRegisterId, u8),
                VirtualRegisterId,
            >| {
                if !gpr_to_xmm.is_empty() {
                    gpr_to_xmm.remove(&(vreg, false));
                    gpr_to_xmm.remove(&(vreg, true));
                    gpr_to_xmm.retain(|_, &mut xmm| xmm != vreg);
                }
                if !gpr_to_f64.is_empty() {
                    gpr_to_f64.remove(&(vreg, false));
                    gpr_to_f64.remove(&(vreg, true));
                    gpr_to_f64.retain(|_, &mut f| f != vreg);
                }
                if !pending_loads.is_empty() {
                    pending_loads.remove(&vreg);
                    pending_loads.retain(|_, l| match l.addr {
                        PendingScalarAddr::Offset { base, .. } => base != vreg,
                        PendingScalarAddr::Indexed { base, index, .. } => {
                            base != vreg && index != vreg
                        }
                    });
                }
                if !local_vec128_stores.is_empty() {
                    local_vec128_stores.retain(|_, &mut v| v != vreg);
                }
                if !pending_vec_lanes.is_empty() {
                    pending_vec_lanes.remove(&vreg);
                    pending_vec_lanes.retain(|_, &mut (v, _)| v != vreg);
                }
                if !pending_lane_add.is_empty() {
                    pending_lane_add.remove(&vreg);
                    pending_lane_add.retain(|_, &mut (v, _, _)| v != vreg);
                }
                if !shifted_by.is_empty() {
                    shifted_by.remove(&vreg);
                    shifted_by.retain(|_, (idx, _)| *idx != vreg);
                }
                if !shifted_vregs.is_empty() {
                    shifted_vregs.retain(|&(idx, _), &mut dst| idx != vreg && dst != vreg);
                }
                if !indexed_addrs.is_empty() {
                    indexed_addrs.retain(|&(base, idx, _), &mut dst| {
                        base != vreg && idx != vreg && dst != vreg
                    });
                }
            };

        let ensure_xmm =
            |gpr: VirtualRegisterId,
             double: bool,
             out: &mut Vec<SelectedInstruction>,
             gpr_to_xmm: &mut SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId>,
             gpr_to_f64: &SortedFlatMap<(VirtualRegisterId, bool), VirtualRegisterId>,
             pending_vec_lanes: &SortedFlatMap<VirtualRegisterId, (VirtualRegisterId, u8)>,
             pending_loads: &mut SortedFlatMap<VirtualRegisterId, PendingScalarLoad>,
             next_inst_id: &mut u32,
             next_vreg_id: &mut u32,
             added_vregs: &mut Vec<VirtualRegister>,
             folded_ext_load_groups: &mut Vec<FoldedExtLoadGroup>|
             -> VirtualRegisterId {
                if let Some(&xmm) = gpr_to_xmm.get(&(gpr, double)) {
                    return xmm;
                }
                if !double
                    && sf.scalar_float_class == vec128_class
                    && let Some(&(vec_vreg, lane)) = pending_vec_lanes.get(&gpr)
                {
                    if lane == 0 {
                        if !is_multi_def(gpr) {
                            gpr_to_xmm.insert((gpr, false), vec_vreg);
                        }
                        return vec_vreg;
                    }
                    if let Some((shuf_key, shuf_row)) = sf.shuffle_u32x4 {
                        let shuf_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let xmm =
                            alloc_vec128_vreg(next_vreg_id, added_vregs, vec128_class, shuf_id, 1);
                        out.push(build_inst(
                            shuf_id,
                            SelectedInstructionKind::PackedShuffleU32x4Reg { control: lane },
                            shuf_key,
                            shuf_row,
                            &[vec_vreg, xmm],
                            SelectedInstructionProvenance::default(),
                        ));
                        if !is_multi_def(gpr) {
                            gpr_to_xmm.insert((gpr, false), xmm);
                        }
                        return xmm;
                    }
                }
                if sf.bits_use_float64
                    && let Some(&f_val) = gpr_to_f64.get(&(gpr, double))
                {
                    if !is_multi_def(gpr) {
                        gpr_to_xmm.insert((gpr, double), f_val);
                    }
                    return f_val;
                }
                if let Some(&load) = pending_loads.get(&gpr)
                    && load.double == double
                    && let PendingScalarAddr::Offset { base, byte_offset } = load.addr
                {
                    let (kind, key, row) = if double {
                        (
                            SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset },
                            sf.load_64_key,
                            sf.load_64_row,
                        )
                    } else {
                        (
                            SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset },
                            sf.load_32_key,
                            sf.load_32_row,
                        )
                    };
                    let prov = std::mem::take(&mut out[load.out_idx].provenance);
                    let load_id = SelectedInstructionId(*next_inst_id);
                    *next_inst_id += 1;
                    let result = if sf.scalar_float_class == vec128_class {
                        let xmm =
                            alloc_vec128_vreg(next_vreg_id, added_vregs, vec128_class, load_id, 1);
                        out.push(build_inst(load_id, kind, key, row, &[base, xmm], prov));
                        xmm
                    } else {
                        let (v2f_key, v2f_row) = sf
                            .vec128_to_float64
                            .expect("non-vec128 scalar float class requires vec128_to_float64");
                        let v_tmp =
                            alloc_vec128_vreg(next_vreg_id, added_vregs, vec128_class, load_id, 1);
                        out.push(build_inst(load_id, kind, key, row, &[base, v_tmp], prov));
                        let bridge_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let f_dst =
                            alloc_scalar_float_vreg(next_vreg_id, added_vregs, &sf, bridge_id, 1);
                        out.push(build_inst(
                            bridge_id,
                            SelectedInstructionKind::Vector128ToFloat64,
                            v2f_key,
                            v2f_row,
                            &[v_tmp, f_dst],
                            SelectedInstructionProvenance::default(),
                        ));
                        f_dst
                    };
                    folded_ext_load_groups.push(FoldedExtLoadGroup::from_pair(
                        load.load_id,
                        None,
                        load_id,
                    ));
                    // Retire all aliases of `load.load_id` (including `CopyI64` copies) so a
                    // second use never re-emits the load or double-takes `out[load.out_idx].provenance`.
                    let mut aliased_gprs: Vec<VirtualRegisterId> = Vec::new();
                    pending_loads.retain(|&alias_gpr, l| {
                        if l.load_id == load.load_id {
                            aliased_gprs.push(alias_gpr);
                            false
                        } else {
                            true
                        }
                    });
                    for alias_gpr in aliased_gprs {
                        if !is_multi_def(alias_gpr) {
                            gpr_to_xmm.insert((alias_gpr, double), result);
                        }
                    }
                    return result;
                }
                // Falling back to GPR -> float conversion emits a real GPR use of `gpr`,
                // so any provenance-bearing pending load for `gpr` must keep its provenance.
                if let Some(&load) = pending_loads.get(&gpr)
                    && !out[load.out_idx].provenance.is_empty()
                {
                    let load_id = load.load_id;
                    pending_loads.retain(|_, l| l.load_id != load_id);
                }
                let inst_id = SelectedInstructionId(*next_inst_id);
                *next_inst_id += 1;
                let xmm = alloc_scalar_float_vreg(next_vreg_id, added_vregs, &sf, inst_id, 1);
                let (kind, key, row) = if double {
                    (
                        sf.gpr_to_vec64_kind,
                        sf.gpr_to_vec64_key,
                        sf.gpr_to_vec64_row,
                    )
                } else {
                    (
                        sf.gpr_to_vec32_kind,
                        sf.gpr_to_vec32_key,
                        sf.gpr_to_vec32_row,
                    )
                };
                out.push(build_inst(
                    inst_id,
                    kind,
                    key,
                    row,
                    &[gpr, xmm],
                    SelectedInstructionProvenance::default(),
                ));
                if !is_multi_def(gpr) {
                    gpr_to_xmm.insert((gpr, double), xmm);
                }
                xmm
            };

        let evict_pending_load_if_provenance =
            |gpr: VirtualRegisterId,
             out: &[SelectedInstruction],
             pending_loads: &mut SortedFlatMap<VirtualRegisterId, PendingScalarLoad>| {
                if let Some(&load) = pending_loads.get(&gpr)
                    && !out[load.out_idx].provenance.is_empty()
                {
                    let load_id = load.load_id;
                    pending_loads.retain(|_, l| l.load_id != load_id);
                }
            };
        let apply_provenance_barriers =
            |has_obligations: bool,
             has_work: bool,
             is_store: bool,
             out: &[SelectedInstruction],
             pending_loads: &mut SortedFlatMap<VirtualRegisterId, PendingScalarLoad>| {
                if pending_loads.is_empty() {
                    return;
                }
                if has_obligations {
                    pending_loads.retain(|_, l| out[l.out_idx].provenance.is_empty());
                } else if is_store || has_work {
                    pending_loads.retain(|_, l| out[l.out_idx].provenance.work.is_empty());
                }
            };

        let orig_insts = std::mem::take(&mut function.blocks[b_idx].instructions);
        let (flags_live_before, flags_live_after) = if track_flags_liveness {
            let term_inst = terminator_instruction(&function.blocks[b_idx].terminator);
            let mut live = touches_flags(&term_inst.implicit_uses)
                || terminator_successors(&function.blocks[b_idx].terminator)
                    .iter()
                    .any(|s| {
                        block_index_by_id
                            .get(s.block.0)
                            .is_some_and(|&succ_idx| flags_live_on_entry[succ_idx])
                    });
            let mut live_before_vec = vec![false; orig_insts.len()];
            let mut live_after_vec = vec![false; orig_insts.len()];
            for idx in (0..orig_insts.len()).rev() {
                live_after_vec[idx] = live;
                let inst_ref = &orig_insts[idx];
                if touches_flags(&inst_ref.implicit_defs) || touches_flags(&inst_ref.clobbers) {
                    live = false;
                }
                if touches_flags(&inst_ref.implicit_uses) {
                    live = true;
                }
                live_before_vec[idx] = live;
            }
            (live_before_vec, live_after_vec)
        } else {
            (Vec::new(), Vec::new())
        };

        for (orig_idx, mut inst) in orig_insts.into_iter().enumerate() {
            let flags_live_here = flags_live_before.get(orig_idx).copied().unwrap_or(false);
            let flags_live_after_here = flags_live_after.get(orig_idx).copied().unwrap_or(false);
            let inst_clobbers_flags =
                touches_flags(&inst.implicit_defs) || touches_flags(&inst.clobbers);
            let flags_allow_new_clobber = !flags_live_after_here || inst_clobbers_flags;
            let inst_has_obligations = inst.provenance.has_any_obligations();
            let inst_has_work = !inst.provenance.work.is_empty();
            // A case edge transports a structural observation through its
            // exact scalar normalization. Liveness verifies that load and
            // conversion together, including the observed register origin.
            if !has_fixed_or_tied(&inst) && inst.provenance.edges.is_empty() {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted scalar-float rewrite arms; unmatched instructions fall through to conservative invalidation below.
                match inst.kind {
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        evict_pending_load_if_provenance(src, &out, &mut pending_loads);
                        invalidate_vreg(
                            dst,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        if !is_multi_def(src) && !is_multi_def(dst) {
                            shifted_by.insert(dst, (src, shift));
                            shifted_vregs.insert((src, shift), dst);
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::WrappingAddI64 if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        evict_pending_load_if_provenance(lhs, &out, &mut pending_loads);
                        evict_pending_load_if_provenance(rhs, &out, &mut pending_loads);
                        invalidate_vreg(
                            dst,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        if !is_multi_def(dst) {
                            if let Some(&(idx, shift)) = shifted_by.get(&rhs)
                                && !is_multi_def(lhs)
                            {
                                indexed_addrs.insert((lhs, idx, shift), dst);
                            } else if let Some(&(idx, shift)) = shifted_by.get(&lhs)
                                && !is_multi_def(rhs)
                            {
                                indexed_addrs.insert((rhs, idx, shift), dst);
                            }
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::PackedStore128 { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let base = inst.operands[0].virtual_register;
                        let vec_vreg = inst.operands[1].virtual_register;
                        evict_pending_load_if_provenance(base, &out, &mut pending_loads);
                        if let Some(&(slot, base_off)) = global_frame_addrs.get(base.0) {
                            if let Some(total_off) = base_off.checked_add(byte_offset) {
                                local_vec128_stores.retain(|&(s, s_off), _| {
                                    s != slot || !ranges_overlap(s_off, 16, total_off, 16)
                                });
                                if !is_multi_def(vec_vreg) {
                                    local_vec128_stores.insert((slot, total_off), vec_vreg);
                                }
                            } else {
                                local_vec128_stores.retain(|&(s, _), _| s != slot);
                            }
                            pending_loads.retain(|_, l| match l.addr {
                                PendingScalarAddr::Offset { base: lb, .. }
                                | PendingScalarAddr::Indexed { base: lb, .. } => global_frame_addrs
                                    .get(lb.0)
                                    .is_none_or(|&(ls, _)| ls != slot),
                            });
                        } else {
                            pending_loads.clear();
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            true,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Load32 { byte_offset } if inst.operands.len() == 2 => {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        evict_pending_load_if_provenance(base, &out, &mut pending_loads);
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        invalidate_vreg(
                            dst,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        let is_obligation_read = inst.provenance.has_any_obligations()
                            || obligation_read_insts.contains(&inst.id);
                        let mut forwarded_lane = false;
                        if !is_obligation_read
                            && !is_multi_def(dst)
                            && sf.scalar_float_class == vec128_class
                            && let Some(&(slot, base_off)) = global_frame_addrs.get(base.0)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                            && let Some(&((_, vec_off), vec_vreg)) = local_vec128_stores
                                .range_from(|&(s, s_off)| {
                                    (s, s_off) < (slot, total_off.saturating_sub(15))
                                })
                                .iter()
                                .take_while(|&&((s, s_off), _)| s == slot && s_off <= total_off)
                                .find(|&&((_, s_off), _)| {
                                    total_off - s_off < 16 && (total_off - s_off).is_multiple_of(4)
                                })
                            && !is_multi_def(vec_vreg)
                        {
                            let lane = ((total_off - vec_off) / 4) as u8;
                            pending_vec_lanes.insert(dst, (vec_vreg, lane));
                            if lane == 0 {
                                gpr_to_xmm.insert((dst, false), vec_vreg);
                            }
                            forwarded_lane = true;
                        }
                        if !forwarded_lane
                            && !is_obligation_read
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst.clobbers.is_empty()
                            && inst.provenance.work_settles_only_claimed_sites()
                            && (inst.provenance.is_empty() || !non_f32_gpr_uses.contains(dst.0))
                            && !is_multi_def(dst)
                            && !is_multi_def(base)
                            && packed_mem_offset_supported(arch, byte_offset, 4)
                        {
                            pending_loads.insert(
                                dst,
                                PendingScalarLoad {
                                    load_id: inst.id,
                                    out_idx: out.len(),
                                    addr: PendingScalarAddr::Offset { base, byte_offset },
                                    double: false,
                                },
                            );
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        evict_pending_load_if_provenance(base, &out, &mut pending_loads);
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        invalidate_vreg(
                            dst,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        let is_obligation_read = inst.provenance.has_any_obligations()
                            || obligation_read_insts.contains(&inst.id);
                        if !is_obligation_read
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst.clobbers.is_empty()
                            && inst.provenance.work_settles_only_claimed_sites()
                            && (inst.provenance.is_empty() || !non_f64_gpr_uses.contains(dst.0))
                            && !is_multi_def(dst)
                            && !is_multi_def(base)
                            && packed_mem_offset_supported(arch, byte_offset, 8)
                        {
                            pending_loads.insert(
                                dst,
                                PendingScalarLoad {
                                    load_id: inst.id,
                                    out_idx: out.len(),
                                    addr: PendingScalarAddr::Offset { base, byte_offset },
                                    double: true,
                                },
                            );
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Load32Indexed
                    | SelectedInstructionKind::Load64Indexed
                        if inst.operands.len() == 3 =>
                    {
                        let double = matches!(inst.kind, SelectedInstructionKind::Load64Indexed);
                        let base = inst.operands[0].virtual_register;
                        let index = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        evict_pending_load_if_provenance(base, &out, &mut pending_loads);
                        evict_pending_load_if_provenance(index, &out, &mut pending_loads);
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        invalidate_vreg(
                            dst,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        let is_obligation_read = inst.provenance.has_any_obligations()
                            || obligation_read_insts.contains(&inst.id);
                        let non_matching_uses = if double {
                            &non_f64_gpr_uses
                        } else {
                            &non_f32_gpr_uses
                        };
                        if sf.bits_use_float64
                            && sf.vec128_to_float64.is_some()
                            && !is_obligation_read
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst.clobbers.is_empty()
                            && inst.provenance.work_settles_only_claimed_sites()
                            && (inst.provenance.is_empty() || !non_matching_uses.contains(dst.0))
                            && !is_multi_def(dst)
                            && !is_multi_def(base)
                            && !is_multi_def(index)
                        {
                            pending_loads.insert(
                                dst,
                                PendingScalarLoad {
                                    load_id: inst.id,
                                    out_idx: out.len(),
                                    addr: PendingScalarAddr::Indexed {
                                        base,
                                        index,
                                        shift: if double { 3 } else { 2 },
                                    },
                                    double,
                                },
                            );
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        invalidate_vreg(
                            dst,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        if !is_multi_def(dst) {
                            for double in [false, true] {
                                if let Some(&xmm) = gpr_to_xmm.get(&(src, double)) {
                                    gpr_to_xmm.insert((dst, double), xmm);
                                }
                                if let Some(&f) = gpr_to_f64.get(&(src, double)) {
                                    gpr_to_f64.insert((dst, double), f);
                                }
                            }
                            if let Some(&load) = pending_loads.get(&src) {
                                pending_loads.insert(dst, load);
                            }
                            if let Some(&vl) = pending_vec_lanes.get(&src) {
                                pending_vec_lanes.insert(dst, vl);
                            }
                            if let Some(&la) = pending_lane_add.get(&src) {
                                pending_lane_add.insert(dst, la);
                            }
                        } else {
                            evict_pending_load_if_provenance(src, &out, &mut pending_loads);
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Float32ToBits
                    | SelectedInstructionKind::Float64ToBits
                        if sf.bits_use_vec128 && inst.operands.len() == 2 =>
                    {
                        let double = matches!(inst.kind, SelectedInstructionKind::Float64ToBits);
                        let xmm = inst.operands[0].virtual_register;
                        let gpr = inst.operands[1].virtual_register;
                        invalidate_vreg(
                            gpr,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        if !is_multi_def(gpr) && !is_multi_def(xmm) {
                            gpr_to_xmm.insert((gpr, double), xmm);
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Float32ToBits
                    | SelectedInstructionKind::Float64ToBits
                        if sf.bits_use_float64 && inst.operands.len() == 2 =>
                    {
                        let double = matches!(inst.kind, SelectedInstructionKind::Float64ToBits);
                        let f_src = inst.operands[0].virtual_register;
                        let gpr = inst.operands[1].virtual_register;
                        invalidate_vreg(
                            gpr,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        if !is_multi_def(gpr) && !is_multi_def(f_src) {
                            gpr_to_f64.insert((gpr, double), f_src);
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::BitsToFloat32
                    | SelectedInstructionKind::BitsToFloat64
                        if sf.bits_use_vec128 && inst.operands.len() == 2 =>
                    {
                        let double = matches!(inst.kind, SelectedInstructionKind::BitsToFloat64);
                        let gpr = inst.operands[0].virtual_register;
                        let xmm = inst.operands[1].virtual_register;
                        invalidate_vreg(
                            xmm,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        let mut rewrote_b2f = false;
                        if let Some(&existing_xmm) = gpr_to_xmm.get(&(gpr, double))
                            && let Some((copy_key, copy_row)) = sf.copy_128
                            && row_preserves_implicit_effects(&inst, copy_row)
                            && (flags_allow_new_clobber || !row_clobbers_flags(copy_row))
                        {
                            inst.kind = SelectedInstructionKind::PackedCopy128Reg;
                            inst.constraint = copy_key;
                            inst.operands = make_operands(copy_row, &[existing_xmm, xmm]);
                            inst.implicit_uses = copy_row.implicit_uses.clone();
                            inst.implicit_defs = copy_row.implicit_defs.clone();
                            inst.clobbers = copy_row.clobbers.clone();
                            if !double
                                && !is_multi_def(xmm)
                                && let Some(&lane_info) = pending_vec_lanes.get(&gpr)
                            {
                                pending_vec_lanes.insert(xmm, lane_info);
                            }
                            rewrote_b2f = true;
                        } else if !double
                            && let Some(&(vec_vreg, lane)) = pending_vec_lanes.get(&gpr)
                            && lane > 0
                            && let Some((shuf_key, shuf_row)) = sf.shuffle_u32x4
                            && row_preserves_implicit_effects(&inst, shuf_row)
                            && (flags_allow_new_clobber || !row_clobbers_flags(shuf_row))
                        {
                            inst.kind =
                                SelectedInstructionKind::PackedShuffleU32x4Reg { control: lane };
                            inst.constraint = shuf_key;
                            inst.operands = make_operands(shuf_row, &[vec_vreg, xmm]);
                            inst.implicit_uses = shuf_row.implicit_uses.clone();
                            inst.implicit_defs = shuf_row.implicit_defs.clone();
                            inst.clobbers = shuf_row.clobbers.clone();
                            if !is_multi_def(gpr) && !is_multi_def(xmm) {
                                gpr_to_xmm.insert((gpr, false), xmm);
                            }
                            if !is_multi_def(xmm) {
                                pending_vec_lanes.insert(xmm, (vec_vreg, lane));
                            }
                            rewrote_b2f = true;
                        } else if let Some(&load) = pending_loads.get(&gpr)
                            && load.double == double
                            && !is_multi_def(xmm)
                            && !inst.provenance.has_any_obligations()
                            && inst.provenance.work_settles_only_claimed_sites()
                            && let PendingScalarAddr::Offset { base, byte_offset } = load.addr
                            && row_preserves_implicit_effects(
                                &inst,
                                if double {
                                    sf.load_64_row
                                } else {
                                    sf.load_32_row
                                },
                            )
                            && {
                                let mut merged = inst.provenance.clone();
                                cleanup::merge_provenance_into(
                                    &mut merged,
                                    out[load.out_idx].provenance.clone(),
                                );
                                merged.work_settles_only_claimed_sites()
                            }
                            && (flags_allow_new_clobber
                                || !row_clobbers_flags(if double {
                                    sf.load_64_row
                                } else {
                                    sf.load_32_row
                                }))
                        {
                            let (load_kind, load_key, load_row) = if double {
                                (
                                    SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset },
                                    sf.load_64_key,
                                    sf.load_64_row,
                                )
                            } else {
                                (
                                    SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset },
                                    sf.load_32_key,
                                    sf.load_32_row,
                                )
                            };
                            let load_prov = std::mem::take(&mut out[load.out_idx].provenance);
                            cleanup::merge_provenance_into(&mut inst.provenance, load_prov);
                            inst.kind = load_kind;
                            inst.constraint = load_key;
                            inst.operands = make_operands(load_row, &[base, xmm]);
                            inst.implicit_uses = load_row.implicit_uses.clone();
                            inst.implicit_defs = load_row.implicit_defs.clone();
                            inst.clobbers = load_row.clobbers.clone();
                            folded_ext_load_groups.push(FoldedExtLoadGroup::from_pair(
                                load.load_id,
                                None,
                                inst.id,
                            ));
                            let mut aliased_gprs: Vec<VirtualRegisterId> = Vec::new();
                            pending_loads.retain(|&alias_gpr, l| {
                                if l.load_id == load.load_id {
                                    aliased_gprs.push(alias_gpr);
                                    false
                                } else {
                                    true
                                }
                            });
                            for alias_gpr in aliased_gprs {
                                if !is_multi_def(alias_gpr) {
                                    gpr_to_xmm.insert((alias_gpr, double), xmm);
                                }
                            }
                            rewrote_b2f = true;
                        } else if !is_multi_def(gpr) && !is_multi_def(xmm) {
                            gpr_to_xmm.insert((gpr, double), xmm);
                        }
                        if !rewrote_b2f {
                            evict_pending_load_if_provenance(gpr, &out, &mut pending_loads);
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::BitsToFloat32
                    | SelectedInstructionKind::BitsToFloat64
                        if sf.bits_use_float64 && inst.operands.len() == 2 =>
                    {
                        let double = matches!(inst.kind, SelectedInstructionKind::BitsToFloat64);
                        let gpr = inst.operands[0].virtual_register;
                        let f_dst = inst.operands[1].virtual_register;
                        invalidate_vreg(
                            f_dst,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        let mut rewrote_b2f = false;
                        if let Some(&existing_f) = gpr_to_f64.get(&(gpr, double))
                            && let Some((copy_key, copy_row)) = sf.copy_float64
                            && row_preserves_implicit_effects(&inst, copy_row)
                            && (flags_allow_new_clobber || !row_clobbers_flags(copy_row))
                        {
                            inst.kind = SelectedInstructionKind::CopyFloat64;
                            inst.constraint = copy_key;
                            inst.operands = make_operands(copy_row, &[existing_f, f_dst]);
                            inst.implicit_uses = copy_row.implicit_uses.clone();
                            inst.implicit_defs = copy_row.implicit_defs.clone();
                            inst.clobbers = copy_row.clobbers.clone();
                            rewrote_b2f = true;
                        } else if let Some(&load) = pending_loads.get(&gpr)
                            && load.double == double
                            && !is_multi_def(f_dst)
                            && match load.addr {
                                PendingScalarAddr::Offset { .. } => true,
                                PendingScalarAddr::Indexed { base, index, shift } => {
                                    !(flags_live_here && indexed_addr_clobbers_flags)
                                        || indexed_addrs.contains_key(&(base, index, shift))
                                }
                            }
                            && let Some((v2f_key, v2f_row)) = sf.vec128_to_float64
                            && row_preserves_implicit_effects(&inst, v2f_row)
                            && (flags_allow_new_clobber
                                || (!row_clobbers_flags(v2f_row)
                                    && !row_clobbers_flags(if double {
                                        sf.load_64_row
                                    } else {
                                        sf.load_32_row
                                    })))
                        {
                            let (base, byte_offset) = match load.addr {
                                PendingScalarAddr::Offset { base, byte_offset } => {
                                    (base, byte_offset)
                                }
                                PendingScalarAddr::Indexed { base, index, shift } => {
                                    let addr = if let Some(&existing) =
                                        indexed_addrs.get(&(base, index, shift))
                                    {
                                        existing
                                    } else {
                                        let shifted =
                                            if let Some(&s) = shifted_vregs.get(&(index, shift)) {
                                                s
                                            } else {
                                                let sh_id = SelectedInstructionId(*next_inst_id);
                                                *next_inst_id += 1;
                                                let s = alloc_gpr64_vreg(
                                                    next_vreg_id,
                                                    &mut added_vregs,
                                                    sf.gpr64_class,
                                                    sh_id,
                                                    1,
                                                );
                                                out.push(build_inst(
                                                sh_id,
                                                SelectedInstructionKind::ShiftLeftI64Immediate {
                                                    shift,
                                                },
                                                sf.extend_i64_key,
                                                sf.extend_i64_row,
                                                &[index, s],
                                                SelectedInstructionProvenance::default(),
                                            ));
                                                shifted_by.insert(s, (index, shift));
                                                shifted_vregs.insert((index, shift), s);
                                                s
                                            };
                                        let add_id = SelectedInstructionId(*next_inst_id);
                                        *next_inst_id += 1;
                                        let a = alloc_gpr64_vreg(
                                            next_vreg_id,
                                            &mut added_vregs,
                                            sf.gpr64_class,
                                            add_id,
                                            2,
                                        );
                                        out.push(build_inst(
                                            add_id,
                                            SelectedInstructionKind::WrappingAddI64,
                                            sf.add_i64_key,
                                            sf.add_i64_row,
                                            &[base, shifted, a],
                                            SelectedInstructionProvenance::default(),
                                        ));
                                        indexed_addrs.insert((base, index, shift), a);
                                        a
                                    };
                                    (addr, 0)
                                }
                            };
                            let load_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let v_tmp = alloc_vec128_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                vec128_class,
                                load_id,
                                1,
                            );
                            let (load_kind, load_key, load_row) = if double {
                                (
                                    SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset },
                                    sf.load_64_key,
                                    sf.load_64_row,
                                )
                            } else {
                                (
                                    SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset },
                                    sf.load_32_key,
                                    sf.load_32_row,
                                )
                            };
                            let load_prov = std::mem::take(&mut out[load.out_idx].provenance);
                            out.push(build_inst(
                                load_id,
                                load_kind,
                                load_key,
                                load_row,
                                &[base, v_tmp],
                                load_prov,
                            ));
                            folded_ext_load_groups.push(FoldedExtLoadGroup::from_pair(
                                load.load_id,
                                None,
                                load_id,
                            ));
                            inst.kind = SelectedInstructionKind::Vector128ToFloat64;
                            inst.constraint = v2f_key;
                            inst.operands = make_operands(v2f_row, &[v_tmp, f_dst]);
                            inst.implicit_uses = v2f_row.implicit_uses.clone();
                            inst.implicit_defs = v2f_row.implicit_defs.clone();
                            inst.clobbers = v2f_row.clobbers.clone();
                            let mut aliased_gprs: Vec<VirtualRegisterId> = Vec::new();
                            pending_loads.retain(|&alias_gpr, l| {
                                if l.load_id == load.load_id {
                                    aliased_gprs.push(alias_gpr);
                                    false
                                } else {
                                    true
                                }
                            });
                            for alias_gpr in aliased_gprs {
                                if !is_multi_def(alias_gpr) {
                                    gpr_to_f64.insert((alias_gpr, double), f_dst);
                                }
                            }
                            rewrote_b2f = true;
                        } else if !is_multi_def(gpr) && !is_multi_def(f_dst) {
                            gpr_to_f64.insert((gpr, double), f_dst);
                        }
                        if !rewrote_b2f {
                            evict_pending_load_if_provenance(gpr, &out, &mut pending_loads);
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::ScalarFloatBinaryReg { form }
                        if form.is_binary32()
                            && form.operation == FloatOp::Add
                            && sf.scalar_float_class == vec128_class
                            && inst.operands.len() == 3 =>
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some((shuf_key, shuf_row)) = sf.shuffle_u32x4
                            && let Some((vadd_key, vadd_row)) = sf.add_f32x4
                            && row_preserves_implicit_effects(&inst, sf.binary_row)
                            && (!flags_live_here
                                || (!row_clobbers_flags(shuf_row) && !row_clobbers_flags(vadd_row)))
                            && (flags_allow_new_clobber
                                || (!row_clobbers_flags(shuf_row)
                                    && !row_clobbers_flags(vadd_row)
                                    && !row_clobbers_flags(sf.binary_row)))
                            && let Some(&(v1, a0, a1)) = pending_lane_add.get(&lhs)
                            && let Some(&(v2, b0, b1)) = pending_lane_add.get(&rhs)
                            && v1 == v2
                            && let Some((shuf1, swap_vadd, shuf2, swap_sadd)) =
                                match_f32x4_hsum_tree((a0, a1), (b0, b1))
                        {
                            let s1_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let t1 = alloc_vec128_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                vec128_class,
                                s1_id,
                                1,
                            );
                            out.push(build_inst(
                                s1_id,
                                SelectedInstructionKind::PackedShuffleU32x4Reg { control: shuf1 },
                                shuf_key,
                                shuf_row,
                                &[v1, t1],
                                SelectedInstructionProvenance::default(),
                            ));
                            let va_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let t2 = alloc_vec128_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                vec128_class,
                                va_id,
                                2,
                            );
                            let (va_l, va_r) = if swap_vadd { (t1, v1) } else { (v1, t1) };
                            out.push(build_inst(
                                va_id,
                                SelectedInstructionKind::PackedAddF32x4Reg,
                                vadd_key,
                                vadd_row,
                                &[va_l, va_r, t2],
                                SelectedInstructionProvenance::default(),
                            ));
                            let s2_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let t3 = alloc_vec128_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                vec128_class,
                                s2_id,
                                1,
                            );
                            out.push(build_inst(
                                s2_id,
                                SelectedInstructionKind::PackedShuffleU32x4Reg { control: shuf2 },
                                shuf_key,
                                shuf_row,
                                &[t2, t3],
                                SelectedInstructionProvenance::default(),
                            ));
                            let (sa_l, sa_r) = if swap_sadd { (t3, t2) } else { (t2, t3) };
                            out.push(build_inst(
                                inst.id,
                                SelectedInstructionKind::ScalarFloatBinaryReg { form },
                                sf.binary_key,
                                sf.binary_row,
                                &[sa_l, sa_r, dst],
                                inst.provenance,
                            ));
                            invalidate_vreg(
                                dst,
                                &mut gpr_to_xmm,
                                &mut gpr_to_f64,
                                &mut pending_loads,
                                &mut local_vec128_stores,
                                &mut pending_vec_lanes,
                                &mut pending_lane_add,
                                &mut shifted_by,
                                &mut shifted_vregs,
                                &mut indexed_addrs,
                            );
                            apply_provenance_barriers(
                                inst_has_obligations,
                                inst_has_work,
                                false,
                                &out,
                                &mut pending_loads,
                            );
                            continue;
                        }
                        let pair_lane_info = pending_vec_lanes
                            .get(&lhs)
                            .zip(pending_vec_lanes.get(&rhs))
                            .and_then(|(&(v1, l0), &(v2, l1))| {
                                (v1 == v2 && l0 != l1).then_some((v1, l0, l1))
                            });
                        invalidate_vreg(
                            dst,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        if !is_multi_def(dst)
                            && let Some(info) = pair_lane_info
                        {
                            pending_lane_add.insert(dst, info);
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                        if is_supported_binary(form.operation)
                            && inst.operands.len() == 3
                            && row_preserves_implicit_effects(&inst, sf.binary_row)
                            && (!flags_live_here || !edge_materialization_clobbers_flags)
                            && (flags_allow_new_clobber
                                || (!row_clobbers_flags(sf.binary_row)
                                    && !row_clobbers_flags(if !form.is_binary32() {
                                        sf.vec64_to_gpr_row
                                    } else {
                                        sf.vec32_to_gpr_row
                                    }))) =>
                    {
                        let double = !form.is_binary32();
                        let lhs_gpr = inst.operands[0].virtual_register;
                        let rhs_gpr = inst.operands[1].virtual_register;
                        let dst_gpr = inst.operands[2].virtual_register;
                        if !double
                            && form.operation == FloatOp::Add
                            && sf.scalar_float_class == vec128_class
                            && let Some((shuf_key, shuf_row)) = sf.shuffle_u32x4
                            && let Some((vadd_key, vadd_row)) = sf.add_f32x4
                            && (!flags_live_here
                                || (!row_clobbers_flags(shuf_row) && !row_clobbers_flags(vadd_row)))
                            && (flags_allow_new_clobber
                                || (!row_clobbers_flags(shuf_row) && !row_clobbers_flags(vadd_row)))
                            && let Some(&(v1, a0, a1)) = pending_lane_add.get(&lhs_gpr)
                            && let Some(&(v2, b0, b1)) = pending_lane_add.get(&rhs_gpr)
                            && v1 == v2
                            && let Some((shuf1, swap_vadd, shuf2, swap_sadd)) =
                                match_f32x4_hsum_tree((a0, a1), (b0, b1))
                        {
                            let s1_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let t1 = alloc_vec128_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                vec128_class,
                                s1_id,
                                1,
                            );
                            out.push(build_inst(
                                s1_id,
                                SelectedInstructionKind::PackedShuffleU32x4Reg { control: shuf1 },
                                shuf_key,
                                shuf_row,
                                &[v1, t1],
                                SelectedInstructionProvenance::default(),
                            ));
                            let va_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let t2 = alloc_vec128_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                vec128_class,
                                va_id,
                                2,
                            );
                            let (va_l, va_r) = if swap_vadd { (t1, v1) } else { (v1, t1) };
                            out.push(build_inst(
                                va_id,
                                SelectedInstructionKind::PackedAddF32x4Reg,
                                vadd_key,
                                vadd_row,
                                &[va_l, va_r, t2],
                                SelectedInstructionProvenance::default(),
                            ));
                            let s2_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let t3 = alloc_vec128_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                vec128_class,
                                s2_id,
                                1,
                            );
                            out.push(build_inst(
                                s2_id,
                                SelectedInstructionKind::PackedShuffleU32x4Reg { control: shuf2 },
                                shuf_key,
                                shuf_row,
                                &[t2, t3],
                                SelectedInstructionProvenance::default(),
                            ));
                            let dst_xmm = alloc_scalar_float_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                &sf,
                                inst.id,
                                2,
                            );
                            let (sa_l, sa_r) = if swap_sadd { (t3, t2) } else { (t2, t3) };
                            out.push(build_inst(
                                inst.id,
                                SelectedInstructionKind::ScalarFloatBinaryReg { form },
                                sf.binary_key,
                                sf.binary_row,
                                &[sa_l, sa_r, dst_xmm],
                                inst.provenance,
                            ));
                            let conv_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            out.push(build_inst(
                                conv_id,
                                sf.vec32_to_gpr_kind,
                                sf.vec32_to_gpr_key,
                                sf.vec32_to_gpr_row,
                                &[dst_xmm, dst_gpr],
                                SelectedInstructionProvenance::default(),
                            ));
                            rebound_defs.insert((dst_gpr, inst.id), conv_id);
                            invalidate_vreg(
                                dst_gpr,
                                &mut gpr_to_xmm,
                                &mut gpr_to_f64,
                                &mut pending_loads,
                                &mut local_vec128_stores,
                                &mut pending_vec_lanes,
                                &mut pending_lane_add,
                                &mut shifted_by,
                                &mut shifted_vregs,
                                &mut indexed_addrs,
                            );
                            if !is_multi_def(dst_gpr) {
                                gpr_to_xmm.insert((dst_gpr, false), dst_xmm);
                            }
                            apply_provenance_barriers(
                                inst_has_obligations,
                                inst_has_work,
                                false,
                                &out,
                                &mut pending_loads,
                            );
                            continue;
                        }
                        let pair_lane_info = (!double
                            && form.operation == FloatOp::Add
                            && sf.scalar_float_class == vec128_class)
                            .then(|| {
                                let &(v1, l0) = pending_vec_lanes.get(&lhs_gpr)?;
                                let &(v2, l1) = pending_vec_lanes.get(&rhs_gpr)?;
                                (v1 == v2 && l0 != l1).then_some((v1, l0, l1))
                            })
                            .flatten();
                        let lhs_xmm = ensure_xmm(
                            lhs_gpr,
                            double,
                            &mut out,
                            &mut gpr_to_xmm,
                            &gpr_to_f64,
                            &pending_vec_lanes,
                            &mut pending_loads,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                            folded_ext_load_groups,
                        );
                        let rhs_xmm = ensure_xmm(
                            rhs_gpr,
                            double,
                            &mut out,
                            &mut gpr_to_xmm,
                            &gpr_to_f64,
                            &pending_vec_lanes,
                            &mut pending_loads,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                            folded_ext_load_groups,
                        );
                        let dst_xmm = alloc_scalar_float_vreg(
                            next_vreg_id,
                            &mut added_vregs,
                            &sf,
                            inst.id,
                            2,
                        );
                        out.push(build_inst(
                            inst.id,
                            SelectedInstructionKind::ScalarFloatBinaryReg { form },
                            sf.binary_key,
                            sf.binary_row,
                            &[lhs_xmm, rhs_xmm, dst_xmm],
                            inst.provenance,
                        ));
                        let conv_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let (conv_kind, conv_key, conv_row) = if double {
                            (
                                sf.vec64_to_gpr_kind,
                                sf.vec64_to_gpr_key,
                                sf.vec64_to_gpr_row,
                            )
                        } else {
                            (
                                sf.vec32_to_gpr_kind,
                                sf.vec32_to_gpr_key,
                                sf.vec32_to_gpr_row,
                            )
                        };
                        out.push(build_inst(
                            conv_id,
                            conv_kind,
                            conv_key,
                            conv_row,
                            &[dst_xmm, dst_gpr],
                            SelectedInstructionProvenance::default(),
                        ));
                        rebound_defs.insert((dst_gpr, inst.id), conv_id);
                        invalidate_vreg(
                            dst_gpr,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        if !is_multi_def(dst_gpr) {
                            gpr_to_xmm.insert((dst_gpr, double), dst_xmm);
                            if let Some(info) = pair_lane_info {
                                pending_lane_add.insert(dst_gpr, info);
                            }
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        continue;
                    }
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                        if is_supported_unary(form.operation)
                            && inst.operands.len() == 2
                            && row_preserves_implicit_effects(&inst, sf.unary_row)
                            && (!flags_live_here || !edge_materialization_clobbers_flags)
                            && (flags_allow_new_clobber
                                || (!row_clobbers_flags(sf.unary_row)
                                    && !row_clobbers_flags(if !form.is_binary32() {
                                        sf.vec64_to_gpr_row
                                    } else {
                                        sf.vec32_to_gpr_row
                                    }))) =>
                    {
                        let dst_double = !form.is_binary32();
                        let src_double = match form.operation {
                            FloatOp::SquareRoot => dst_double,
                            FloatOp::ConvertFormat => !dst_double,
                            FloatOp::DirectedBinary { .. }
                            | FloatOp::DirectedSquareRoot { .. }
                            | FloatOp::DirectedFusedMultiplyAdd { .. }
                            | FloatOp::Add
                            | FloatOp::Subtract
                            | FloatOp::Multiply
                            | FloatOp::Divide
                            | FloatOp::Minimum
                            | FloatOp::Maximum
                            | FloatOp::Negate
                            | FloatOp::FromInteger(_)
                            | FloatOp::TruncateToInteger { .. }
                            | FloatOp::MultiplyThenAdd
                            | FloatOp::FusedMultiplyAdd
                            | FloatOp::IsNan
                            | FloatOp::IsInfinite
                            | FloatOp::IsFinite
                            | FloatOp::IsNormal
                            | FloatOp::IsSubnormal
                            | FloatOp::Classify
                            | FloatOp::Compare(_) => unreachable!(),
                        };
                        let src_gpr = inst.operands[0].virtual_register;
                        let dst_gpr = inst.operands[1].virtual_register;
                        let src_xmm = ensure_xmm(
                            src_gpr,
                            src_double,
                            &mut out,
                            &mut gpr_to_xmm,
                            &gpr_to_f64,
                            &pending_vec_lanes,
                            &mut pending_loads,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                            folded_ext_load_groups,
                        );
                        let dst_xmm = alloc_scalar_float_vreg(
                            next_vreg_id,
                            &mut added_vregs,
                            &sf,
                            inst.id,
                            1,
                        );
                        out.push(build_inst(
                            inst.id,
                            SelectedInstructionKind::ScalarFloatUnaryReg { form },
                            sf.unary_key,
                            sf.unary_row,
                            &[src_xmm, dst_xmm],
                            inst.provenance,
                        ));
                        let conv_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let (conv_kind, conv_key, conv_row) = if dst_double {
                            (
                                sf.vec64_to_gpr_kind,
                                sf.vec64_to_gpr_key,
                                sf.vec64_to_gpr_row,
                            )
                        } else {
                            (
                                sf.vec32_to_gpr_kind,
                                sf.vec32_to_gpr_key,
                                sf.vec32_to_gpr_row,
                            )
                        };
                        out.push(build_inst(
                            conv_id,
                            conv_kind,
                            conv_key,
                            conv_row,
                            &[dst_xmm, dst_gpr],
                            SelectedInstructionProvenance::default(),
                        ));
                        rebound_defs.insert((dst_gpr, inst.id), conv_id);
                        invalidate_vreg(
                            dst_gpr,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        if !is_multi_def(dst_gpr) {
                            gpr_to_xmm.insert((dst_gpr, dst_double), dst_xmm);
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        continue;
                    }
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                        if is_supported_compare(form.operation)
                            && inst.operands.len() == 3
                            && row_preserves_implicit_effects(&inst, sf.compare_row)
                            && (!flags_live_here || !edge_materialization_clobbers_flags)
                            && (flags_allow_new_clobber || !row_clobbers_flags(sf.compare_row)) =>
                    {
                        let double = !form.is_binary32();
                        let lhs_gpr = inst.operands[0].virtual_register;
                        let rhs_gpr = inst.operands[1].virtual_register;
                        let dst_gpr = inst.operands[2].virtual_register;
                        let lhs_xmm = ensure_xmm(
                            lhs_gpr,
                            double,
                            &mut out,
                            &mut gpr_to_xmm,
                            &gpr_to_f64,
                            &pending_vec_lanes,
                            &mut pending_loads,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                            folded_ext_load_groups,
                        );
                        let rhs_xmm = ensure_xmm(
                            rhs_gpr,
                            double,
                            &mut out,
                            &mut gpr_to_xmm,
                            &gpr_to_f64,
                            &pending_vec_lanes,
                            &mut pending_loads,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                            folded_ext_load_groups,
                        );
                        out.push(build_inst(
                            inst.id,
                            SelectedInstructionKind::ScalarFloatCompareReg { form },
                            sf.compare_key,
                            sf.compare_row,
                            &[lhs_xmm, rhs_xmm, dst_gpr],
                            inst.provenance,
                        ));
                        invalidate_vreg(
                            dst_gpr,
                            &mut gpr_to_xmm,
                            &mut gpr_to_f64,
                            &mut pending_loads,
                            &mut local_vec128_stores,
                            &mut pending_vec_lanes,
                            &mut pending_lane_add,
                            &mut shifted_by,
                            &mut shifted_vregs,
                            &mut indexed_addrs,
                        );
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            false,
                            &out,
                            &mut pending_loads,
                        );
                        continue;
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size: 4,
                    } if inst.operands.len() == 2 => {
                        let base = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        evict_pending_load_if_provenance(base, &out, &mut pending_loads);
                        let mut rewrote_store = false;
                        if packed_mem_offset_supported(arch, byte_offset, 4)
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && (flags_allow_new_clobber
                                || (!row_clobbers_flags(sf.store_32_row)
                                    && sf
                                        .float64_to_vec128
                                        .is_none_or(|(_, r)| !row_clobbers_flags(r))))
                        {
                            if let Some(&xmm_val) = gpr_to_xmm.get(&(val, false)) {
                                if sf.scalar_float_class == vec128_class {
                                    inst.kind =
                                        SelectedInstructionKind::PackedStore32 { byte_offset };
                                    inst.constraint = sf.store_32_key;
                                    inst.operands =
                                        make_operands(sf.store_32_row, &[base, xmm_val]);
                                    inst.implicit_uses = sf.store_32_row.implicit_uses.clone();
                                    inst.implicit_defs = sf.store_32_row.implicit_defs.clone();
                                    inst.clobbers = sf.store_32_row.clobbers.clone();
                                    rewrote_store = true;
                                } else if let Some((f2v_key, f2v_row)) = sf.float64_to_vec128 {
                                    let bridge_id = SelectedInstructionId(*next_inst_id);
                                    *next_inst_id += 1;
                                    let v_tmp = alloc_vec128_vreg(
                                        next_vreg_id,
                                        &mut added_vregs,
                                        vec128_class,
                                        bridge_id,
                                        1,
                                    );
                                    out.push(build_inst(
                                        bridge_id,
                                        SelectedInstructionKind::Float64ToVector128,
                                        f2v_key,
                                        f2v_row,
                                        &[xmm_val, v_tmp],
                                        SelectedInstructionProvenance::default(),
                                    ));
                                    inst.kind =
                                        SelectedInstructionKind::PackedStore32 { byte_offset };
                                    inst.constraint = sf.store_32_key;
                                    inst.operands = make_operands(sf.store_32_row, &[base, v_tmp]);
                                    inst.implicit_uses = sf.store_32_row.implicit_uses.clone();
                                    inst.implicit_defs = sf.store_32_row.implicit_defs.clone();
                                    inst.clobbers = sf.store_32_row.clobbers.clone();
                                    rewrote_store = true;
                                }
                            } else if sf.bits_use_float64
                                && let Some(&f_val) = gpr_to_f64.get(&(val, false))
                                && let Some((f2v_key, f2v_row)) = sf.float64_to_vec128
                            {
                                let bridge_id = SelectedInstructionId(*next_inst_id);
                                *next_inst_id += 1;
                                let v_tmp = alloc_vec128_vreg(
                                    next_vreg_id,
                                    &mut added_vregs,
                                    vec128_class,
                                    bridge_id,
                                    1,
                                );
                                out.push(build_inst(
                                    bridge_id,
                                    SelectedInstructionKind::Float64ToVector128,
                                    f2v_key,
                                    f2v_row,
                                    &[f_val, v_tmp],
                                    SelectedInstructionProvenance::default(),
                                ));
                                inst.kind = SelectedInstructionKind::PackedStore32 { byte_offset };
                                inst.constraint = sf.store_32_key;
                                inst.operands = make_operands(sf.store_32_row, &[base, v_tmp]);
                                inst.implicit_uses = sf.store_32_row.implicit_uses.clone();
                                inst.implicit_defs = sf.store_32_row.implicit_defs.clone();
                                inst.clobbers = sf.store_32_row.clobbers.clone();
                                rewrote_store = true;
                            }
                        }
                        if !rewrote_store {
                            evict_pending_load_if_provenance(val, &out, &mut pending_loads);
                        }
                        if let Some(&(slot, base_off)) = global_frame_addrs.get(base.0) {
                            if let Some(total_off) = base_off.checked_add(byte_offset) {
                                local_vec128_stores.retain(|&(s, s_off), _| {
                                    s != slot || !ranges_overlap(s_off, 16, total_off, 4)
                                });
                            } else {
                                local_vec128_stores.retain(|&(s, _), _| s != slot);
                            }
                            pending_loads.retain(|_, l| match l.addr {
                                PendingScalarAddr::Offset { base: lb, .. }
                                | PendingScalarAddr::Indexed { base: lb, .. } => global_frame_addrs
                                    .get(lb.0)
                                    .is_none_or(|&(ls, _)| ls != slot),
                            });
                        } else {
                            pending_loads.clear();
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            true,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size: 8,
                    } if inst.operands.len() == 2 => {
                        let base = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        evict_pending_load_if_provenance(base, &out, &mut pending_loads);
                        let mut rewrote_store = false;
                        if packed_mem_offset_supported(arch, byte_offset, 8)
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && (flags_allow_new_clobber
                                || (!row_clobbers_flags(sf.store_64_row)
                                    && sf
                                        .float64_to_vec128
                                        .is_none_or(|(_, r)| !row_clobbers_flags(r))))
                        {
                            if let Some(&xmm_val) = gpr_to_xmm.get(&(val, true)) {
                                if sf.scalar_float_class == vec128_class {
                                    inst.kind =
                                        SelectedInstructionKind::PackedStore64 { byte_offset };
                                    inst.constraint = sf.store_64_key;
                                    inst.operands =
                                        make_operands(sf.store_64_row, &[base, xmm_val]);
                                    inst.implicit_uses = sf.store_64_row.implicit_uses.clone();
                                    inst.implicit_defs = sf.store_64_row.implicit_defs.clone();
                                    inst.clobbers = sf.store_64_row.clobbers.clone();
                                    rewrote_store = true;
                                } else if let Some((f2v_key, f2v_row)) = sf.float64_to_vec128 {
                                    let bridge_id = SelectedInstructionId(*next_inst_id);
                                    *next_inst_id += 1;
                                    let v_tmp = alloc_vec128_vreg(
                                        next_vreg_id,
                                        &mut added_vregs,
                                        vec128_class,
                                        bridge_id,
                                        1,
                                    );
                                    out.push(build_inst(
                                        bridge_id,
                                        SelectedInstructionKind::Float64ToVector128,
                                        f2v_key,
                                        f2v_row,
                                        &[xmm_val, v_tmp],
                                        SelectedInstructionProvenance::default(),
                                    ));
                                    inst.kind =
                                        SelectedInstructionKind::PackedStore64 { byte_offset };
                                    inst.constraint = sf.store_64_key;
                                    inst.operands = make_operands(sf.store_64_row, &[base, v_tmp]);
                                    inst.implicit_uses = sf.store_64_row.implicit_uses.clone();
                                    inst.implicit_defs = sf.store_64_row.implicit_defs.clone();
                                    inst.clobbers = sf.store_64_row.clobbers.clone();
                                    rewrote_store = true;
                                }
                            } else if sf.bits_use_float64
                                && let Some(&f_val) = gpr_to_f64.get(&(val, true))
                                && let Some((f2v_key, f2v_row)) = sf.float64_to_vec128
                            {
                                let bridge_id = SelectedInstructionId(*next_inst_id);
                                *next_inst_id += 1;
                                let v_tmp = alloc_vec128_vreg(
                                    next_vreg_id,
                                    &mut added_vregs,
                                    vec128_class,
                                    bridge_id,
                                    1,
                                );
                                out.push(build_inst(
                                    bridge_id,
                                    SelectedInstructionKind::Float64ToVector128,
                                    f2v_key,
                                    f2v_row,
                                    &[f_val, v_tmp],
                                    SelectedInstructionProvenance::default(),
                                ));
                                inst.kind = SelectedInstructionKind::PackedStore64 { byte_offset };
                                inst.constraint = sf.store_64_key;
                                inst.operands = make_operands(sf.store_64_row, &[base, v_tmp]);
                                inst.implicit_uses = sf.store_64_row.implicit_uses.clone();
                                inst.implicit_defs = sf.store_64_row.implicit_defs.clone();
                                inst.clobbers = sf.store_64_row.clobbers.clone();
                                rewrote_store = true;
                            }
                        }
                        if !rewrote_store {
                            evict_pending_load_if_provenance(val, &out, &mut pending_loads);
                        }
                        if let Some(&(slot, base_off)) = global_frame_addrs.get(base.0) {
                            if let Some(total_off) = base_off.checked_add(byte_offset) {
                                local_vec128_stores.retain(|&(s, s_off), _| {
                                    s != slot || !ranges_overlap(s_off, 16, total_off, 8)
                                });
                            } else {
                                local_vec128_stores.retain(|&(s, _), _| s != slot);
                            }
                            pending_loads.retain(|_, l| match l.addr {
                                PendingScalarAddr::Offset { base: lb, .. }
                                | PendingScalarAddr::Indexed { base: lb, .. } => global_frame_addrs
                                    .get(lb.0)
                                    .is_none_or(|&(ls, _)| ls != slot),
                            });
                        } else {
                            pending_loads.clear();
                        }
                        apply_provenance_barriers(
                            inst_has_obligations,
                            inst_has_work,
                            true,
                            &out,
                            &mut pending_loads,
                        );
                        out.push(inst);
                        continue;
                    }
                    _ => {}
                }
            }

            // Default: evict provenance-bearing pending loads consumed by surviving GPR uses,
            // invalidate any written vregs, and clear pending loads on memory-writing / call / barrier ops.
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    evict_pending_load_if_provenance(op.virtual_register, &out, &mut pending_loads);
                }
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    invalidate_vreg(
                        op.virtual_register,
                        &mut gpr_to_xmm,
                        &mut gpr_to_f64,
                        &mut pending_loads,
                        &mut local_vec128_stores,
                        &mut pending_vec_lanes,
                        &mut pending_lane_add,
                        &mut shifted_by,
                        &mut shifted_vregs,
                        &mut indexed_addrs,
                    );
                }
            }
            // Direct SysV calls preserve no XMM registers. Reuse the integer bits
            // after the call instead of extending a fixed call result across
            // another call that needs the same register.
            if sf.bits_use_vec128
                && inst.kind.machine_callee().is_some()
                && environment
                    .call_keys(calling_conventions::CallingPolicy::SystemVAMD64, true)
                    .is_some_and(|bank| bank.invoke_no_normal.contains(&inst.constraint))
            {
                gpr_to_xmm.clear();
                local_vec128_stores.clear();
                pending_vec_lanes.clear();
                pending_lane_add.clear();
            }
            if !inst.kind.preserves_external_loads() {
                pending_loads.clear();
                for op in &inst.operands {
                    if let Some(&(slot, _)) = global_frame_addrs.get(op.virtual_register.0) {
                        local_vec128_stores.retain(|&(s, _), _| s != slot);
                    }
                }
                if let Some(FrameStorageSlotId::Local(slot)) = inst.kind.writes_frame_slot() {
                    local_vec128_stores.retain(|&(s, _), _| s != slot);
                }
            } else {
                apply_provenance_barriers(
                    inst_has_obligations,
                    inst_has_work,
                    false,
                    &out,
                    &mut pending_loads,
                );
            }
            out.push(inst);
        }

        // Attach shadow VECTOR128 bindings for outgoing edges targeting promoted float BlockParameters.
        if !block_float_params.is_empty() {
            outgoing_targets.clear();
            outgoing_targets.extend(
                terminator_successors(&function.blocks[b_idx].terminator)
                    .iter()
                    .enumerate()
                    .filter_map(|(edge_ord, succ)| {
                        block_index_by_id
                            .get(succ.block.0)
                            .copied()
                            .filter(|&t| !float_params_for_block(t).is_empty())
                            .map(|t| (edge_ord, t))
                    }),
            );
            if !outgoing_targets.is_empty() {
                block_defined_vregs.clear();
                for inst in &out {
                    for op in &inst.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            block_defined_vregs.insert(op.virtual_register.0);
                        }
                    }
                }
                for &(edge_ord, target_b) in &outgoing_targets {
                    edge_seen_args.clear();
                    let target_params = float_params_for_block(target_b);
                    let mut new_bindings: Vec<SelectedValueBinding> =
                        Vec::with_capacity(target_params.len());
                    for &fp in target_params {
                        let arg_gpr = {
                            let succs = terminator_successors(&function.blocks[b_idx].terminator);
                            match succs[edge_ord].bindings[fp.orig_param_idx].transport {
                                SelectedValueTransport::Registers { argument, .. } => argument,
                                _ => continue,
                            }
                        };
                        let out_before = out.len();
                        let mut arg_xmm = ensure_xmm(
                            arg_gpr,
                            fp.double,
                            &mut out,
                            &mut gpr_to_xmm,
                            &gpr_to_f64,
                            &pending_vec_lanes,
                            &mut pending_loads,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                            folded_ext_load_groups,
                        );
                        for inst in &out[out_before..] {
                            for op in &inst.operands {
                                if matches!(
                                    op.access,
                                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                                ) {
                                    block_defined_vregs.insert(op.virtual_register.0);
                                }
                            }
                        }
                        let defined_in_block = block_defined_vregs.contains(arg_xmm.0);
                        let found_vreg = arg_xmm
                            .0
                            .checked_sub(initial_next_vreg_id)
                            .and_then(|offset| added_vregs.get(offset as usize))
                            .filter(|r| r.id == arg_xmm)
                            .or_else(|| {
                                function
                                    .virtual_registers
                                    .get(arg_xmm.0 as usize)
                                    .filter(|r| r.id == arg_xmm)
                            })
                            .or_else(|| {
                                added_vregs
                                    .iter()
                                    .chain(function.virtual_registers.iter())
                                    .find(|r| r.id == arg_xmm)
                            });
                        let needs_copy = !edge_seen_args.insert(arg_xmm.0)
                            || (!defined_in_block && arg_xmm != fp.param_xmm)
                            || found_vreg.is_some_and(|r| {
                                r.scalar_type != sf.scalar_float_scalar_type
                                    || !matches!(
                                        r.origin,
                                        VirtualRegisterOrigin::EntryParameter { .. }
                                            | VirtualRegisterOrigin::BlockParameter { .. }
                                            | VirtualRegisterOrigin::InstructionResult { .. }
                                            | VirtualRegisterOrigin::InstructionScratch { .. }
                                    )
                            });
                        if needs_copy && let Some((copy_key, copy_row)) = sf.scalar_copy {
                            let copy_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let copied = alloc_scalar_float_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                &sf,
                                copy_id,
                                1,
                            );
                            let copy_kind = if sf.scalar_float_class == vec128_class {
                                SelectedInstructionKind::PackedCopy128Reg
                            } else {
                                SelectedInstructionKind::CopyFloat64
                            };
                            out.push(build_inst(
                                copy_id,
                                copy_kind,
                                copy_key,
                                copy_row,
                                &[arg_xmm, copied],
                                SelectedInstructionProvenance::default(),
                            ));
                            block_defined_vregs.insert(copied.0);
                            arg_xmm = copied;
                        }
                        let Some(arg_sv) = ensure_edge_arg_source_value(
                            arg_xmm,
                            &mut added_vregs,
                            &mut function.virtual_registers,
                            next_value_id,
                        ) else {
                            continue;
                        };
                        new_bindings.push(SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: arg_sv,
                                parameter: fp.param_source_value,
                                scalar_type: sf.scalar_float_scalar_type,
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: arg_xmm,
                                parameter: fp.param_xmm,
                            },
                        });
                    }
                    if let Some(succ_edge) = selected_instructions::terminator_successors_mut(
                        &mut function.blocks[b_idx].terminator,
                    )
                    .into_iter()
                    .nth(edge_ord)
                    {
                        for b in new_bindings {
                            succ_edge.bindings.push(b);
                        }
                    }
                }
            }
        }

        function.blocks[b_idx].instructions = out;
        if multi_block {
            let term = terminator_instruction(&function.blocks[b_idx].terminator);
            for op in &term.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let vreg = op.virtual_register;
                    if !gpr_to_xmm.is_empty() {
                        gpr_to_xmm.remove(&(vreg, false));
                        gpr_to_xmm.remove(&(vreg, true));
                        gpr_to_xmm.retain(|_, &mut xmm| xmm != vreg);
                    }
                    if !gpr_to_f64.is_empty() {
                        gpr_to_f64.remove(&(vreg, false));
                        gpr_to_f64.remove(&(vreg, true));
                        gpr_to_f64.retain(|_, &mut f| f != vreg);
                    }
                }
            }
            exit_gpr_to_xmm[b_idx] = Some(gpr_to_xmm);
            exit_gpr_to_f64[b_idx] = Some(gpr_to_f64);
        }
    }

    if !rebound_defs.is_empty() {
        for vreg in &mut function.virtual_registers {
            match &mut vreg.origin {
                VirtualRegisterOrigin::InstructionResult { instruction, .. }
                | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                | VirtualRegisterOrigin::AbiTransport { instruction, .. } => {
                    if let Some(&conv_id) = rebound_defs.get(&(vreg.id, *instruction)) {
                        *instruction = conv_id;
                    }
                }
                VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } => {
                    if let Some(&conv_id) = rebound_defs.get(&(vreg.id, *instruction)) {
                        *instruction = conv_id;
                        *operand = 1;
                    }
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. } => {}
            }
        }
    }

    function.virtual_registers.extend(added_vregs);

    // Pass C: Drop original GPR BlockParameters that are now completely unused
    // (only kept alive by their own incoming edge bindings), marking those bindings Unused
    // so dce_and_copy_prop can eliminate the now-dead Float32/64ToBits conversions.
    let mut promoted_gpr_params: SortedFlatMap<VirtualRegisterId, (usize, usize)> =
        SortedFlatMap::new();
    if !block_float_params.is_empty() {
        for b_idx in 0..block_count {
            for fp in float_params_for_block(b_idx) {
                promoted_gpr_params.insert(fp.param_gpr, (b_idx, fp.orig_param_idx));
            }
        }
    }
    if !promoted_gpr_params.is_empty() {
        let mut pinned_vregs = StampSet::new();
        for vr in &function.virtual_registers {
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = vr.origin {
                pinned_vregs.insert(register.0);
            }
        }
        for slot in &function.local_storage_slots {
            if let LocalStorageSlotId::Spill { register, .. } = slot.id {
                pinned_vregs.insert(register.0);
            }
        }
        for access in &function.memory_accesses {
            if let Some(register) = strength_reduce::spill_register_of_memory_access(access.role) {
                pinned_vregs.insert(register.0);
            }
        }
        let mut used_outside_self = StampSet::new();
        let mut dead_set = StampSet::new();
        loop {
            used_outside_self.clear();
            for block in &function.blocks {
                for inst in &block.instructions {
                    for op in &inst.operands {
                        used_outside_self.insert(op.virtual_register.0);
                    }
                }
                let term = terminator_instruction(&block.terminator);
                for op in &term.operands {
                    used_outside_self.insert(op.virtual_register.0);
                }
                for succ in terminator_successors(&block.terminator) {
                    for binding in &succ.bindings {
                        if let SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } = binding.transport
                        {
                            // If `parameter` is still alive, `argument` is used.
                            if !promoted_gpr_params.contains_key(&parameter)
                                || argument != parameter
                            {
                                used_outside_self.insert(argument.0);
                            }
                        }
                    }
                    for sb in &succ.structural_bindings {
                        match sb.transport {
                            selected_instructions::SelectedStructuralTransport::Address {
                                base: selected_instructions::SelectedAddressBase::Register(r),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::ScalarReference {
                                base: selected_instructions::SelectedAddressBase::Register(r),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::WholeValue {
                                argument: r,
                                ..
                            } => {
                                used_outside_self.insert(r.0);
                            }
                            selected_instructions::SelectedStructuralTransport::Address {
                                base: selected_instructions::SelectedAddressBase::Local(_),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::ScalarReference {
                                base: selected_instructions::SelectedAddressBase::Local(_),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::Unused => {}
                        }
                    }
                    if let Some(case) = &succ.structural_case {
                        if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                            pointer,
                            ..
                        } = case.source
                        {
                            used_outside_self.insert(pointer.0);
                        }
                        for payload in &case.payloads {
                            if let selected_instructions::SelectedCasePayloadTransport::Registers {
                                argument,
                                ..
                            } = payload.transport
                            {
                                used_outside_self.insert(argument.0);
                            }
                        }
                    }
                }
            }

            let dead_params: Vec<(VirtualRegisterId, usize, usize)> = promoted_gpr_params
                .iter()
                .filter(|&(vreg, _)| {
                    !pinned_vregs.contains(vreg.0) && !used_outside_self.contains(vreg.0)
                })
                .map(|(&vreg, &(b_idx, orig_idx))| (vreg, b_idx, orig_idx))
                .collect();
            if dead_params.is_empty() {
                break;
            }
            dead_set.clear();
            for (vreg, target_b, orig_idx) in dead_params {
                promoted_gpr_params.remove(&vreg);
                dead_set.insert(vreg.0);
                for &(pred, edge_ord) in
                    &incoming_data[incoming_offsets[target_b]..incoming_offsets[target_b + 1]]
                {
                    if let Some(succ_edge) = selected_instructions::terminator_successors_mut(
                        &mut function.blocks[pred].terminator,
                    )
                    .into_iter()
                    .nth(edge_ord)
                        && matches!(
                            succ_edge.bindings[orig_idx].transport,
                            SelectedValueTransport::Registers { parameter, .. }
                                if parameter == vreg
                        )
                    {
                        succ_edge.bindings[orig_idx].transport = SelectedValueTransport::Unused;
                    }
                }
            }
            function
                .virtual_registers
                .retain(|r| !dead_set.contains(r.id.0));
        }
    }
}

#[cfg(test)]
mod frame_addr_worklist_tests {
    use super::*;
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    #[test]
    fn frame_addr_worklist_propagates_reverse_chains_and_guards_overflow_and_cycles() {
        let slot = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(3).unwrap(),
        };
        let mut map: StampMap<(LocalStorageSlotId, u32)> = StampMap::new();
        map.insert(1, (slot, 4));
        // Reverse-ordered chain 1 -> 2 (+8) -> 3 (+0) -> 4 (+16), cycle 4 -> 2,
        // overflow 4 -> 5 (+u32::MAX), disconnected cycle 8 <-> 9.
        let mut edges = vec![
            (VirtualRegisterId(3), VirtualRegisterId(4), 16),
            (VirtualRegisterId(2), VirtualRegisterId(3), 0),
            (VirtualRegisterId(1), VirtualRegisterId(2), 8),
            (VirtualRegisterId(4), VirtualRegisterId(2), 4),
            (VirtualRegisterId(4), VirtualRegisterId(5), u32::MAX),
            (VirtualRegisterId(8), VirtualRegisterId(9), 4),
            (VirtualRegisterId(9), VirtualRegisterId(8), 4),
        ];
        propagate_frame_addr_edges_worklist(vec![VirtualRegisterId(1)], &mut edges, &mut map);
        assert_eq!(map.get(1), Some(&(slot, 4)));
        assert_eq!(map.get(2), Some(&(slot, 12)));
        assert_eq!(map.get(3), Some(&(slot, 12)));
        assert_eq!(map.get(4), Some(&(slot, 28)));
        assert_eq!(map.get(5), None);
        assert_eq!(map.get(8), None);
        assert_eq!(map.get(9), None);
    }

    #[test]
    fn aarch64_refuses_promoting_float_binary_across_live_nzcv_flags() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
            VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, IeeeFloatFormat, IntegerSign, IntegerType, OperationId, ScalarType, ValueId,
        };

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
                .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let vec128_class = env.constraint(packed_keys.load_128).unwrap().operands[1].class;
        let cmp0_key = keys.compare_i64_zero;
        let cmp0_row = env.constraint(cmp0_key).unwrap();
        let farith_key = keys.ieee_float_arithmetic.unwrap();
        let farith_row = env.constraint(farith_key).unwrap();
        let select_key = keys.select_i64.unwrap();
        let select_row = env.constraint(select_key).unwrap();
        let ret_key = keys.return_unit;
        let ret_row = env.constraint(ret_key).unwrap();
        let gpr_class = cmp0_row.operands[0].class;

        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let form = selected_instructions::IeeeFloatArithmeticForm {
            format: IeeeFloatFormat::Binary64,
            operation: FloatOp::Add,
        };

        let build = |use_flags_after: bool| {
            let mk = |id: u32,
                      kind: SelectedInstructionKind,
                      constraint: RegisterConstraintKey,
                      row: &RegisterInstructionConstraint,
                      vregs: &[VirtualRegisterId]| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: make_operands(row, vregs),
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            };
            let mut insts = vec![
                mk(
                    0,
                    SelectedInstructionKind::CompareI64Zero,
                    cmp0_key,
                    cmp0_row,
                    &[VirtualRegisterId(0)],
                ),
                mk(
                    1,
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                    farith_key,
                    farith_row,
                    &[
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ),
            ];
            let mut vregs = vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: i64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: f64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    scalar_type: f64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(3).unwrap(),
                        parameter_index: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(3),
                    scalar_type: f64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        source_value: ValueId::new(4).unwrap(),
                        instruction: SelectedInstructionId(1),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            if use_flags_after {
                insts.push(mk(
                    2,
                    SelectedInstructionKind::SelectI64 {
                        condition: selected_instructions::SelectI64Condition::I64LessThan,
                    },
                    select_key,
                    select_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                    ],
                ));
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(4),
                    scalar_type: i64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }
            let mut func = SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance {
                        operations: Vec::new(),
                        edges: Vec::new(),
                    },
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(10),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Vec::new(),
                            implicit_uses: ret_row.implicit_uses.clone(),
                            implicit_defs: ret_row.implicit_defs.clone(),
                            clobbers: ret_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            };
            let _ = OperationId::new(1);
            let mut next_inst = 20u32;
            let mut next_vreg = 20u32;
            let mut next_val = 20u64;
            let mut budget = VectorParameterBudget::new(env.target().architecture, 1);
            let mut folded_groups = Vec::new();
            promote_scalar_floats(
                &mut func,
                &env,
                &keys,
                &packed_keys,
                vec128_class,
                |_| false,
                |_| false,
                &mut next_inst,
                &mut next_vreg,
                &mut next_val,
                &mut budget,
                &mut folded_groups,
            );
            func
        };

        // Negative: NZCV is live into SelectI64, so promoting NearestIeeeFloatArithmetic
        // into ScalarFloatBinaryReg (which clobbers NZCV on AArch64) must be refused.
        let guarded = build(true);
        assert!(
            guarded.blocks[0].instructions.iter().any(|i| matches!(
                i.kind,
                SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
            )),
            "AArch64 must not promote NearestIeeeFloatArithmetic into NZCV-clobbering ScalarFloatBinaryReg while NZCV is live"
        );
        assert!(
            !guarded.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::ScalarFloatBinaryReg { .. })),
            "NZCV-clobbering ScalarFloatBinaryReg must not be emitted across live NZCV"
        );

        // Positive twin: when NZCV is dead after the float add, promotion succeeds.
        let promoted = build(false);
        assert!(
            promoted.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::ScalarFloatBinaryReg { .. })),
            "when NZCV is dead, NearestIeeeFloatArithmetic should promote to ScalarFloatBinaryReg"
        );
    }

    #[test]
    fn refuses_stealing_load_provenance_across_prefold_store_mismatched_width_or_obligation_barrier()
     {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedLocalStorageSlot,
            SelectedTerminator, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, IntegerSign, IntegerType, ObligationId, OperationId, ScalarType, ValueId,
        };

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let fa_key = keys.frame_address.unwrap();
        let fa_row = env.constraint(fa_key).unwrap();
        let load32_key = keys.load32.unwrap();
        let load32_row = env.constraint(load32_key).unwrap();
        let store_key = keys.store.unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let copy_key = keys.copy_i64;
        let copy_row = env.constraint(copy_key).unwrap();
        let b2f32_key = keys.bits_to_float32.unwrap();
        let b2f32_row = env.constraint(b2f32_key).unwrap();
        let b2f64_key = keys.bits_to_float64.unwrap();
        let b2f64_row = env.constraint(b2f64_key).unwrap();
        let ret_key = keys.return_unit;
        let ret_row = env.constraint(ret_key).unwrap();
        let gpr_class = copy_row.operands[0].class;
        let vec128_class = b2f32_row.operands[1].class;
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let u128_ty = packed_vector_scalar_type();

        let slot = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let op_load = OperationId::new(11).unwrap();
        let obl_mid = ObligationId::new(7).unwrap();

        #[derive(Clone, Copy)]
        enum Case {
            PrefoldStore,
            MismatchedWidth,
            ObligationBarrier,
            CleanFold,
        }

        let run_case = |case: Case| {
            let mk =
                |id: u32,
                 kind: SelectedInstructionKind,
                 constraint: RegisterConstraintKey,
                 row: &RegisterInstructionConstraint,
                 vregs: &[VirtualRegisterId],
                 provenance: SelectedInstructionProvenance| SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind,
                    constraint,
                    operands: make_operands(row, vregs),
                    implicit_uses: row.implicit_uses.clone(),
                    implicit_defs: row.implicit_defs.clone(),
                    clobbers: row.clobbers.clone(),
                    provenance,
                };

            let mut load_prov = SelectedInstructionProvenance::default();
            load_prov.operations.push(op_load);
            if matches!(case, Case::ObligationBarrier) {
                load_prov.work.push(WorkSettlement {
                    site: PsiProvenance::Operation(op_load),
                    units: 1,
                });
            }

            let ext_ptr = VirtualRegisterId(0);
            let p_slot = VirtualRegisterId(1);
            let g_val = VirtualRegisterId(2);
            let x_f32 = VirtualRegisterId(3);
            let x_f64 = VirtualRegisterId(4);
            let g_mid = VirtualRegisterId(5);

            let mut insts = vec![
                mk(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_slot],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    1,
                    SelectedInstructionKind::Load32 { byte_offset: 0 },
                    load32_key,
                    load32_row,
                    &[ext_ptr, g_val],
                    load_prov,
                ),
            ];
            match case {
                Case::PrefoldStore => {
                    // Store to disjoint non-escaping slot BEFORE BitsToFloat32 stays a GPR Store
                    // consuming `g_val`, so Load32 survives and must retain its provenance.
                    insts.push(mk(
                        2,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 4,
                        },
                        store_key,
                        store_row,
                        &[p_slot, g_val],
                        SelectedInstructionProvenance::default(),
                    ));
                    insts.push(mk(
                        3,
                        SelectedInstructionKind::BitsToFloat32,
                        b2f32_key,
                        b2f32_row,
                        &[g_val, x_f32],
                        SelectedInstructionProvenance::default(),
                    ));
                }
                Case::MismatchedWidth => {
                    // Load32 consumed by both BitsToFloat32 and BitsToFloat64: BitsToFloat64
                    // cannot fold a 32-bit load, so Load32 survives and keeps its provenance.
                    insts.push(mk(
                        3,
                        SelectedInstructionKind::BitsToFloat32,
                        b2f32_key,
                        b2f32_row,
                        &[g_val, x_f32],
                        SelectedInstructionProvenance::default(),
                    ));
                    insts.push(mk(
                        4,
                        SelectedInstructionKind::BitsToFloat64,
                        b2f64_key,
                        b2f64_row,
                        &[g_val, x_f64],
                        SelectedInstructionProvenance::default(),
                    ));
                }
                Case::ObligationBarrier => {
                    let mut obl_prov = SelectedInstructionProvenance::default();
                    obl_prov.obligations.push(obl_mid);
                    insts.push(mk(
                        2,
                        SelectedInstructionKind::CopyI64,
                        copy_key,
                        copy_row,
                        &[ext_ptr, g_mid],
                        obl_prov,
                    ));
                    insts.push(mk(
                        3,
                        SelectedInstructionKind::BitsToFloat32,
                        b2f32_key,
                        b2f32_row,
                        &[g_val, x_f32],
                        SelectedInstructionProvenance::default(),
                    ));
                }
                Case::CleanFold => {
                    insts.push(mk(
                        3,
                        SelectedInstructionKind::BitsToFloat32,
                        b2f32_key,
                        b2f32_row,
                        &[g_val, x_f32],
                        SelectedInstructionProvenance::default(),
                    ));
                }
            }

            let vregs = vec![
                VirtualRegister {
                    id: ext_ptr,
                    scalar_type: i64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: p_slot,
                    scalar_type: i64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: g_val,
                    scalar_type: i64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: x_f32,
                    scalar_type: u128_ty,
                    class: vec128_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: x_f64,
                    scalar_type: u128_ty,
                    class: vec128_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(4),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: g_mid,
                    scalar_type: i64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];

            let mut func = SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance {
                        operations: Vec::new(),
                        edges: Vec::new(),
                    },
                    structural: None,
                    local_storage_slots: vec![SelectedLocalStorageSlot {
                        id: slot,
                        byte_size: 16,
                        alignment: 16,
                    }],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(10),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Vec::new(),
                            implicit_uses: ret_row.implicit_uses.clone(),
                            implicit_defs: ret_row.implicit_defs.clone(),
                            clobbers: ret_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            };
            let mut next_inst = 20u32;
            let mut next_vreg = 20u32;
            let mut next_val = 20u64;
            let mut budget = VectorParameterBudget::new(env.target().architecture, 1);
            let mut folded_groups = Vec::new();
            promote_scalar_floats(
                &mut func,
                &env,
                &keys,
                &packed_keys,
                vec128_class,
                |s| s == slot,
                |_| false,
                &mut next_inst,
                &mut next_vreg,
                &mut next_val,
                &mut budget,
                &mut folded_groups,
            );
            (func, folded_groups)
        };

        for (case, label) in [
            (Case::PrefoldStore, "prefold GPR Store"),
            (Case::MismatchedWidth, "mismatched-width BitsToFloat64"),
            (Case::ObligationBarrier, "intervening obligation barrier"),
        ] {
            let (func, folded) = run_case(case);
            let load_inst = func.blocks[0]
                .instructions
                .iter()
                .find(|i| i.id == SelectedInstructionId(1))
                .unwrap();
            assert_eq!(
                load_inst.provenance.operations,
                vec![op_load],
                "{label}: Load32 must retain its provenance"
            );
            let b2f = func.blocks[0]
                .instructions
                .iter()
                .find(|i| i.id == SelectedInstructionId(3))
                .unwrap();
            assert_eq!(
                b2f.kind,
                SelectedInstructionKind::BitsToFloat32,
                "{label}: BitsToFloat32 must not steal Load32 provenance"
            );
            assert!(
                folded.is_empty(),
                "{label}: must not record folded_ext_load_groups"
            );
        }

        // Positive twin: clean single-width same-block Load32 -> BitsToFloat32 folds cleanly.
        let (clean, folded) = run_case(Case::CleanFold);
        let b2f = clean.blocks[0]
            .instructions
            .iter()
            .find(|i| i.id == SelectedInstructionId(3))
            .unwrap();
        assert_eq!(
            b2f.kind,
            SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 }
        );
        assert_eq!(b2f.provenance.operations, vec![op_load]);
        assert_eq!(folded.len(), 1);
    }

    #[test]
    fn block_param_promotion_skips_multidef_and_preserves_spilled_gpr_param() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedLocalStorageSlot,
            SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding,
            SelectedValueTransport, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{BlockId, IeeeFloatFormat, ScalarType, ValueId};

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let vec128_class = env.constraint(packed_keys.load_128).unwrap().operands[1].class;
        let farith_key = keys.ieee_float_arithmetic.unwrap();
        let farith_row = env.constraint(farith_key).unwrap();
        let jump_key = keys.jump;
        let jump_row = env.constraint(jump_key).unwrap();
        let ret_key = keys.return_unit;
        let ret_row = env.constraint(ret_key).unwrap();
        let gpr_class = farith_row.operands[0].class;
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let form = selected_instructions::IeeeFloatArithmeticForm {
            format: IeeeFloatFormat::Binary64,
            operation: FloatOp::Add,
        };

        let build = |param_is_multi_def: bool, spill_param: bool| {
            let entry_arg = VirtualRegisterId(0);
            let param_gpr = VirtualRegisterId(1);
            let sum_gpr = VirtualRegisterId(2);
            let jump_inst = |id: u32| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::Jump,
                constraint: jump_key,
                operands: Vec::new(),
                implicit_uses: jump_row.implicit_uses.clone(),
                implicit_defs: jump_row.implicit_defs.clone(),
                clobbers: jump_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            };
            let binding = |arg_sv: u64, arg_reg: VirtualRegisterId| SelectedValueBinding {
                semantic: ValueBinding {
                    argument: ValueId::new(arg_sv).unwrap(),
                    parameter: ValueId::new(2).unwrap(),
                    scalar_type: f64_ty,
                },
                transport: SelectedValueTransport::Registers {
                    argument: arg_reg,
                    parameter: param_gpr,
                },
            };
            let local_slots = if spill_param {
                vec![SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill {
                        register: param_gpr,
                    },
                    byte_size: 8,
                    alignment: 8,
                }]
            } else {
                Vec::new()
            };
            let mut func = SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance {
                        operations: Vec::new(),
                        edges: Vec::new(),
                    },
                    structural: None,
                    local_storage_slots: local_slots,
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: entry_arg,
                            scalar_type: f64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: param_gpr,
                            scalar_type: f64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::BlockParameter {
                                source_value: ValueId::new(2).unwrap(),
                                block: SelectedBlockId(1),
                                parameter_index: 0,
                            },
                            definition_site: Some(ValueDefinitionSite::BlockParameter {
                                block: BlockId::new(2).unwrap(),
                                position: 0,
                            }),
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: sum_gpr,
                            scalar_type: f64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::InstructionResult {
                                source_value: ValueId::new(3).unwrap(),
                                instruction: SelectedInstructionId(1),
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Jump {
                            instruction: jump_inst(0),
                            successor: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: vec![binding(1, entry_arg)],
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                            constraint: farith_key,
                            operands: make_operands(farith_row, &[param_gpr, param_gpr, sum_gpr]),
                            implicit_uses: farith_row.implicit_uses.clone(),
                            implicit_defs: farith_row.implicit_defs.clone(),
                            clobbers: farith_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        }],
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(2),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: ret_key,
                                operands: Vec::new(),
                                implicit_uses: ret_row.implicit_uses.clone(),
                                implicit_defs: ret_row.implicit_defs.clone(),
                                clobbers: ret_row.clobbers.clone(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
                        },
                    },
                ]
                .into(),
            };
            let mut next_inst = 20u32;
            let mut next_vreg = 20u32;
            let mut next_val = 20u64;
            let mut budget = VectorParameterBudget::new(env.target().architecture, 2);
            let mut folded_groups = Vec::new();
            promote_scalar_floats(
                &mut func,
                &env,
                &keys,
                &packed_keys,
                vec128_class,
                |_| false,
                |v| param_is_multi_def && v == param_gpr,
                &mut next_inst,
                &mut next_vreg,
                &mut next_val,
                &mut budget,
                &mut folded_groups,
            );
            func
        };

        // Case 1: multi-def BlockParameter must NOT be promoted in Pass A.
        let mdef = build(true, false);
        assert_eq!(
            terminator_successors(&mdef.blocks[0].terminator)[0]
                .bindings
                .len(),
            1,
            "multi-def BlockParameter must not receive a shadow vector BlockParameter"
        );
        assert!(
            mdef.virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(1)),
            "multi-def BlockParameter must stay in virtual_registers"
        );

        // Case 2: single-def spilled BlockParameter promotes shadow XMM param,
        // but Pass C must NOT drop the spilled GPR param from virtual_registers.
        let spilled = build(false, true);
        assert_eq!(
            terminator_successors(&spilled.blocks[0].terminator)[0]
                .bindings
                .len(),
            2,
            "single-def spilled BlockParameter should still promote shadow vector param"
        );
        assert!(
            spilled
                .virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(1)),
            "Pass C must not drop GPR BlockParameter referenced by LocalStorageSlotId::Spill"
        );

        // Case 3 (positive twin): single-def unspilled dead GPR BlockParameter IS dropped in Pass C.
        let unspilled = build(false, false);
        assert_eq!(
            terminator_successors(&unspilled.blocks[0].terminator)[0]
                .bindings
                .len(),
            2,
            "single-def unspilled BlockParameter should promote shadow vector param"
        );
        assert!(
            !unspilled
                .virtual_registers
                .iter()
                .any(|r| r.id == VirtualRegisterId(1)),
            "Pass C should drop unspilled dead GPR BlockParameter"
        );
    }

    #[test]
    fn scalar_float_promotion_respects_inlined_obligations_on_loads_and_barriers() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
            VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IeeeFloatFormat, IntegerSign, IntegerType, MachineId, ObligationId,
            OperationId, ScalarType, ValueId,
        };

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let vec128_class = env.constraint(packed_keys.load_128).unwrap().operands[1].class;
        let load64_key = keys.load64.unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let gpr_class = load64_row.operands[0].class;
        let farith_key = keys.ieee_float_arithmetic.unwrap();
        let farith_row = env.constraint(farith_key).unwrap();
        let ret_key = keys.return_unit;
        let ret_row = env.constraint(ret_key).unwrap();
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let ptr_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let form = selected_instructions::IeeeFloatArithmeticForm {
            format: IeeeFloatFormat::Binary64,
            operation: FloatOp::Add,
        };

        let run = |load_has_inlined_obl: bool, mid_has_inlined_obl: bool| {
            let op_id = OperationId::new(1).unwrap();
            let mut load_prov = SelectedInstructionProvenance::default();
            load_prov.operations.push(op_id);
            load_prov
                .work
                .push(operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                    units: 1,
                });
            if load_has_inlined_obl {
                load_prov.push_inlined_obligation(
                    MachineId::new(9).unwrap(),
                    ObligationId::new(1).unwrap(),
                );
            }
            let mut mid_prov = SelectedInstructionProvenance::default();
            if mid_has_inlined_obl {
                mid_prov.push_inlined_obligation(
                    MachineId::new(9).unwrap(),
                    ObligationId::new(1).unwrap(),
                );
            }
            let base = VirtualRegisterId(0);
            let loaded = VirtualRegisterId(1);
            let other = VirtualRegisterId(2);
            let scratch = VirtualRegisterId(3);
            let sum = VirtualRegisterId(4);
            let mut func = SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: base,
                            class: gpr_class,
                            scalar_type: ptr_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: loaded,
                            class: gpr_class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: other,
                            class: gpr_class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: scratch,
                            class: gpr_class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: sum,
                            class: gpr_class,
                            scalar_type: f64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(3),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                            constraint: load64_key,
                            operands: make_operands(load64_row, &[base, loaded]),
                            implicit_uses: load64_row.implicit_uses.clone(),
                            implicit_defs: load64_row.implicit_defs.clone(),
                            clobbers: load64_row.clobbers.clone(),
                            provenance: load_prov,
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::WrappingAddI64,
                            constraint: keys.add_i64,
                            operands: make_operands(add_row, &[other, other, scratch]),
                            implicit_uses: add_row.implicit_uses.clone(),
                            implicit_defs: add_row.implicit_defs.clone(),
                            clobbers: add_row.clobbers.clone(),
                            provenance: mid_prov,
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                            constraint: farith_key,
                            operands: make_operands(farith_row, &[loaded, other, sum]),
                            implicit_uses: farith_row.implicit_uses.clone(),
                            implicit_defs: farith_row.implicit_defs.clone(),
                            clobbers: farith_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(4),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Vec::new(),
                            implicit_uses: ret_row.implicit_uses.clone(),
                            implicit_defs: ret_row.implicit_defs.clone(),
                            clobbers: ret_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            };
            let mut next_inst = 20u32;
            let mut next_vreg = 20u32;
            let mut next_val = 20u64;
            let mut budget = VectorParameterBudget::new(env.target().architecture, 2);
            let mut folded_groups = Vec::new();
            promote_scalar_floats(
                &mut func,
                &env,
                &keys,
                &packed_keys,
                vec128_class,
                |_| false,
                |_| false,
                &mut next_inst,
                &mut next_vreg,
                &mut next_val,
                &mut budget,
                &mut folded_groups,
            );
            (func, folded_groups)
        };

        // Positive baseline: without inlined_obligations, the work-bearing Load64 folds
        // directly into PackedLoad64ZeroExtend and transfers its provenance.
        let (plain_func, plain_groups) = run(false, false);
        assert_eq!(plain_groups.len(), 1);
        assert!(
            plain_func.blocks[0].instructions[0]
                .provenance
                .work
                .is_empty()
        );

        // Negative 1: Load64 carrying inlined_obligations must not fold into PackedLoad64ZeroExtend.
        let (obl_load_func, obl_load_groups) = run(true, false);
        assert!(
            obl_load_groups.is_empty(),
            "Load64 with inlined_obligations must not fold into PackedLoad64ZeroExtend"
        );
        assert_eq!(
            obl_load_func.blocks[0].instructions[0]
                .provenance
                .work
                .len(),
            1
        );

        // Negative 2: intervening instruction with inlined_obligations must evict the
        // provenance-bearing pending Load64 so work does not sink past the obligation.
        let (obl_mid_func, obl_mid_groups) = run(false, true);
        assert!(
            obl_mid_groups.is_empty(),
            "work-bearing Load64 must not sink past an intervening inlined_obligations barrier"
        );
        assert_eq!(
            obl_mid_func.blocks[0].instructions[0].provenance.work.len(),
            1
        );
    }

    #[test]
    fn nearest_float_promotion_refuses_dropping_implicit_defs_and_early_clobber_uses() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
            VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{BlockId, EdgeId, IeeeFloatFormat, ScalarType, ValueId};
        use std::sync::Arc;

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let vec128_class = env.constraint(packed_keys.load_128).unwrap().operands[1].class;
        let farith_key = keys.ieee_float_arithmetic.unwrap();
        let farith_row = env.constraint(farith_key).unwrap();
        let ret_key = keys.return_unit;
        let ret_row = env.constraint(ret_key).unwrap();
        let gpr_class = farith_row.operands[0].class;
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let form = selected_instructions::IeeeFloatArithmeticForm {
            format: IeeeFloatFormat::Binary64,
            operation: FloatOp::Add,
        };
        let extra_def_unit = env
            .physical()
            .model()
            .view_named("condition_flags")
            .unwrap()
            .units[0];

        let run = |extra_implicit_def: bool, early_clobber_use: bool| {
            let mut ops = make_operands(
                farith_row,
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                ],
            );
            if early_clobber_use {
                ops[0].early_clobber = true;
            }
            let mut implicit_defs = farith_row.implicit_defs.clone();
            if extra_implicit_def {
                implicit_defs.push(extra_def_unit);
            }
            let mut func = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    local_storage_slots: Vec::new(),
                    structural_block_parameters: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            scalar_type: f64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            scalar_type: f64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(2),
                            scalar_type: f64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(0),
                                operand: 2,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                        constraint: farith_key,
                        operands: ops,
                        implicit_uses: farith_row.implicit_uses.clone(),
                        implicit_defs,
                        clobbers: farith_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    }],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Vec::new(),
                            implicit_uses: ret_row.implicit_uses.clone(),
                            implicit_defs: ret_row.implicit_defs.clone(),
                            clobbers: ret_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            };
            let mut next_inst = 10u32;
            let mut next_vreg = 10u32;
            let mut next_val = 10u64;
            let mut budget = VectorParameterBudget::new(env.target().architecture, 2);
            let mut folded_groups = Vec::new();
            promote_scalar_floats(
                &mut func,
                &env,
                &keys,
                &packed_keys,
                vec128_class,
                |_| false,
                |_| false,
                &mut next_inst,
                &mut next_vreg,
                &mut next_val,
                &mut budget,
                &mut folded_groups,
            );
            func.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::ScalarFloatBinaryReg { .. }))
        };

        assert!(
            run(false, false),
            "unconstrained NearestIeeeFloatArithmetic should promote to ScalarFloatBinaryReg"
        );
        assert!(
            !run(true, false),
            "NearestIeeeFloatArithmetic carrying extra implicit_defs must not promote"
        );
        assert!(
            !run(false, true),
            "NearestIeeeFloatArithmetic with an early-clobber Use operand must not promote"
        );
    }

    #[test]
    fn bits_to_float_refuses_folding_pending_load_when_target_carries_obligations() {
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
            VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IeeeFloatFormat, IntegerSign, IntegerType, MachineId, ObligationId,
            ScalarType, ValueId,
        };
        use std::sync::Arc;

        let env =
            register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
                .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let vec128_class = env.constraint(packed_keys.load_128).unwrap().operands[1].class;
        let load64_key = keys.load64.unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let b2f64_key = keys.bits_to_float64.unwrap();
        let b2f64_row = env.constraint(b2f64_key).unwrap();
        let ret_key = keys.return_unit;
        let ret_row = env.constraint(ret_key).unwrap();
        let gpr_class = load64_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);

        let run = |b2f_has_obligations: bool| {
            let mut b2f_prov = SelectedInstructionProvenance::default();
            if b2f_has_obligations {
                b2f_prov.push_inlined_obligation(
                    MachineId::new(2).unwrap(),
                    ObligationId::new(9).unwrap(),
                );
            }
            let mut func = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    local_storage_slots: Vec::new(),
                    structural_block_parameters: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            scalar_type: u64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            scalar_type: u64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(0),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(2),
                            scalar_type: f64_ty,
                            class: vec128_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(0),
                            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                            constraint: load64_key,
                            operands: make_operands(
                                load64_row,
                                &[VirtualRegisterId(0), VirtualRegisterId(1)],
                            ),
                            implicit_uses: load64_row.implicit_uses.clone(),
                            implicit_defs: load64_row.implicit_defs.clone(),
                            clobbers: load64_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::BitsToFloat64,
                            constraint: b2f64_key,
                            operands: make_operands(
                                b2f64_row,
                                &[VirtualRegisterId(1), VirtualRegisterId(2)],
                            ),
                            implicit_uses: b2f64_row.implicit_uses.clone(),
                            implicit_defs: b2f64_row.implicit_defs.clone(),
                            clobbers: b2f64_row.clobbers.clone(),
                            provenance: b2f_prov,
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: ret_key,
                            operands: Vec::new(),
                            implicit_uses: ret_row.implicit_uses.clone(),
                            implicit_defs: ret_row.implicit_defs.clone(),
                            clobbers: ret_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            };
            let mut next_inst = 10u32;
            let mut next_vreg = 10u32;
            let mut next_val = 10u64;
            let mut budget = VectorParameterBudget::new(env.target().architecture, 2);
            let mut folded_groups = Vec::new();
            promote_scalar_floats(
                &mut func,
                &env,
                &keys,
                &packed_keys,
                vec128_class,
                |_| false,
                |_| false,
                &mut next_inst,
                &mut next_vreg,
                &mut next_val,
                &mut budget,
                &mut folded_groups,
            );
            folded_groups.len()
        };

        assert_eq!(
            run(false),
            1,
            "plain BitsToFloat64 should fold pending Load64 into PackedLoad64ZeroExtend"
        );
        assert_eq!(
            run(true),
            0,
            "BitsToFloat64 carrying inlined_obligations must not absorb a pending Load64"
        );
    }
}
