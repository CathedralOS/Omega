use super::*;
use selected_instructions::IeeeFloatArithmeticOperation as FloatOp;
use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;

#[derive(Clone, Copy)]
struct PendingScalarLoad {
    load_id: SelectedInstructionId,
    base: VirtualRegisterId,
    byte_offset: u32,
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

        let (
            bits_use_vec128_flag,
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
        let copy_128 = packed_keys
            .copy_128_reg
            .and_then(|k| Some((k, environment.constraint(k)?)));

        Some(Self {
            binary_key,
            binary_row,
            unary_key,
            unary_row,
            compare_key,
            compare_row,
            bits_use_vec128: bits_use_vec128_flag,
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
        })
    }
}

fn has_fixed_or_tied(inst: &SelectedInstruction) -> bool {
    inst.operands
        .iter()
        .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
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

#[allow(clippy::too_many_arguments)]
pub(super) fn promote_scalar_floats(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    next_value_id: &mut u64,
    folded_ext_load_groups: &mut Vec<FoldedExtLoadGroup>,
) {
    let Some(sf) = ScalarFloatKeys::resolve(environment, keys, packed_keys, vec128_class) else {
        return;
    };

    let mut added_vregs: Vec<VirtualRegister> = Vec::new();

    // Pass A: Discover promotable scalar float BlockParameters on loop/merge blocks
    // (exact same edge-shape contract as VecBlockParam in vector_promotion.rs).
    let block_index_by_id: HashMap<SelectedBlockId, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let mut incoming_edges: Vec<Vec<(usize, usize)>> = vec![Vec::new(); function.blocks.len()];
    for (src_idx, block) in function.blocks.iter().enumerate() {
        for (edge_ord, succ) in terminator_successors(&block.terminator).iter().enumerate() {
            if let Some(&dst_idx) = block_index_by_id.get(&succ.block) {
                incoming_edges[dst_idx].push((src_idx, edge_ord));
            }
        }
    }

    // Only promote float BlockParameters that are actually consumed by a supported scalar float op
    // (or transitively feed another such BlockParameter), to avoid unnecessary conversions on
    // pass-through float values that never do arithmetic.
    let mut float_used_vregs: HashSet<VirtualRegisterId> = HashSet::new();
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
                        float_used_vregs.insert(op.virtual_register);
                    }
                }
            }
        }
    }

    let mut block_float_params: Vec<Vec<FloatBlockParam>> = vec![Vec::new(); function.blocks.len()];
    const MAX_FLOAT_PARAMS_PER_BLOCK: usize = 6;
    if sf.copy_128.is_some() && !float_used_vregs.is_empty() {
        for b in 0..function.blocks.len() {
            let block_id = function.blocks[b].id;
            if block_id == function.entry_block || incoming_edges[b].is_empty() {
                continue;
            }
            let SelectedBlockOrigin::Source(source_block) = function.blocks[b].origin else {
                continue;
            };
            let mut base_len: Option<usize> = None;
            let mut edges_ok = true;
            for &(pred, edge_ord) in &incoming_edges[b] {
                let succs = terminator_successors(&function.blocks[pred].terminator);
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
                continue;
            };
            let existing_params_ok = function.virtual_registers.iter().all(|r| {
                !matches!(
                    r.origin,
                    VirtualRegisterOrigin::BlockParameter {
                        block,
                        parameter_index,
                        ..
                    } if block == block_id && parameter_index >= base_len
                )
            });
            if !existing_params_ok {
                continue;
            }

            let mut candidates: Vec<(usize, VirtualRegisterId, bool)> = function
                .virtual_registers
                .iter()
                .filter_map(|r| {
                    let VirtualRegisterOrigin::BlockParameter {
                        block,
                        parameter_index,
                        ..
                    } = r.origin
                    else {
                        return None;
                    };
                    if block != block_id || parameter_index >= base_len {
                        return None;
                    }
                    if !float_used_vregs.contains(&r.id) {
                        return None;
                    }
                    let ScalarType::IeeeFloat(fmt) = r.scalar_type else {
                        return None;
                    };
                    let double = fmt != semantic_vocabulary::IeeeFloatFormat::Binary32;
                    // Every incoming edge must carry a Register transport at this index.
                    let all_reg = incoming_edges[b].iter().all(|&(pred, edge_ord)| {
                        let succs = terminator_successors(&function.blocks[pred].terminator);
                        matches!(
                            succs[edge_ord].bindings[parameter_index].transport,
                            SelectedValueTransport::Registers { .. }
                        )
                    });
                    all_reg.then_some((parameter_index, r.id, double))
                })
                .collect();
            candidates.sort_by_key(|&(idx, _, _)| idx);

            for (param_idx, (orig_param_idx, param_gpr, double)) in (base_len..).zip(candidates) {
                if block_float_params[b].len() >= MAX_FLOAT_PARAMS_PER_BLOCK {
                    break;
                }
                let Ok(position) = u32::try_from(param_idx) else {
                    break;
                };
                let param_xmm = VirtualRegisterId(*next_vreg_id);
                *next_vreg_id = next_vreg_id.saturating_add(1);
                let param_source_value = alloc_value_id(next_value_id);
                added_vregs.push(VirtualRegister {
                    id: param_xmm,
                    scalar_type: packed_vector_scalar_type(),
                    class: vec128_class,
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
                block_float_params[b].push(FloatBlockParam {
                    orig_param_idx,
                    param_gpr,
                    double,
                    param_xmm,
                    param_source_value,
                });
            }
        }
    }

    // In valid SSA, any block that uses a BlockParameter `param_gpr` is dominated by its
    // defining block, so its shadow `param_xmm` (defined at the exact same block entry) is
    // live and available at every use site across the loop body and exit blocks.
    let mut global_param_xmm: HashMap<(VirtualRegisterId, bool), VirtualRegisterId> =
        HashMap::new();
    for fps in &block_float_params {
        for fp in fps {
            global_param_xmm.insert((fp.param_gpr, fp.double), fp.param_xmm);
        }
    }

    // Pass B: Promote instructions per block (pre-seeded with shadow VECTOR128 BlockParameters,
    // and inheriting `gpr_to_xmm` across single-predecessor edges such as EdgeTransfer blocks
    // so loop back-edges pass promoted XMM registers directly with zero GPR<->XMM round-trips).
    let mut exit_gpr_to_xmm: Vec<Option<HashMap<(VirtualRegisterId, bool), VirtualRegisterId>>> =
        vec![None; function.blocks.len()];
    // Compute a simple reverse postorder from entry_block so single predecessors are visited first.
    let mut rpo: Vec<usize> = Vec::with_capacity(function.blocks.len());
    {
        let mut visited = vec![false; function.blocks.len()];
        let entry_idx = block_index_by_id
            .get(&function.entry_block)
            .copied()
            .unwrap_or(0);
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
            for succ in terminator_successors(&function.blocks[u].terminator) {
                if let Some(&v) = block_index_by_id.get(&succ.block)
                    && !visited[v]
                {
                    stack.push((v, false));
                }
            }
        }
        rpo.reverse();
        for (i, &was_visited) in visited.iter().enumerate() {
            if !was_visited {
                rpo.push(i);
            }
        }
    }

    let mut rebound_defs: HashMap<
        (VirtualRegisterId, SelectedInstructionId),
        SelectedInstructionId,
    > = HashMap::new();

    for b_idx in rpo {
        let mut gpr_to_xmm: HashMap<(VirtualRegisterId, bool), VirtualRegisterId> =
            if incoming_edges[b_idx].len() == 1
                && let Some(pred_map) = &exit_gpr_to_xmm[incoming_edges[b_idx][0].0]
            {
                pred_map.clone()
            } else {
                global_param_xmm.clone()
            };
        for fp in &block_float_params[b_idx] {
            gpr_to_xmm.insert((fp.param_gpr, fp.double), fp.param_xmm);
        }
        let mut pending_loads: HashMap<VirtualRegisterId, PendingScalarLoad> = HashMap::new();
        let mut out: Vec<SelectedInstruction> =
            Vec::with_capacity(function.blocks[b_idx].instructions.len());

        let invalidate_vreg =
            |vreg: VirtualRegisterId,
             gpr_to_xmm: &mut HashMap<(VirtualRegisterId, bool), VirtualRegisterId>,
             pending_loads: &mut HashMap<VirtualRegisterId, PendingScalarLoad>| {
                gpr_to_xmm.remove(&(vreg, false));
                gpr_to_xmm.remove(&(vreg, true));
                gpr_to_xmm.retain(|_, &mut xmm| xmm != vreg);
                pending_loads.remove(&vreg);
                pending_loads.retain(|_, l| l.base != vreg);
            };

        let ensure_xmm =
            |gpr: VirtualRegisterId,
             double: bool,
             out: &mut Vec<SelectedInstruction>,
             gpr_to_xmm: &mut HashMap<(VirtualRegisterId, bool), VirtualRegisterId>,
             pending_loads: &HashMap<VirtualRegisterId, PendingScalarLoad>,
             next_inst_id: &mut u32,
             next_vreg_id: &mut u32,
             added_vregs: &mut Vec<VirtualRegister>,
             folded_ext_load_groups: &mut Vec<FoldedExtLoadGroup>|
             -> VirtualRegisterId {
                if let Some(&xmm) = gpr_to_xmm.get(&(gpr, double)) {
                    return xmm;
                }
                let inst_id = SelectedInstructionId(*next_inst_id);
                *next_inst_id += 1;
                let xmm = alloc_vec128_vreg(next_vreg_id, added_vregs, vec128_class, inst_id, 1);
                if let Some(&load) = pending_loads.get(&gpr)
                    && load.double == double
                {
                    let (kind, key, row) = if double {
                        (
                            SelectedInstructionKind::PackedLoad64ZeroExtend {
                                byte_offset: load.byte_offset,
                            },
                            sf.load_64_key,
                            sf.load_64_row,
                        )
                    } else {
                        (
                            SelectedInstructionKind::PackedLoad32ZeroExtend {
                                byte_offset: load.byte_offset,
                            },
                            sf.load_32_key,
                            sf.load_32_row,
                        )
                    };
                    out.push(build_inst(
                        inst_id,
                        kind,
                        key,
                        row,
                        &[load.base, xmm],
                        SelectedInstructionProvenance::default(),
                    ));
                    folded_ext_load_groups.push(FoldedExtLoadGroup::from_pair(
                        load.load_id,
                        None,
                        inst_id,
                    ));
                } else {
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
                }
                if !multi_def_vregs.contains(&gpr) {
                    gpr_to_xmm.insert((gpr, double), xmm);
                }
                xmm
            };

        let can_transfer_to_term = !matches!(
            function.blocks[b_idx].terminator,
            SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
        ) && !terminator_successors(&function.blocks[b_idx].terminator)
            .iter()
            .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
        for mut inst in std::mem::take(&mut function.blocks[b_idx].instructions) {
            if !has_fixed_or_tied(&inst) {
                match inst.kind {
                    SelectedInstructionKind::Load32 { byte_offset } if inst.operands.len() == 2 => {
                        let base = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        invalidate_vreg(dst, &mut gpr_to_xmm, &mut pending_loads);
                        if !multi_def_vregs.contains(&dst)
                            && !multi_def_vregs.contains(&base)
                            && (is_pure_provenance(&inst.provenance)
                                || (can_transfer_to_term
                                    && inst.provenance.obligations.is_empty()
                                    && inst.provenance.edges.is_empty()))
                        {
                            pending_loads.insert(
                                dst,
                                PendingScalarLoad {
                                    load_id: inst.id,
                                    base,
                                    byte_offset,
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
                        invalidate_vreg(dst, &mut gpr_to_xmm, &mut pending_loads);
                        if !multi_def_vregs.contains(&dst)
                            && !multi_def_vregs.contains(&base)
                            && (is_pure_provenance(&inst.provenance)
                                || (can_transfer_to_term
                                    && inst.provenance.obligations.is_empty()
                                    && inst.provenance.edges.is_empty()))
                        {
                            pending_loads.insert(
                                dst,
                                PendingScalarLoad {
                                    load_id: inst.id,
                                    base,
                                    byte_offset,
                                    double: true,
                                },
                            );
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        invalidate_vreg(dst, &mut gpr_to_xmm, &mut pending_loads);
                        if !multi_def_vregs.contains(&dst) {
                            for double in [false, true] {
                                if let Some(&xmm) = gpr_to_xmm.get(&(src, double)) {
                                    gpr_to_xmm.insert((dst, double), xmm);
                                }
                            }
                            if let Some(&load) = pending_loads.get(&src) {
                                pending_loads.insert(dst, load);
                            }
                        }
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
                        invalidate_vreg(gpr, &mut gpr_to_xmm, &mut pending_loads);
                        if !multi_def_vregs.contains(&gpr) && !multi_def_vregs.contains(&xmm) {
                            gpr_to_xmm.insert((gpr, double), xmm);
                        }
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
                        invalidate_vreg(xmm, &mut gpr_to_xmm, &mut pending_loads);
                        if let Some(&existing_xmm) = gpr_to_xmm.get(&(gpr, double))
                            && let Some((copy_key, copy_row)) = sf.copy_128
                        {
                            inst.kind = SelectedInstructionKind::PackedCopy128Reg;
                            inst.constraint = copy_key;
                            inst.operands = make_operands(copy_row, &[existing_xmm, xmm]);
                            inst.implicit_uses = copy_row.implicit_uses.clone();
                            inst.implicit_defs = copy_row.implicit_defs.clone();
                            inst.clobbers = copy_row.clobbers.clone();
                        } else if !multi_def_vregs.contains(&gpr) && !multi_def_vregs.contains(&xmm)
                        {
                            gpr_to_xmm.insert((gpr, double), xmm);
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                        if is_supported_binary(form.operation) && inst.operands.len() == 3 =>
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
                            &pending_loads,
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
                            &pending_loads,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                            folded_ext_load_groups,
                        );
                        let dst_xmm = alloc_vec128_vreg(
                            next_vreg_id,
                            &mut added_vregs,
                            vec128_class,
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
                        invalidate_vreg(dst_gpr, &mut gpr_to_xmm, &mut pending_loads);
                        if !multi_def_vregs.contains(&dst_gpr) {
                            gpr_to_xmm.insert((dst_gpr, double), dst_xmm);
                        }
                        continue;
                    }
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                        if is_supported_unary(form.operation) && inst.operands.len() == 2 =>
                    {
                        let dst_double = !form.is_binary32();
                        let src_double = match form.operation {
                            FloatOp::SquareRoot => dst_double,
                            FloatOp::ConvertFormat => !dst_double,
                            _ => unreachable!(),
                        };
                        let src_gpr = inst.operands[0].virtual_register;
                        let dst_gpr = inst.operands[1].virtual_register;
                        let src_xmm = ensure_xmm(
                            src_gpr,
                            src_double,
                            &mut out,
                            &mut gpr_to_xmm,
                            &pending_loads,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                            folded_ext_load_groups,
                        );
                        let dst_xmm = alloc_vec128_vreg(
                            next_vreg_id,
                            &mut added_vregs,
                            vec128_class,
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
                        invalidate_vreg(dst_gpr, &mut gpr_to_xmm, &mut pending_loads);
                        if !multi_def_vregs.contains(&dst_gpr) {
                            gpr_to_xmm.insert((dst_gpr, dst_double), dst_xmm);
                        }
                        continue;
                    }
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                        if is_supported_compare(form.operation) && inst.operands.len() == 3 =>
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
                            &pending_loads,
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
                            &pending_loads,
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
                        invalidate_vreg(dst_gpr, &mut gpr_to_xmm, &mut pending_loads);
                        continue;
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size: 4,
                    } if inst.operands.len() == 2 => {
                        let base = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        if let Some(&xmm_val) = gpr_to_xmm.get(&(val, false)) {
                            inst.kind = SelectedInstructionKind::PackedStore32 { byte_offset };
                            inst.constraint = sf.store_32_key;
                            inst.operands = make_operands(sf.store_32_row, &[base, xmm_val]);
                            inst.implicit_uses = sf.store_32_row.implicit_uses.clone();
                            inst.implicit_defs = sf.store_32_row.implicit_defs.clone();
                            inst.clobbers = sf.store_32_row.clobbers.clone();
                        }
                        pending_loads.clear();
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Store64 { byte_offset, .. }
                    | SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size: 8,
                    } if inst.operands.len() == 2 => {
                        let base = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        if let Some(&xmm_val) = gpr_to_xmm.get(&(val, true)) {
                            inst.kind = SelectedInstructionKind::PackedStore64 { byte_offset };
                            inst.constraint = sf.store_64_key;
                            inst.operands = make_operands(sf.store_64_row, &[base, xmm_val]);
                            inst.implicit_uses = sf.store_64_row.implicit_uses.clone();
                            inst.implicit_defs = sf.store_64_row.implicit_defs.clone();
                            inst.clobbers = sf.store_64_row.clobbers.clone();
                        }
                        pending_loads.clear();
                        out.push(inst);
                        continue;
                    }
                    _ => {}
                }
            }

            // Default: invalidate any written vregs and clear pending loads on memory-writing / call ops.
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    invalidate_vreg(op.virtual_register, &mut gpr_to_xmm, &mut pending_loads);
                }
            }
            if register_op_purity(&inst.kind).is_none()
                && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
            {
                pending_loads.clear();
            }
            out.push(inst);
        }

        // Attach shadow VECTOR128 bindings for outgoing edges targeting promoted float BlockParameters.
        let outgoing_targets: Vec<(usize, usize)> =
            terminator_successors(&function.blocks[b_idx].terminator)
                .iter()
                .enumerate()
                .filter_map(|(edge_ord, succ)| {
                    block_index_by_id
                        .get(&succ.block)
                        .copied()
                        .filter(|&t| !block_float_params[t].is_empty())
                        .map(|t| (edge_ord, t))
                })
                .collect();
        for (edge_ord, target_b) in outgoing_targets {
            let mut edge_seen_args: HashSet<VirtualRegisterId> = HashSet::new();
            let mut new_bindings: Vec<SelectedValueBinding> =
                Vec::with_capacity(block_float_params[target_b].len());
            for &fp in &block_float_params[target_b] {
                let arg_gpr = {
                    let succs = terminator_successors(&function.blocks[b_idx].terminator);
                    match succs[edge_ord].bindings[fp.orig_param_idx].transport {
                        SelectedValueTransport::Registers { argument, .. } => argument,
                        _ => continue,
                    }
                };
                let mut arg_xmm = ensure_xmm(
                    arg_gpr,
                    fp.double,
                    &mut out,
                    &mut gpr_to_xmm,
                    &pending_loads,
                    next_inst_id,
                    next_vreg_id,
                    &mut added_vregs,
                    folded_ext_load_groups,
                );
                let defined_in_block = out.iter().any(|inst| {
                    inst.operands.iter().any(|op| {
                        matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) && op.virtual_register == arg_xmm
                    })
                });
                let needs_copy = !edge_seen_args.insert(arg_xmm)
                    || (!defined_in_block && arg_xmm != fp.param_xmm)
                    || added_vregs
                        .iter()
                        .chain(function.virtual_registers.iter())
                        .find(|r| r.id == arg_xmm)
                        .is_some_and(|r| {
                            r.scalar_type != packed_vector_scalar_type()
                                || !matches!(
                                    r.origin,
                                    VirtualRegisterOrigin::EntryParameter { .. }
                                        | VirtualRegisterOrigin::BlockParameter { .. }
                                        | VirtualRegisterOrigin::InstructionResult { .. }
                                        | VirtualRegisterOrigin::InstructionScratch { .. }
                                )
                        });
                if needs_copy && let Some((copy_key, copy_row)) = sf.copy_128 {
                    let copy_id = SelectedInstructionId(*next_inst_id);
                    *next_inst_id += 1;
                    let copied =
                        alloc_vec128_vreg(next_vreg_id, &mut added_vregs, vec128_class, copy_id, 1);
                    out.push(build_inst(
                        copy_id,
                        SelectedInstructionKind::PackedCopy128Reg,
                        copy_key,
                        copy_row,
                        &[arg_xmm, copied],
                        SelectedInstructionProvenance::default(),
                    ));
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
                        scalar_type: packed_vector_scalar_type(),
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

        function.blocks[b_idx].instructions = out;
        exit_gpr_to_xmm[b_idx] = Some(gpr_to_xmm);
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
                _ => {}
            }
        }
    }

    function.virtual_registers.extend(added_vregs);

    // Pass C: Drop original GPR BlockParameters that are now completely unused
    // (only kept alive by their own incoming edge bindings), marking those bindings Unused
    // so dce_and_copy_prop can eliminate the now-dead Float32/64ToBits conversions.
    let mut promoted_gpr_params: HashMap<VirtualRegisterId, (usize, usize)> = HashMap::new();
    for (b_idx, fps) in block_float_params.iter().enumerate() {
        for fp in fps {
            promoted_gpr_params.insert(fp.param_gpr, (b_idx, fp.orig_param_idx));
        }
    }
    if !promoted_gpr_params.is_empty() {
        loop {
            let mut used_outside_self: HashSet<VirtualRegisterId> = HashSet::new();
            for block in &function.blocks {
                for inst in &block.instructions {
                    for op in &inst.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) {
                            used_outside_self.insert(op.virtual_register);
                        }
                    }
                }
                let term = terminator_instruction(&block.terminator);
                for op in &term.operands {
                    used_outside_self.insert(op.virtual_register);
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
                                used_outside_self.insert(argument);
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
                                used_outside_self.insert(r);
                            }
                            _ => {}
                        }
                    }
                }
            }

            let dead_params: Vec<(VirtualRegisterId, usize, usize)> = promoted_gpr_params
                .iter()
                .filter(|&(vreg, _)| !used_outside_self.contains(vreg))
                .map(|(&vreg, &(b_idx, orig_idx))| (vreg, b_idx, orig_idx))
                .collect();
            if dead_params.is_empty() {
                break;
            }
            let mut dead_set: HashSet<VirtualRegisterId> = HashSet::new();
            for (vreg, target_b, orig_idx) in dead_params {
                promoted_gpr_params.remove(&vreg);
                dead_set.insert(vreg);
                for &(pred, edge_ord) in &incoming_edges[target_b] {
                    if let Some(succ_edge) = selected_instructions::terminator_successors_mut(
                        &mut function.blocks[pred].terminator,
                    )
                    .into_iter()
                    .nth(edge_ord)
                    {
                        succ_edge.bindings[orig_idx].transport = SelectedValueTransport::Unused;
                    }
                }
            }
            function
                .virtual_registers
                .retain(|r| !dead_set.contains(&r.id));
        }
    }
}
