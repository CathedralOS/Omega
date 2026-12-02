use super::*;

/// Promotion can synthesize a packed mask as two integer literals and a register
/// insert. Move the whole construction to a loop's unique entering edge. Keep
/// the construction inside loops containing calls, whose ABI may clobber every
/// full-width vector register.
pub(super) fn hoist(
    function: &mut SelectedFunction,
    cfg: &CfgInfo,
    copy: Option<&RegisterInstructionConstraint>,
) {
    if !function.boundary_settlements.is_empty() {
        return;
    }
    let multiple_defs = collect_multi_def_vregs(function);
    let stable = immutable_inputs(function, &multiple_defs);
    let mut memory: Vec<_> = function
        .memory_accesses
        .iter()
        .map(|row| row.instruction)
        .collect();
    memory.sort_unstable();
    let other_accesses: HashSet<_> = function
        .memory_accesses
        .iter()
        .filter(|row| row.role != SelectedMemoryAccessRole::ReadPlace)
        .map(|row| row.instruction)
        .collect();
    let register_count = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    for &header in cfg.rpo.iter().rev() {
        if function.blocks[header].id == function.entry_block || cfg.in_call_cycle[header] {
            continue;
        }
        let mut backedges = cfg.incoming_edges[header]
            .iter()
            .map(|&(p, _)| p)
            .filter(|&p| cfg.dom[p][header])
            .peekable();
        if backedges.peek().is_none() {
            continue;
        }
        let mut entries = cfg.incoming_edges[header]
            .iter()
            .map(|&(p, _)| p)
            .filter(|&p| !cfg.dom[p][header]);
        let Some(preheader) = entries.next() else {
            continue;
        };
        if entries.next().is_some() || cfg.succs[preheader].len() != 1 {
            continue;
        }
        let mut member = vec![false; function.blocks.len()];
        member[header] = true;
        let mut pending: Vec<_> = backedges.collect();
        while let Some(block) = pending.pop() {
            if std::mem::replace(&mut member[block], true) {
                continue;
            }
            pending.extend(
                cfg.incoming_edges[block]
                    .iter()
                    .map(|&(p, _)| p)
                    .filter(|&p| cfg.dom[p][header]),
            );
        }

        let mut packed_input = vec![false; register_count];
        for &block in cfg.rpo.iter().filter(|&&b| member[b]) {
            for inst in &function.blocks[block].instructions {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedFromGpr64ZeroExtend
                        | SelectedInstructionKind::PackedFromGpr64Pair
                ) {
                    for operand in &inst.operands {
                        if operand.access == RegisterOperandAccess::Use {
                            packed_input[operand.virtual_register.0 as usize] = true;
                        }
                    }
                }
            }
        }
        let mut shared_reads = HashMap::new();
        let mut loaded = HashMap::new();
        let mut available = vec![false; register_count];
        let mut moved = Vec::new();
        for &block in cfg.rpo.iter().filter(|&&b| member[b]) {
            function.blocks[block].instructions.retain_mut(|inst| {
                if let SelectedInstructionKind::PackedLoad128 { byte_offset } = inst.kind
                    && let Some(row) = copy
                    && let [base, dst] = inst.operands.as_slice()
                    && stable.get(&base.virtual_register).is_some_and(|&size| {
                        byte_offset.checked_add(16).is_some_and(|end| end <= size)
                    })
                    && inst.provenance == SelectedInstructionProvenance::default()
                    && !other_accesses.contains(&inst.id)
                    && !multiple_defs.contains(&dst.virtual_register)
                    && inst
                        .operands
                        .iter()
                        .all(|op| op.fixed_view.is_none() && op.tied_to.is_none())
                {
                    let result = dst.virtual_register;
                    match loaded.entry((base.virtual_register, byte_offset)) {
                        std::collections::hash_map::Entry::Vacant(entry) => {
                            entry.insert((result, inst.id));
                            moved.push(inst.clone());
                            return false;
                        }
                        std::collections::hash_map::Entry::Occupied(entry) => {
                            let (previous, read) = *entry.get();
                            shared_reads.insert(inst.id, read);
                            *inst = selected_instruction_analyses::rewriting::instruction(
                                inst.id,
                                SelectedInstructionKind::PackedCopy128Reg,
                                row,
                                &[previous, result],
                            );
                            return true;
                        }
                    }
                }
                if matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
                    && !inst
                        .operands
                        .iter()
                        .any(|op| packed_input[op.virtual_register.0 as usize])
                {
                    return true;
                }
                if !matches!(
                    inst.kind,
                    SelectedInstructionKind::MaterializeI64 { .. }
                        | SelectedInstructionKind::PackedMaterializeZero
                        | SelectedInstructionKind::PackedFromGpr64ZeroExtend
                        | SelectedInstructionKind::PackedFromGpr64Pair
                ) || inst.provenance != SelectedInstructionProvenance::default()
                    || memory.binary_search(&inst.id).is_ok()
                    || !inst.implicit_defs.is_empty()
                    || !inst.implicit_uses.is_empty()
                    || !inst.clobbers.is_empty()
                    || inst.operands.iter().any(|op| {
                        op.fixed_view.is_some()
                            || multiple_defs.contains(&op.virtual_register)
                            || match op.access {
                                RegisterOperandAccess::Use => {
                                    !available[op.virtual_register.0 as usize]
                                }
                                RegisterOperandAccess::Def => false,
                                RegisterOperandAccess::UseDef => true,
                            }
                    })
                {
                    return true;
                }
                for op in &inst.operands {
                    if op.access == RegisterOperandAccess::Def {
                        available[op.virtual_register.0 as usize] = true;
                    }
                }
                moved.push(inst.clone());
                false
            });
        }
        function.blocks[preheader].instructions.extend(moved);
        if !shared_reads.is_empty() {
            for row in &mut function.memory_accesses {
                if let Some(&read) = shared_reads.get(&row.instruction) {
                    row.instruction = read;
                }
            }
        }
    }
}

/// Only entry pointers to shared, inline numeric arrays (including a packed
/// record wrapping one) establish immutable, dereferenceable storage. A shared
/// view descriptor, pointer field or interior-mutable cell provides no such proof.
fn immutable_inputs(
    function: &SelectedFunction,
    multiple: &HashSet<VirtualRegisterId>,
) -> HashMap<VirtualRegisterId, u32> {
    use terminal_psi::StructuralTypeShape;
    let mut result = HashMap::new();
    let Some(signature) = &function.structural else {
        return result;
    };
    let mut sizes = HashMap::new();
    for p in &signature.parameters {
        if p.semantic.access != terminal_psi::StructuralAccess::SharedBorrow {
            continue;
        }
        let Some(decl) = signature.structural_type(p.semantic.structural_type) else {
            continue;
        };
        let shape = match &decl.shape {
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::Packed,
                fields,
            } if let [f] = fields.as_slice()
                && f.storage.is_none()
                && f.inline_carrier.is_none() =>
            {
                f.field_type
                    .as_structural()
                    .and_then(|id| signature.structural_type(id))
                    .map(|t| &t.shape)
            }
            shape => Some(shape),
        };
        if let Some(StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(_),
        }) = shape
            && signature.structural_type(*element).is_some_and(|t| {
                matches!(
                    t.shape,
                    StructuralTypeShape::PrimitiveScalar(
                        ScalarType::Integer(_) | ScalarType::IeeeFloat(_)
                    )
                )
            })
            && p.target.shape.byte_size >= 16
        {
            sizes.insert(p.semantic.place, p.target.shape.byte_size);
        }
    }
    if sizes.is_empty() {
        return result;
    }
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralParameter { place, .. } = reg.origin
            && let Some(&size) = sizes.get(&place)
            && !multiple.contains(&reg.id)
        {
            result.insert(reg.id, size);
        }
    }
    let mut incoming = HashMap::new();
    if let Some(entry) = function.block(function.entry_block) {
        for inst in &entry.instructions {
            match (&inst.kind, inst.operands.as_slice()) {
                (
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Incoming { .. },
                        byte_offset: 0,
                    },
                    [dst],
                ) if let Some(VirtualRegisterOrigin::AbiTransport {
                    place,
                    byte_offset: 0,
                    ..
                }) = function
                    .virtual_register(dst.virtual_register)
                    .map(|r| r.origin)
                    && sizes.contains_key(&place)
                    && !multiple.contains(&dst.virtual_register) =>
                {
                    incoming.insert(dst.virtual_register, place);
                }
                (SelectedInstructionKind::Load64 { byte_offset: 0 }, [src, dst])
                    if let Some(place) = incoming.get(&src.virtual_register)
                        && matches!(function.virtual_register(dst.virtual_register).map(|r| r.origin), Some(VirtualRegisterOrigin::AbiTransport {place: p, byte_offset: 0,..}) if p == *place)
                        && !multiple.contains(&dst.virtual_register) =>
                {
                    result.insert(dst.virtual_register, sizes[place]);
                }
                (SelectedInstructionKind::CopyI64, [src, dst])
                    if let Some(&size) = result.get(&src.virtual_register)
                        && !multiple.contains(&dst.virtual_register) =>
                {
                    result.insert(dst.virtual_register, size);
                }
                _ => {}
            }
        }
    }
    result
}
