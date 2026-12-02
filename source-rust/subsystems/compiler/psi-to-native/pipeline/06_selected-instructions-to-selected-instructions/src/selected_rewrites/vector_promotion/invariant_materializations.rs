use super::*;

/// Promotion can synthesize a packed mask as two integer literals and a register
/// insert. Move the whole construction to a loop's unique entering edge. Keep
/// the construction inside loops containing calls, whose ABI may clobber every
/// full-width vector register.
pub(super) fn hoist(function: &mut SelectedFunction, cfg: &CfgInfo) {
    if !function.boundary_settlements.is_empty() {
        return;
    }
    let multiple_defs = collect_multi_def_vregs(function);
    let mut memory: Vec<_> = function
        .memory_accesses
        .iter()
        .map(|row| row.instruction)
        .collect();
    memory.sort_unstable();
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
        let mut available = vec![false; register_count];
        let mut moved = Vec::new();
        for &block in cfg.rpo.iter().filter(|&&b| member[b]) {
            function.blocks[block].instructions.retain(|inst| {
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
    }
}
