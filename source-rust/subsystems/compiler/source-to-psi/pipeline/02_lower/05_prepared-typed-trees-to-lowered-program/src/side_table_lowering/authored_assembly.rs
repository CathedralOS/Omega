// Support for `side_table_lowering`: lowers checked `asm machine` bodies
// (`StatementNode::AuthoredAssembly`), modeled registers, arithmetic flag
// materialization, and block contracts into `Statement::AssemblyGraph`.

use arena::Handle;
use language_core::inline_assembly::{
    AsmAuthorityRequirement, AsmCatalogEntry, AsmFenceKind, AsmInstructionShape,
    AsmMemoryTransferKind, AsmRegisterOperation, AsmRegisterView, AsmTargetApplicability,
    asm_catalog_entry, scratch_register,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, IntegerSign, IntegerType, IntegerValue,
    PlaceId, Proposition, ScalarTerm, ScalarType, ServiceReachId, ValueId,
};
use syntax_trees::expression::{BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator};
use syntax_trees::statement::{
    AssemblyOperands, AuthoredAssembly, AuthoredAssemblyBlock, TransitionTargetNode,
};
use terminal_check_tables::{Checked, Construct};

use super::bodies::BodyLowerer;
use crate::body::{
    AssemblyGraphBlock, AssemblyGraphExit, Expression, ExpressionKind, Policy, Statement, Strict,
    ValueType,
};
use crate::{SourceOrigin, Unserved, refuse, reject};

#[derive(Clone, Copy, PartialEq, Eq)]
enum FlagProducer {
    Subtract,
    Add,
    BitwiseAnd,
}

struct FlagSlots {
    flags: usize, // Materialized x86_64 RFLAGS arithmetic bits (CF/PF/AF/ZF/SF/OF, mask `0x8d5`).
    flags_mask: usize, // Bitmask of arithmetic flag bits currently defined (`0` until first producer, then `0x8d5`).
    flags_env: usize, // Raw `pushfq` environment snapshot before overlaying modeled arithmetic flags.
    flags_snapshot: usize, // Merged RFLAGS image written to the `pushfq` destination operand.
    sub_left: usize, // Saved left u32 operand for flag synthesis after the arithmetic result is bound.
    sub_right: usize, // Saved right u32 operand for flag synthesis.
}

pub(super) fn lower_authored_assembly(
    lowerer: &mut BodyLowerer<'_, '_>,
    authored_handle: Handle<AuthoredAssembly>,
    is_tail: bool,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let authored = lowerer
        .context
        .syntax
        .statements
        .authored_assembly(authored_handle)
        .clone();
    let asm_source = SourceOrigin::of(authored.source_span);

    let formal_count = lowerer.scope.slot_count();

    let mut scratch_slots: Vec<usize> = Vec::new();
    let mut hardware_registers: Vec<(usize, AsmRegisterView)> = Vec::new();
    let mut register_slots: Vec<(String, usize, AsmTargetApplicability, AsmRegisterView)> =
        Vec::new();

    // 1. Bind any explicit register initializers.
    for (reg_ident, reg_expr_handle) in &authored.registers {
        if reg_expr_handle.is_valid() {
            let reg_source = SourceOrigin::of(reg_ident.source_span());
            let reg_name = reg_ident.as_str(lowerer.context.syntax).to_owned();
            let Some((scratch_idx, target, _)) = scratch_register(&reg_name) else {
                return Err(reject(
                    lowerer.machine_id,
                    reg_source,
                    format!(
                        "assembly `registers` binding `{reg_name}` must name a modeled hardware register"
                    ),
                ));
            };
            let Some(view) = AsmRegisterView::from_scratch_slot(scratch_idx) else {
                return Err(reject(
                    lowerer.machine_id,
                    reg_source,
                    format!(
                        "assembly `registers` binding `{reg_name}` must name a modeled hardware register"
                    ),
                ));
            };
            if register_slots
                .iter()
                .any(|(existing, _, _, _)| existing == &reg_name)
            {
                return Err(reject(
                    lowerer.machine_id,
                    reg_source,
                    format!("assembly `registers` binds `{reg_name}` more than once"),
                ));
            }
            let reg_val = lowerer.lower_expression(*reg_expr_handle)?;
            if let Some(val_type) = reg_val.result {
                let slot = lowerer.scope.push_local(val_type, None, reg_name.clone());
                out.push(Statement::Bind {
                    slot,
                    value: reg_val,
                });
                scratch_slots.push(slot);
                hardware_registers.push((slot, view));
                register_slots.push((reg_name, slot, target, view));
            }
        }
    }

    // 2. Scan all expressions in the authored assembly for modeled hardware registers,
    //    flag producers/consumers, and flag snapshots/restores.
    let mut referenced_reg_names: Vec<String> = Vec::new();
    authored.visit_operands(lowerer.context.syntax, |expr_handle| {
        collect_scratch_register_names(
            lowerer.context.syntax,
            expr_handle,
            &mut referenced_reg_names,
        );
    });

    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"));
    let u32_ty = ValueType::plain(u32_scalar);
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
    let u64_ty = ValueType::plain(u64_scalar);
    let bool_ty = ValueType::plain(ScalarType::Boolean);

    for reg_name in referenced_reg_names {
        if register_slots
            .iter()
            .any(|(existing, _, _, _)| existing == &reg_name)
        {
            continue;
        }
        if let Some((scratch_idx, target, _)) = scratch_register(&reg_name)
            && let Some(view) = AsmRegisterView::from_scratch_slot(scratch_idx)
        {
            let slot = lowerer.scope.push_local(u32_ty, None, reg_name.clone());
            out.push(Statement::AssemblyRegister { slot });
            scratch_slots.push(slot);
            hardware_registers.push((slot, view));
            register_slots.push((reg_name, slot, target, view));
        }
    }

    for &(_, _, reg_target, _) in &register_slots {
        lowerer.assembly_target_requirement = lowerer
            .assembly_target_requirement
            .intersect(reg_target)
            .ok_or_else(|| {
                reject(
                    lowerer.machine_id,
                    asm_source,
                    "assembly registers require incompatible target architectures",
                )
            })?;
    }

    let mut has_flag_producer = false;
    let mut has_zero_branch = false;
    let mut has_flags_snapshot = false;
    let mut has_flags_restore = false;
    let mut has_block_clauses = !authored.requires.is_empty() || !authored.ensures.is_empty();
    for block in &authored.blocks {
        if !block.requires.is_empty() || !block.ensures.is_empty() {
            has_block_clauses = true;
        }
        for instr in &block.instructions {
            let spelling = instr.mnemonic.as_str(lowerer.context.syntax);
            if let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(spelling) {
                match contract.shape {
                    AsmInstructionShape::Add
                    | AsmInstructionShape::Subtract
                    | AsmInstructionShape::SubtractThreeOperand
                    | AsmInstructionShape::Compare
                    | AsmInstructionShape::Test => has_flag_producer = true,
                    AsmInstructionShape::JumpZeroFlag { .. } => has_zero_branch = true,
                    AsmInstructionShape::FlagsSnapshot => has_flags_snapshot = true,
                    AsmInstructionShape::FlagsRestore => has_flags_restore = true,
                    _ => {}
                }
            }
        }
    }

    let zf_slot = if has_flag_producer || has_zero_branch {
        let slot = lowerer.scope.push_local(bool_ty, None, "zf".to_owned());
        out.push(Statement::AssemblyRegister { slot });
        scratch_slots.push(slot);
        Some(slot)
    } else {
        None
    };

    let materialize_flags = has_flags_snapshot
        && !has_flags_restore
        && (has_flag_producer || has_block_clauses || has_zero_branch);
    let flag_slots = if materialize_flags {
        let flags = lowerer
            .scope
            .push_local(u64_ty, None, "asm#flags".to_owned());
        let flags_mask = lowerer
            .scope
            .push_local(u64_ty, None, "asm#flags_mask".to_owned());
        let flags_env = lowerer
            .scope
            .push_local(u64_ty, None, "asm#flags_environment".to_owned());
        let flags_snapshot =
            lowerer
                .scope
                .push_local(u64_ty, None, "asm#flags_snapshot".to_owned());
        let sub_left = lowerer
            .scope
            .push_local(u32_ty, None, "asm#sub_left".to_owned());
        let sub_right = lowerer
            .scope
            .push_local(u32_ty, None, "asm#sub_right".to_owned());
        for slot in [
            flags,
            flags_mask,
            flags_env,
            flags_snapshot,
            sub_left,
            sub_right,
        ] {
            out.push(Statement::AssemblyRegister { slot });
            scratch_slots.push(slot);
        }
        Some(FlagSlots {
            flags,
            flags_mask,
            flags_env,
            flags_snapshot,
            sub_left,
            sub_right,
        })
    } else {
        None
    };

    // 3. Build clause slot tables for `block.requires` and `block.ensures`.
    //    `scalar_clause_slots` maps `ValueId(k + 1)` -> slot index.
    //    `structural_clause_slots` maps `PlaceId(k + 1)` -> slot index (borrowed/record formals).
    let mut scalar_clause_slots: Vec<usize> = Vec::new();
    let mut scalar_clause_names: Vec<(String, ValueId, ScalarType)> = Vec::new();
    let mut structural_clause_slots: Vec<usize> = Vec::new();
    let mut structural_clause_names: Vec<(String, PlaceId, ValueType)> = Vec::new();

    for slot in 0..formal_count {
        let Some(val_ty) = lowerer.scope.slot_type(slot) else {
            continue;
        };
        let Some(name) = lowerer.scope.name_for_slot(slot).map(str::to_owned) else {
            continue;
        };
        if lowerer.scope.is_borrowed(slot) || matches!(val_ty, ValueType::Record(..)) {
            structural_clause_slots.push(slot);
            let place_id = PlaceId::new(structural_clause_slots.len() as u64).expect("place id");
            structural_clause_names.push((name, place_id, val_ty));
        } else if let Some(scalar_ty) = val_ty.scalar() {
            scalar_clause_slots.push(slot);
            let value_id = ValueId::new(scalar_clause_slots.len() as u64).expect("value id");
            scalar_clause_names.push((name, value_id, scalar_ty));
        }
    }
    for (reg_name, slot, _, _) in &register_slots {
        scalar_clause_slots.push(*slot);
        let value_id = ValueId::new(scalar_clause_slots.len() as u64).expect("value id");
        scalar_clause_names.push((reg_name.clone(), value_id, u32_scalar));
    }

    let clause_env = AssemblyClauseEnv {
        scalar_names: &scalar_clause_names,
        structural_names: &structural_clause_names,
    };

    // 4. Lower each AuthoredAssemblyBlock.
    let raw_labels: Vec<String> = authored
        .blocks
        .iter()
        .enumerate()
        .map(|(idx, block)| {
            block
                .label
                .as_ref()
                .map(|ident| ident.as_str(lowerer.context.syntax).to_owned())
                .unwrap_or_else(|| format!("asm_{idx}"))
        })
        .collect();

    let mut lowered_blocks: Vec<AssemblyGraphBlock> = Vec::with_capacity(authored.blocks.len() + 2);
    // Track any deferred trampoline jumps `(block_index_in_lowered, fallthrough_raw_target)`
    // where a `ZeroFlag` branch is followed by `transition -> non_adjacent_label`.
    let mut block_raw_to_lowered: Vec<usize> = Vec::with_capacity(authored.blocks.len());
    let mut raw_exits: Vec<PendingExit> = Vec::with_capacity(authored.blocks.len());

    for (block_index, block) in authored.blocks.iter().enumerate() {
        let block_source = block
            .label
            .as_ref()
            .map(|ident| SourceOrigin::of(ident.source_span()))
            .unwrap_or(asm_source);

        let mut requires = Vec::new();
        if block_index == 0 {
            for &req_handle in &authored.requires {
                requires.push(lower_asm_proposition(
                    lowerer,
                    &clause_env,
                    req_handle,
                    block_source,
                )?);
            }
        }
        for &req_handle in &block.requires {
            requires.push(lower_asm_proposition(
                lowerer,
                &clause_env,
                req_handle,
                block_source,
            )?);
        }

        let mut ensures = Vec::new();
        for &ens_handle in &block.ensures {
            ensures.push(lower_asm_proposition(
                lowerer,
                &clause_env,
                ens_handle,
                block_source,
            )?);
        }

        let ranking = if let Some(rank_handle) = block.ranking {
            let Some(reg_name) = bare_identifier(lowerer.context.syntax, rank_handle) else {
                return Err(reject(
                    lowerer.machine_id,
                    block_source,
                    "assembly block `terminates by` must name a modeled register",
                ));
            };
            let Some((_, slot, _, _)) = register_slots
                .iter()
                .find(|(name, _, _, _)| name == reg_name)
            else {
                return Err(reject(
                    lowerer.machine_id,
                    block_source,
                    "assembly block `terminates by` names an unmodeled register",
                ));
            };
            Some(*slot)
        } else {
            None
        };

        let mut block_stmts: Vec<Statement> = Vec::new();
        if block_index == 0
            && let Some(ref fs) = flag_slots
        {
            block_stmts.push(Statement::Bind {
                slot: fs.flags,
                value: u64_literal(0, block_source),
            });
            block_stmts.push(Statement::Bind {
                slot: fs.flags_mask,
                value: u64_literal(0, block_source),
            });
        }

        let mut pending_exit = PendingExit::Fallthrough;
        lower_block_instructions(
            lowerer,
            block,
            &raw_labels,
            &register_slots,
            zf_slot,
            flag_slots.as_ref(),
            &mut block_stmts,
            &mut pending_exit,
        )?;

        if let Some(ref adj) = block.adjacent {
            let adj_name = adj.as_str(lowerer.context.syntax);
            if let Some(target_idx) = raw_labels.iter().position(|label| label == adj_name) {
                match pending_exit {
                    PendingExit::Fallthrough => {
                        pending_exit = PendingExit::JumpRaw(target_idx);
                    }
                    PendingExit::ZeroFlagRaw {
                        zf_slot,
                        target_raw,
                        when_set,
                    } => {
                        pending_exit = PendingExit::ZeroFlagWithFallthrough {
                            zf_slot,
                            target_raw,
                            when_set,
                            fallthrough_raw: target_idx,
                        };
                    }
                    _ => {}
                }
            } else {
                return Err(reject(
                    lowerer.machine_id,
                    block_source,
                    format!(
                        "assembly transition requires an adjacent visible block; unknown block `{adj_name}`"
                    ),
                ));
            }
        }

        let lowered_idx = lowered_blocks.len();
        block_raw_to_lowered.push(lowered_idx);
        raw_exits.push(pending_exit);

        lowered_blocks.push(AssemblyGraphBlock {
            label: raw_labels[block_index].clone(),
            requires,
            ranking,
            statements: block_stmts,
            ensures,
            exit: AssemblyGraphExit::Fallthrough,
            source: block_source,
        });

        // If a ZeroFlag branch had an explicit fallthrough transition to a non-next raw block,
        // insert a trampoline block immediately after so ZeroFlag's fallthrough edge reaches it.
        if let PendingExit::ZeroFlagWithFallthrough {
            fallthrough_raw, ..
        } = pending_exit
            && fallthrough_raw != block_index + 1
        {
            lowered_blocks.push(AssemblyGraphBlock {
                label: format!("__asm_fallthrough_{block_index}"),
                requires: Vec::new(),
                ranking: None,
                statements: Vec::new(),
                ensures: Vec::new(),
                exit: AssemblyGraphExit::Fallthrough,
                source: block_source,
            });
        }
    }

    // 5. Patch final exit target indices using `block_raw_to_lowered`.
    for (raw_idx, pending_exit) in raw_exits.into_iter().enumerate() {
        let lowered_idx = block_raw_to_lowered[raw_idx];
        match pending_exit {
            PendingExit::Fallthrough => {
                lowered_blocks[lowered_idx].exit = AssemblyGraphExit::Fallthrough;
            }
            PendingExit::Return => {
                lowered_blocks[lowered_idx].exit = AssemblyGraphExit::Return;
            }
            PendingExit::PrivilegeExit => {
                lowered_blocks[lowered_idx].exit = AssemblyGraphExit::PrivilegeExit;
            }
            PendingExit::JumpRaw(target_raw) => {
                lowered_blocks[lowered_idx].exit =
                    AssemblyGraphExit::Jump(block_raw_to_lowered[target_raw]);
            }
            PendingExit::ZeroFlagRaw { .. } => {
                return Err(reject(
                    lowerer.machine_id,
                    lowered_blocks[lowered_idx].source,
                    "a conditional branch requires a complete explicit terminator followed by `transition -> next;`",
                ));
            }
            PendingExit::ZeroFlagWithFallthrough {
                zf_slot,
                target_raw,
                when_set,
                fallthrough_raw,
            } => {
                lowered_blocks[lowered_idx].exit = AssemblyGraphExit::ZeroFlag {
                    zf_slot,
                    target: block_raw_to_lowered[target_raw],
                    when_set,
                };
                if fallthrough_raw != raw_idx + 1 {
                    lowered_blocks[lowered_idx + 1].exit =
                        AssemblyGraphExit::Jump(block_raw_to_lowered[fallthrough_raw]);
                }
            }
        }
    }

    // Only a bare system return consumes the hardware arrival registers.
    // A full-context exit explicitly supplies its register frame and may be
    // called as a normal helper, just like a full-context interrupt return.
    let hardware_entry = if is_tail
        && out.is_empty()
        && lowered_blocks.iter().any(|block| {
            block.statements.iter().any(|statement| {
                matches!(
                    statement,
                    Statement::PrivilegeExit {
                        kind: language_core::inline_assembly::AsmPrivilegeExitKind::SystemReturn,
                        ..
                    }
                )
            })
        }) {
        let syscall_parameters = formal_count == 0
            || (formal_count == 3 && (0..formal_count).all(|slot| {
                !lowerer.scope.is_borrowed(slot)
                    && matches!(
                        lowerer.scope.slot_type(slot).and_then(|value| value.scalar()),
                        Some(ScalarType::Integer(integer)) if !integer.is_address()
                            && integer.sign() == IntegerSign::Unsigned && integer.bits() == Some(64)
                    )
            }));
        if !syscall_parameters
            || lowerer.result_type.is_some()
            || lowered_blocks.iter().any(|block| {
                matches!(block.exit, AssemblyGraphExit::Return | AssemblyGraphExit::Fallthrough)
                || block.statements.iter().any(|statement| matches!(
                    statement, Statement::PrivilegeExit { kind, .. } if kind.is_interrupt_return()
                ))
            })
        {
            return Err(reject(
                lowerer.machine_id,
                asm_source,
                "SYSCALL hardware entry requires zero or three u64 parameters, a unit result and only system returns",
            ));
        }
        Some(language_core::inline_assembly::AssemblyHardwareEntry::Syscall)
    } else {
        None
    };
    out.push(Statement::AssemblyGraph {
        hardware_entry,
        scratch_slots,
        hardware_registers,
        scalar_clause_slots,
        structural_clause_slots,
        result_type: if is_tail { lowerer.result_type } else { None },
        blocks: lowered_blocks,
        source: asm_source,
    });
    Ok(())
}

#[derive(Clone, Copy)]
enum PendingExit {
    Fallthrough,
    Return,
    PrivilegeExit,
    JumpRaw(usize), // Index into `authored.blocks`, patched via `block_raw_to_lowered`.
    ZeroFlagRaw {
        zf_slot: usize,
        target_raw: usize, // Taken-branch raw block index; falls through to `block_index + 1`.
        when_set: bool,
    },
    ZeroFlagWithFallthrough {
        zf_slot: usize,
        target_raw: usize,
        when_set: bool,
        fallthrough_raw: usize, // Explicit non-adjacent fallthrough; gets a trampoline block when `!= block_index + 1`.
    },
}

fn lower_block_instructions(
    lowerer: &mut BodyLowerer<'_, '_>,
    block: &AuthoredAssemblyBlock,
    raw_labels: &[String],
    register_slots: &[(String, usize, AsmTargetApplicability, AsmRegisterView)],
    zf_slot: Option<usize>,
    flag_slots: Option<&FlagSlots>,
    out: &mut Vec<Statement>,
    pending_exit: &mut PendingExit,
) -> Checked<()> {
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"));
    let u8_ty = ValueType::plain(u8_scalar);
    let u16_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).expect("u16"));
    let u16_ty = ValueType::plain(u16_scalar);
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"));
    let u32_ty = ValueType::plain(u32_scalar);
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
    let u64_ty = ValueType::plain(u64_scalar);
    let bool_ty = ValueType::plain(ScalarType::Boolean);

    for instr in &block.instructions {
        let instr_source = SourceOrigin::of(instr.source_span);
        let mnemonic = instr.mnemonic.as_str(lowerer.context.syntax).to_owned();

        // Handle `transition -> label;` directly.
        if let AssemblyOperands::Transition(target_handle) = instr.operands {
            let target_node = lowerer
                .context
                .syntax
                .statements
                .transition_target(target_handle)
                .clone();
            let target_label = match target_node {
                TransitionTargetNode::Named(expr) | TransitionTargetNode::Value(expr) => {
                    bare_identifier(lowerer.context.syntax, expr).map(str::to_owned)
                }
                TransitionTargetNode::Terminal => None,
            };
            let Some(label_name) = target_label else {
                return Err(reject(
                    lowerer.machine_id,
                    instr_source,
                    "assembly transition requires a target block label",
                ));
            };
            let Some(target_raw) = raw_labels.iter().position(|label| label == &label_name) else {
                return Err(reject(
                    lowerer.machine_id,
                    instr_source,
                    format!("assembly transition names unknown block `{label_name}`"),
                ));
            };
            *pending_exit = match *pending_exit {
                PendingExit::ZeroFlagRaw {
                    zf_slot,
                    target_raw: branch_target,
                    when_set,
                } => PendingExit::ZeroFlagWithFallthrough {
                    zf_slot,
                    target_raw: branch_target,
                    when_set,
                    fallthrough_raw: target_raw,
                },
                _ => PendingExit::JumpRaw(target_raw),
            };
            continue;
        }

        let AssemblyOperands::Expressions(ref operand_handles) = instr.operands else {
            unreachable!();
        };

        let Some(AsmCatalogEntry::Contract(mut contract)) = asm_catalog_entry(&mnemonic) else {
            return Err(refuse(
                lowerer.machine_id,
                Construct::Machine,
                Unserved::Statement(
                    "unsupported authored assembly mnemonic in side-table lowering",
                ),
            ));
        };

        // Fail closed on bracketed `[...]` addressing operands anywhere.
        for &op_handle in operand_handles.iter() {
            if matches!(
                lowerer.context.syntax.expressions.expression(op_handle),
                ExpressionNode::ArrayLiteral(_)
            ) {
                return Err(reject(
                    lowerer.machine_id,
                    instr_source,
                    format!(
                        "asm instruction `{mnemonic}` operand uses bracketed `[...]` memory addressing"
                    ),
                ));
            }
        }

        match contract.shape {
            AsmInstructionShape::CheckedReturn => {
                if !operand_handles.is_empty() {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `ret` takes no operands",
                    ));
                }
                *pending_exit = PendingExit::Return;
            }
            AsmInstructionShape::JumpState => {
                let [target_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly jump requires a single target label",
                    ));
                };
                let Some(label_name) = bare_identifier(lowerer.context.syntax, *target_handle)
                else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly jump requires a target block label",
                    ));
                };
                let Some(target_raw) = raw_labels.iter().position(|label| label == label_name)
                else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly jump names unknown block `{label_name}`"),
                    ));
                };
                *pending_exit = PendingExit::JumpRaw(target_raw);
            }
            AsmInstructionShape::JumpZeroFlag { when_set } => {
                let [target_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly zero-flag branch requires a single target label",
                    ));
                };
                let Some(label_name) = bare_identifier(lowerer.context.syntax, *target_handle)
                else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly zero-flag branch requires a target block label",
                    ));
                };
                let Some(target_raw) = raw_labels.iter().position(|label| label == label_name)
                else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly branch names unknown block `{label_name}`"),
                    ));
                };
                let zf = zf_slot.expect("zf slot allocated when JumpZeroFlag is present");
                *pending_exit = PendingExit::ZeroFlagRaw {
                    zf_slot: zf,
                    target_raw,
                    when_set,
                };
            }
            AsmInstructionShape::RegisterMove => {
                let [dst_handle, src_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires two operands"),
                    ));
                };
                check_no_zf_write(lowerer, *dst_handle, instr_source)?;
                check_operand_targets(
                    lowerer,
                    &mut contract.target,
                    &[*dst_handle, *src_handle],
                    instr_source,
                )?;
                let dst_expr = lowerer.lower_expression(*dst_handle)?;
                let mut src_expr = lowerer.lower_expression(*src_handle)?;
                if let Some(dest_ty) = dst_expr.result
                    && src_expr.result != Some(dest_ty)
                {
                    lowerer.coerce_literal_expression(*src_handle, &mut src_expr, dest_ty);
                }
                emit_assignment(lowerer, dst_expr, src_expr, instr_source, out);
            }
            AsmInstructionShape::MemoryTransfer(kind) => {
                let [first, second] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires two operands"),
                    ));
                };
                let (dst_handle, src_handle) = match kind {
                    AsmMemoryTransferKind::Load => (*first, *second),
                    AsmMemoryTransferKind::Store => (*second, *first),
                };
                check_no_zf_write(lowerer, dst_handle, instr_source)?;
                let dst_expr = lowerer.lower_expression(dst_handle)?;
                let mut src_expr = lowerer.lower_expression(src_handle)?;
                if let Some(dest_ty) = dst_expr.result
                    && src_expr.result != Some(dest_ty)
                {
                    lowerer.coerce_literal_expression(src_handle, &mut src_expr, dest_ty);
                }
                emit_assignment(lowerer, dst_expr, src_expr, instr_source, out);
            }
            AsmInstructionShape::Add
            | AsmInstructionShape::Subtract
            | AsmInstructionShape::SubtractThreeOperand
            | AsmInstructionShape::Compare
            | AsmInstructionShape::Test => {
                let three_operand = contract.shape == AsmInstructionShape::SubtractThreeOperand;
                let (dst_handle, left_handle, right_handle) = if three_operand {
                    let [dst, left, right] = operand_handles.as_ref() else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("assembly `{mnemonic}` requires three operands"),
                        ));
                    };
                    (*dst, *left, *right)
                } else {
                    let [dst, right] = operand_handles.as_ref() else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("assembly `{mnemonic}` requires two operands"),
                        ));
                    };
                    (*dst, *dst, *right)
                };
                check_no_zf_write(lowerer, dst_handle, instr_source)?;
                let dst_reg =
                    validate_modeled_register(lowerer, dst_handle, &mnemonic, instr_source)?;
                let left_reg = if three_operand {
                    let lr =
                        validate_modeled_register(lowerer, left_handle, &mnemonic, instr_source)?;
                    if lr != dst_reg {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("{mnemonic} requires a modeled 32-bit register left input"),
                        ));
                    }
                    lr
                } else {
                    dst_reg
                };
                check_operand_targets(
                    lowerer,
                    &mut contract.target,
                    &[dst_handle, left_handle, right_handle],
                    instr_source,
                )?;
                validate_arithmetic_source(
                    lowerer,
                    right_handle,
                    left_reg,
                    &mnemonic,
                    instr_source,
                )?;

                let left_expr = lowerer.lower_expression(left_handle)?;
                let mut right_expr = lowerer.lower_expression(right_handle)?;
                if right_expr.result != Some(u32_ty) {
                    lowerer.coerce_literal_expression(right_handle, &mut right_expr, u32_ty);
                }

                let producer = match contract.shape {
                    AsmInstructionShape::Subtract
                    | AsmInstructionShape::SubtractThreeOperand
                    | AsmInstructionShape::Compare => FlagProducer::Subtract,
                    AsmInstructionShape::Add => FlagProducer::Add,
                    AsmInstructionShape::Test => FlagProducer::BitwiseAnd,
                    _ => unreachable!(),
                };

                if let Some(fs) = flag_slots {
                    out.push(Statement::Bind {
                        slot: fs.sub_left,
                        value: left_expr.clone(),
                    });
                    out.push(Statement::Bind {
                        slot: fs.sub_right,
                        value: right_expr.clone(),
                    });
                }

                let result_expr = match producer {
                    FlagProducer::Subtract => strict_bin(
                        Strict::Subtract,
                        Some(Policy::Wrapping),
                        left_expr,
                        right_expr,
                        u32_ty,
                        instr_source,
                    ),
                    FlagProducer::Add => strict_bin(
                        Strict::Add,
                        Some(Policy::Wrapping),
                        left_expr,
                        right_expr,
                        u32_ty,
                        instr_source,
                    ),
                    FlagProducer::BitwiseAnd => match (&left_expr.kind, &right_expr.kind) {
                        (ExpressionKind::Slot(left_slot), ExpressionKind::Slot(right_slot))
                            if left_slot == right_slot =>
                        {
                            left_expr
                        }
                        _ => strict_bin(
                            Strict::BitwiseAnd,
                            None,
                            left_expr,
                            right_expr,
                            u32_ty,
                            instr_source,
                        ),
                    },
                };

                let result_slot = if matches!(
                    contract.shape,
                    AsmInstructionShape::Compare | AsmInstructionShape::Test
                ) {
                    let cmp_slot =
                        lowerer
                            .scope
                            .push_local(u32_ty, None, format!("__asm_cmp_{}", out.len()));
                    out.push(Statement::Bind {
                        slot: cmp_slot,
                        value: result_expr,
                    });
                    cmp_slot
                } else {
                    let dst_expr = lowerer.lower_expression(dst_handle)?;
                    let ExpressionKind::Slot(dst_slot) = dst_expr.kind else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("{mnemonic} requires a modeled register destination"),
                        ));
                    };
                    out.push(Statement::Bind {
                        slot: dst_slot,
                        value: result_expr,
                    });
                    dst_slot
                };

                if let Some(zf) = zf_slot {
                    let zero_cmp = strict_bin(
                        Strict::Equal,
                        None,
                        slot_expr(result_slot, u32_ty, instr_source),
                        u32_literal(0, instr_source),
                        bool_ty,
                        instr_source,
                    );
                    out.push(Statement::Bind {
                        slot: zf,
                        value: zero_cmp,
                    });
                }

                if let Some(fs) = flag_slots {
                    emit_arithmetic_flags(
                        fs,
                        result_slot,
                        producer,
                        u32_ty,
                        u64_ty,
                        instr_source,
                        out,
                    );
                }
            }
            AsmInstructionShape::MemoryFence(kind) => {
                let effective_kind = if kind.target() == AsmTargetApplicability::Aarch64 {
                    let [opt_handle] = operand_handles.as_ref() else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "dmb requires an explicit supported full-system option: ld, st, or sy",
                        ));
                    };
                    let Some(opt_str) = bare_identifier(lowerer.context.syntax, *opt_handle) else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "dmb requires an explicit supported full-system option: ld, st, or sy",
                        ));
                    };
                    AsmFenceKind::from_aarch64_option(opt_str).ok_or_else(|| {
                        reject(
                            lowerer.machine_id,
                            instr_source,
                            "dmb requires an explicit supported full-system option: ld, st, or sy",
                        )
                    })?
                } else {
                    if !operand_handles.is_empty() {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("assembly `{mnemonic}` takes no operands"),
                        ));
                    }
                    kind
                };
                let Some(operation) =
                    AsmRegisterOperation::from_intrinsic_name(effective_kind.intrinsic_name())
                else {
                    return Err(refuse(
                        lowerer.machine_id,
                        Construct::Machine,
                        Unserved::Statement("unknown memory fence register operation"),
                    ));
                };
                out.push(Statement::RegisterAccess {
                    operation,
                    inputs: Vec::new(),
                    entry_target: None,
                    source_service: None,
                    service: None,
                    source: instr_source,
                });
            }
            AsmInstructionShape::SchedulingHint(_) => {
                if !operand_handles.is_empty() {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` takes no operands"),
                    ));
                }
            }
            AsmInstructionShape::TimeStampCounterRead => {
                let [dst_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `rdtsc` requires a single destination operand",
                    ));
                };
                let Some(operation) = AsmRegisterOperation::from_intrinsic_name("asm#rdtsc") else {
                    return Err(refuse(
                        lowerer.machine_id,
                        Construct::Machine,
                        Unserved::Statement("missing asm#rdtsc register operation"),
                    ));
                };
                let raw_tsc = Expression {
                    call_context: None,
                    kind: ExpressionKind::RegisterAccess {
                        operation,
                        inputs: Vec::new(),
                        source_service: None,
                        service: None,
                    },
                    result: Some(u64_ty),
                    source: instr_source,
                };
                let dst_expr = lowerer.lower_expression(*dst_handle)?;
                emit_assignment(lowerer, dst_expr, raw_tsc, instr_source, out);
            }
            AsmInstructionShape::FlagsSnapshot => {
                let [dst_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `pushfq` requires a single destination operand",
                    ));
                };
                let Some(operation) = AsmRegisterOperation::from_intrinsic_name("asm#pushfq")
                else {
                    return Err(refuse(
                        lowerer.machine_id,
                        Construct::Machine,
                        Unserved::Statement("missing asm#pushfq register operation"),
                    ));
                };
                let raw_env = Expression {
                    call_context: None,
                    kind: ExpressionKind::RegisterAccess {
                        operation,
                        inputs: Vec::new(),
                        source_service: None,
                        service: None,
                    },
                    result: Some(u64_ty),
                    source: instr_source,
                };
                let dst_expr = lowerer.lower_expression(*dst_handle)?;
                if let Some(fs) = flag_slots {
                    out.push(Statement::Bind {
                        slot: fs.flags_env,
                        value: raw_env,
                    });
                    let inv_mask = strict_bin(
                        Strict::BitwiseXor,
                        None,
                        u64_literal(u64::MAX, instr_source),
                        slot_expr(fs.flags_mask, u64_ty, instr_source),
                        u64_ty,
                        instr_source,
                    );
                    let persistent = strict_bin(
                        Strict::BitwiseAnd,
                        None,
                        slot_expr(fs.flags_env, u64_ty, instr_source),
                        inv_mask,
                        u64_ty,
                        instr_source,
                    );
                    let image = strict_bin(
                        Strict::BitwiseOr,
                        None,
                        persistent,
                        slot_expr(fs.flags, u64_ty, instr_source),
                        u64_ty,
                        instr_source,
                    );
                    out.push(Statement::Bind {
                        slot: fs.flags_snapshot,
                        value: image,
                    });
                    let updated_flags = strict_bin(
                        Strict::BitwiseAnd,
                        None,
                        slot_expr(fs.flags_snapshot, u64_ty, instr_source),
                        u64_literal(0x8d5, instr_source),
                        u64_ty,
                        instr_source,
                    );
                    out.push(Statement::Bind {
                        slot: fs.flags,
                        value: updated_flags,
                    });
                    out.push(Statement::Bind {
                        slot: fs.flags_mask,
                        value: u64_literal(0x8d5, instr_source),
                    });
                    emit_assignment(
                        lowerer,
                        dst_expr,
                        slot_expr(fs.flags_snapshot, u64_ty, instr_source),
                        instr_source,
                        out,
                    );
                } else {
                    emit_assignment(lowerer, dst_expr, raw_env, instr_source, out);
                }
            }
            AsmInstructionShape::FlagsRestore => {
                let [src_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `popfq` requires a single saved-flags place operand",
                    ));
                };
                let is_place = matches!(
                    lowerer.context.syntax.expressions.expression(*src_handle),
                    ExpressionNode::Name {
                        application: None,
                        ..
                    } | ExpressionNode::Member(_)
                        | ExpressionNode::Indexed(_)
                ) || matches!(
                    lowerer.context.syntax.expressions.expression(*src_handle),
                    ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference
                );
                if !is_place {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "asm instruction `popfq` requires a saved-flags `u64` place, not a literal or computed value",
                    ));
                }
                let src_expr = lowerer.lower_expression(*src_handle)?;
                if src_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `popfq` operand must have type `u64`",
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let Some(operation) = AsmRegisterOperation::from_intrinsic_name("asm#popfq") else {
                    return Err(refuse(
                        lowerer.machine_id,
                        Construct::Machine,
                        Unserved::Statement("missing asm#popfq register operation"),
                    ));
                };
                out.push(Statement::RegisterAccess {
                    operation,
                    inputs: vec![src_expr],
                    entry_target: None,
                    source_service,
                    service,
                    source: instr_source,
                });
            }
            AsmInstructionShape::FxState(operation) => {
                use language_core::ReferenceAccess;
                let [handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("{mnemonic} requires one buffer loan"),
                    ));
                };
                let expression = lowerer.lower_expression(*handle)?;
                let ExpressionKind::Borrow {
                    place,
                    access,
                    window: None,
                    home: None,
                } = expression.kind
                else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("{mnemonic} requires a borrowed [u8; 512] place"),
                    ));
                };
                let valid_access = if operation.writes_operand() {
                    matches!(
                        access,
                        ReferenceAccess::Mutable | ReferenceAccess::WriteOnly
                    )
                } else {
                    access == ReferenceAccess::Shared
                };
                if !valid_access || !assembly_array_matches(lowerer, &place, 512, 8) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!(
                            "{mnemonic} requires {} [u8; 512]",
                            if operation.writes_operand() {
                                "a writable"
                            } else {
                                "a shared"
                            }
                        ),
                    ));
                }
                out.push(Statement::FxState {
                    operation,
                    operand: *place,
                    access,
                    source: instr_source,
                });
            }
            AsmInstructionShape::PackedInteger(primitive) => {
                let expected_operands = 1 + primitive.inputs() + primitive.immediates();
                if operand_handles.len() != expected_operands {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!(
                            "packed assembly instruction `{}` expects {} operand(s), got {}",
                            primitive.mnemonic(),
                            expected_operands,
                            operand_handles.len()
                        ),
                    ));
                }
                let dst_expr = lowerer.lower_expression(operand_handles[0])?;
                let mut operands = Vec::with_capacity(primitive.inputs());
                for &input_handle in &operand_handles[1..1 + primitive.inputs()] {
                    let input_expr = lowerer.lower_expression(input_handle)?;
                    let borrowed_input = if matches!(input_expr.kind, ExpressionKind::Borrow { .. })
                    {
                        input_expr
                    } else {
                        let input_result = input_expr.result;
                        Expression {
                            call_context: None,
                            kind: ExpressionKind::Borrow {
                                access: language_core::ReferenceAccess::Shared,
                                place: Box::new(input_expr),
                                window: None,
                                home: None,
                            },
                            result: input_result,
                            source: instr_source,
                        }
                    };
                    operands.push(borrowed_input);
                }
                let mut indices = Vec::with_capacity(primitive.immediates());
                let max_imm = crate::read::Program::packed_integer_immediate_limit(primitive);
                for &imm_handle in &operand_handles[1 + primitive.inputs()..] {
                    let imm_expr = lowerer.lower_expression(imm_handle)?;
                    let imm_value = match imm_expr.kind {
                        ExpressionKind::Integer(IntegerValue::Unsigned(value)) => value,
                        ExpressionKind::Integer(IntegerValue::Signed(value)) if value >= 0 => {
                            value as u128
                        }
                        _ => {
                            return Err(reject(
                                lowerer.machine_id,
                                instr_source,
                                "packed operation immediate must be a concrete non-negative constant",
                            ));
                        }
                    };
                    let index = u8::try_from(imm_value)
                        .ok()
                        .filter(|&index| u16::from(index) < max_imm)
                        .ok_or_else(|| {
                            reject(
                                lowerer.machine_id,
                                instr_source,
                                format!(
                                    "packed operation immediate out of range: {imm_value} must be < {max_imm}"
                                ),
                            )
                        })?;
                    indices.push(index);
                }
                let operation = crate::read::Program::lower_packed_integer_operation(
                    lowerer.machine_id,
                    instr_source,
                    primitive,
                    &indices,
                )?;
                let obligations = lowerer.context.target.packed_obligations(primitive);
                let packed_expr = Expression {
                    call_context: None,
                    kind: ExpressionKind::PackedInteger {
                        obligations,
                        operation,
                        operands,
                    },
                    result: dst_expr.result,
                    source: instr_source,
                };
                emit_assignment(lowerer, dst_expr, packed_expr, instr_source, out);
            }
            AsmInstructionShape::PortOut
            | AsmInstructionShape::PortOut16
            | AsmInstructionShape::PortOut32 => {
                let (operation, val_scalar, val_ty, val_name) = match contract.shape {
                    AsmInstructionShape::PortOut => {
                        (AsmRegisterOperation::PortWrite, u8_scalar, u8_ty, "u8")
                    }
                    AsmInstructionShape::PortOut16 => {
                        (AsmRegisterOperation::PortWrite16, u16_scalar, u16_ty, "u16")
                    }
                    AsmInstructionShape::PortOut32 => {
                        (AsmRegisterOperation::PortWrite32, u32_scalar, u32_ty, "u32")
                    }
                    _ => unreachable!(),
                };
                let [port_handle, val_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires port and value operands"),
                    ));
                };
                let mut port_expr = lowerer.lower_expression(*port_handle)?;
                if port_expr.result.and_then(ValueType::scalar) != Some(u16_scalar)
                    && is_untyped_integer_literal(lowerer.context.syntax, *port_handle)
                {
                    lowerer.coerce_literal_expression(*port_handle, &mut port_expr, u16_ty);
                }
                if port_expr.result.and_then(ValueType::scalar) != Some(u16_scalar) {
                    return Err(reject_scalar_width(
                        lowerer.machine_id,
                        instr_source,
                        port_expr.result.and_then(ValueType::scalar),
                        "u16",
                    ));
                }
                let mut val_expr = lowerer.lower_expression(*val_handle)?;
                if val_expr.result.and_then(ValueType::scalar) != Some(val_scalar)
                    && is_untyped_integer_literal(lowerer.context.syntax, *val_handle)
                {
                    lowerer.coerce_literal_expression(*val_handle, &mut val_expr, val_ty);
                }
                if val_expr.result.and_then(ValueType::scalar) != Some(val_scalar) {
                    return Err(reject_scalar_width(
                        lowerer.machine_id,
                        instr_source,
                        val_expr.result.and_then(ValueType::scalar),
                        val_name,
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                out.push(Statement::RegisterAccess {
                    operation,
                    inputs: vec![port_expr, val_expr],
                    entry_target: None,
                    source_service,
                    service,
                    source: instr_source,
                });
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::PortIn
            | AsmInstructionShape::PortIn16
            | AsmInstructionShape::PortIn32 => {
                let (operation, dst_scalar, dst_ty, dst_name) = match contract.shape {
                    AsmInstructionShape::PortIn => {
                        (AsmRegisterOperation::PortRead, u8_scalar, u8_ty, "u8")
                    }
                    AsmInstructionShape::PortIn16 => {
                        (AsmRegisterOperation::PortRead16, u16_scalar, u16_ty, "u16")
                    }
                    AsmInstructionShape::PortIn32 => {
                        (AsmRegisterOperation::PortRead32, u32_scalar, u32_ty, "u32")
                    }
                    _ => unreachable!(),
                };
                let [dst_handle, port_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires destination and port operands"),
                    ));
                };
                check_no_zf_write(lowerer, *dst_handle, instr_source)?;
                let dst_expr = lowerer.lower_expression(*dst_handle)?;
                if dst_expr.result.and_then(ValueType::scalar) != Some(dst_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!(
                            "assembly `{mnemonic}` destination operand must have type `{dst_name}`"
                        ),
                    ));
                }
                let mut port_expr = lowerer.lower_expression(*port_handle)?;
                if port_expr.result.and_then(ValueType::scalar) != Some(u16_scalar) {
                    lowerer.coerce_literal_expression(*port_handle, &mut port_expr, u16_ty);
                }
                if port_expr.result.and_then(ValueType::scalar) != Some(u16_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` port operand must have type `u16`"),
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let read_expr = Expression {
                    call_context: None,
                    kind: ExpressionKind::RegisterAccess {
                        operation,
                        inputs: vec![port_expr],
                        source_service,
                        service,
                    },
                    result: Some(dst_ty),
                    source: instr_source,
                };
                let dst_slot = match dst_expr.kind {
                    ExpressionKind::Slot(slot) => Some(slot),
                    _ => None,
                };
                emit_assignment(lowerer, dst_expr, read_expr, instr_source, out);
                emit_register_clobbers(register_slots, contract.clobbers, dst_slot, out);
            }
            AsmInstructionShape::SoftwareInterrupt => {
                let [vector_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `int` requires a single constant `u8` vector operand",
                    ));
                };
                let mut vec_expr = lowerer.lower_expression(*vector_handle)?;
                if vec_expr.result.and_then(ValueType::scalar) != Some(u8_scalar) {
                    lowerer.coerce_literal_expression(*vector_handle, &mut vec_expr, u8_ty);
                }
                let vector = match vec_expr.kind {
                    ExpressionKind::Integer(IntegerValue::Unsigned(v)) => u8::try_from(v).ok(),
                    ExpressionKind::Integer(IntegerValue::Signed(v)) if v >= 0 => {
                        u8::try_from(v).ok()
                    }
                    _ => None,
                }
                .ok_or_else(|| {
                    reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `int` vector operand must be a constant `u8` immediate (0..=255)",
                    )
                })?;
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                out.push(Statement::RegisterAccess {
                    operation: AsmRegisterOperation::SoftwareInterrupt(vector),
                    inputs: Vec::new(),
                    entry_target: None,
                    source_service,
                    service,
                    source: instr_source,
                });
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::InterruptControl(kind) => {
                if !operand_handles.is_empty() {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` takes no operands"),
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                out.push(Statement::RegisterAccess {
                    operation: AsmRegisterOperation::InterruptControl(kind),
                    inputs: Vec::new(),
                    entry_target: None,
                    source_service,
                    service,
                    source: instr_source,
                });
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::Halt => {
                if !operand_handles.is_empty() {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `hlt` takes no operands",
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                out.push(Statement::RegisterAccess {
                    operation: AsmRegisterOperation::ProcessorHalt,
                    inputs: Vec::new(),
                    entry_target: None,
                    source_service,
                    service,
                    source: instr_source,
                });
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::SwapGsBase => {
                if !operand_handles.is_empty() {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `swapgs` takes no operands",
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                out.push(Statement::RegisterAccess {
                    operation: AsmRegisterOperation::SwapGsBase,
                    inputs: Vec::new(),
                    entry_target: None,
                    source_service,
                    service,
                    source: instr_source,
                });
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::MsrRead => {
                let [dst_handle, index_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `rdmsr` requires destination and MSR index operands",
                    ));
                };
                check_no_zf_write(lowerer, *dst_handle, instr_source)?;
                let dst_expr = lowerer.lower_expression(*dst_handle)?;
                if dst_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `rdmsr` destination operand must have type `u64`",
                    ));
                }
                let mut index_expr = lowerer.lower_expression(*index_handle)?;
                if index_expr.result.and_then(ValueType::scalar) != Some(u32_scalar) {
                    lowerer.coerce_literal_expression(*index_handle, &mut index_expr, u32_ty);
                }
                if index_expr.result.and_then(ValueType::scalar) != Some(u32_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `rdmsr` index operand must have type `u32`",
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let read_expr = Expression {
                    call_context: None,
                    kind: ExpressionKind::RegisterAccess {
                        operation: AsmRegisterOperation::ModelSpecificRead,
                        inputs: vec![index_expr],
                        source_service,
                        service,
                    },
                    result: Some(u64_ty),
                    source: instr_source,
                };
                let dst_slot = match dst_expr.kind {
                    ExpressionKind::Slot(slot) => Some(slot),
                    _ => None,
                };
                emit_assignment(lowerer, dst_expr, read_expr, instr_source, out);
                emit_register_clobbers(register_slots, contract.clobbers, dst_slot, out);
            }
            AsmInstructionShape::MsrWrite => {
                let [index_handle, val_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `wrmsr` requires MSR index and value operands",
                    ));
                };
                let mut index_expr = lowerer.lower_expression(*index_handle)?;
                if index_expr.result.and_then(ValueType::scalar) != Some(u32_scalar) {
                    lowerer.coerce_literal_expression(*index_handle, &mut index_expr, u32_ty);
                }
                if index_expr.result.and_then(ValueType::scalar) != Some(u32_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `wrmsr` index operand must have type `u32`",
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let entry_target = lowerer
                    .context
                    .effective_expression_symbol(lowerer.active_spec, *val_handle)
                    .and_then(|sym| {
                        lowerer
                            .context
                            .selected_machine_id(sym)
                            .or_else(|| lowerer.context.machine_for_symbol(sym.raw()))
                    })
                    .or_else(|| {
                        let name = bare_identifier(lowerer.context.syntax, *val_handle)?;
                        lowerer.context.machine_plans.iter().find_map(|plan| {
                            if let super::context::MachineSource::Item(item_handle) = plan.source
                                && let syntax_trees::item::Item::Machine(m) =
                                    lowerer.context.syntax.items.item(item_handle)
                                && m.name.as_str(lowerer.context.syntax) == name
                            {
                                Some(plan.machine_id)
                            } else {
                                None
                            }
                        })
                    });
                if let Some(target_machine) = entry_target {
                    out.push(Statement::RegisterAccess {
                        operation: AsmRegisterOperation::ModelSpecificEntryWrite,
                        inputs: vec![index_expr],
                        entry_target: Some(target_machine),
                        source_service,
                        service,
                        source: instr_source,
                    });
                } else {
                    let mut val_expr = lowerer.lower_expression(*val_handle)?;
                    if val_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                        lowerer.coerce_literal_expression(*val_handle, &mut val_expr, u64_ty);
                    }
                    if val_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `wrmsr` value operand must have type `u64`",
                        ));
                    }
                    out.push(Statement::RegisterAccess {
                        operation: AsmRegisterOperation::ModelSpecificWrite,
                        inputs: vec![index_expr, val_expr],
                        entry_target: None,
                        source_service,
                        service,
                        source: instr_source,
                    });
                }
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::ControlRegisterRead(control_reg) => {
                let sys_reg =
                    language_core::inline_assembly::AsmSystemRegister::Control(control_reg);
                let [dst_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires a single destination operand"),
                    ));
                };
                check_no_zf_write(lowerer, *dst_handle, instr_source)?;
                let dst_expr = lowerer.lower_expression(*dst_handle)?;
                if dst_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` destination operand must have type `u64`"),
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let read_expr = Expression {
                    call_context: None,
                    kind: ExpressionKind::RegisterAccess {
                        operation: AsmRegisterOperation::SystemRead(sys_reg),
                        inputs: Vec::new(),
                        source_service,
                        service,
                    },
                    result: Some(u64_ty),
                    source: instr_source,
                };
                let dst_slot = match dst_expr.kind {
                    ExpressionKind::Slot(slot) => Some(slot),
                    _ => None,
                };
                emit_assignment(lowerer, dst_expr, read_expr, instr_source, out);
                emit_register_clobbers(register_slots, contract.clobbers, dst_slot, out);
            }
            AsmInstructionShape::ControlRegisterWrite(control_reg) => {
                let sys_reg =
                    language_core::inline_assembly::AsmSystemRegister::Control(control_reg);
                let [src_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires a single source operand"),
                    ));
                };
                let mut src_expr = lowerer.lower_expression(*src_handle)?;
                if src_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    lowerer.coerce_literal_expression(*src_handle, &mut src_expr, u64_ty);
                }
                if src_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` source operand must have type `u64`"),
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                out.push(Statement::RegisterAccess {
                    operation: AsmRegisterOperation::SystemWrite(sys_reg),
                    inputs: vec![src_expr],
                    entry_target: None,
                    source_service,
                    service,
                    source: instr_source,
                });
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::SystemRegisterRead(sys_reg) => {
                let [dst_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires a single destination operand"),
                    ));
                };
                check_no_zf_write(lowerer, *dst_handle, instr_source)?;
                let dst_expr = lowerer.lower_expression(*dst_handle)?;
                if dst_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` destination operand must have type `u64`"),
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let read_expr = Expression {
                    call_context: None,
                    kind: ExpressionKind::RegisterAccess {
                        operation: AsmRegisterOperation::SystemRead(sys_reg),
                        inputs: Vec::new(),
                        source_service,
                        service,
                    },
                    result: Some(u64_ty),
                    source: instr_source,
                };
                let dst_slot = match dst_expr.kind {
                    ExpressionKind::Slot(slot) => Some(slot),
                    _ => None,
                };
                emit_assignment(lowerer, dst_expr, read_expr, instr_source, out);
                emit_register_clobbers(register_slots, contract.clobbers, dst_slot, out);
            }
            AsmInstructionShape::SystemRegisterWrite(sys_reg) => {
                let [src_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires a single source operand"),
                    ));
                };
                let mut src_expr = lowerer.lower_expression(*src_handle)?;
                if src_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    lowerer.coerce_literal_expression(*src_handle, &mut src_expr, u64_ty);
                }
                if src_expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` source operand must have type `u64`"),
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                out.push(Statement::RegisterAccess {
                    operation: AsmRegisterOperation::SystemWrite(sys_reg),
                    inputs: vec![src_expr],
                    entry_target: None,
                    source_service,
                    service,
                    source: instr_source,
                });
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::GlobalDescriptorTable(operation) => {
                use language_core::ReferenceAccess;
                let [handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("{mnemonic} requires one [u8; 10] descriptor borrow"),
                    ));
                };
                let expression = lowerer.lower_expression(*handle)?;
                let ExpressionKind::Borrow {
                    place,
                    access,
                    window: None,
                    home: None,
                } = expression.kind
                else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("{mnemonic} requires a borrowed [u8; 10] place"),
                    ));
                };
                let valid_access = if operation.writes_operand() {
                    matches!(
                        access,
                        ReferenceAccess::Mutable | ReferenceAccess::WriteOnly
                    )
                } else {
                    access == ReferenceAccess::Shared
                };
                if !valid_access || !assembly_array_matches(lowerer, &place, 10, 8) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!(
                            "{mnemonic} requires {} [u8; 10]",
                            if operation.writes_operand() {
                                "a writable"
                            } else {
                                "a shared"
                            }
                        ),
                    ));
                }
                let (Some(source_service), Some(service)) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?
                else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("{mnemonic} requires MachineControl authority"),
                    ));
                };
                out.push(Statement::GlobalDescriptorTable {
                    operation,
                    operand: *place,
                    access,
                    source_service,
                    service,
                    source: instr_source,
                });
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::PrivilegeExit(base_kind) => {
                use language_core::ReferenceAccess;
                use language_core::inline_assembly::AsmPrivilegeExitKind;
                let (
                    (source_machine_control, machine_control),
                    (source_interrupt_control, interrupt_control),
                ) = resolve_asm_dual_authority(lowerer, instr_source)?;
                let lower_u64 = |lowerer: &mut BodyLowerer<'_, '_>,
                                 h: ExpressionHandle|
                 -> Checked<Expression> {
                    let mut expr = lowerer.lower_expression(h)?;
                    if expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                        lowerer.coerce_literal_expression(h, &mut expr, u64_ty);
                    }
                    if expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("assembly `{mnemonic}` scalar operand must have type `u64`"),
                        ));
                    }
                    Ok(expr)
                };
                let lower_array_borrow =
                    |lowerer: &mut BodyLowerer<'_, '_>,
                     h: ExpressionHandle,
                     count: u64,
                     label: &str|
                     -> Checked<(Expression, ReferenceAccess)> {
                        let expr = lowerer.lower_expression(h)?;
                        let ExpressionKind::Borrow {
                            place,
                            access,
                            window: None,
                            home: None,
                        } = expr.kind
                        else {
                            return Err(reject(
                                lowerer.machine_id,
                                instr_source,
                                format!(
                                    "{mnemonic} requires a shared borrow of [u64; {count}] for {label}"
                                ),
                            ));
                        };
                        if access != ReferenceAccess::Shared
                            || !assembly_array_matches(lowerer, &place, count, 64)
                        {
                            return Err(reject(
                                lowerer.machine_id,
                                instr_source,
                                format!("{mnemonic} requires a shared [u64; {count}] for {label}"),
                            ));
                        }
                        Ok((*place, access))
                    };
                let (kind, operands, frame, restored_registers) = match base_kind {
                    AsmPrivilegeExitKind::InterruptReturn
                    | AsmPrivilegeExitKind::InterruptReturnFullContext => {
                        match operand_handles.as_ref() {
                            [frame_h] => (
                                AsmPrivilegeExitKind::InterruptReturn,
                                Vec::new(),
                                Some(lower_array_borrow(lowerer, *frame_h, 5, "iretq frame")?),
                                None,
                            ),
                            [frame_h, regs_h] => (
                                AsmPrivilegeExitKind::InterruptReturnFullContext,
                                Vec::new(),
                                Some(lower_array_borrow(lowerer, *frame_h, 5, "iretq frame")?),
                                Some(lower_array_borrow(
                                    lowerer,
                                    *regs_h,
                                    15,
                                    "restored registers",
                                )?),
                            ),
                            [rip, cs, rflags, rsp, ss] => (
                                AsmPrivilegeExitKind::InterruptReturn,
                                vec![
                                    lower_u64(lowerer, *rip)?,
                                    lower_u64(lowerer, *cs)?,
                                    lower_u64(lowerer, *rflags)?,
                                    lower_u64(lowerer, *rsp)?,
                                    lower_u64(lowerer, *ss)?,
                                ],
                                None,
                                None,
                            ),
                            [rip, cs, rflags, rsp, ss, regs_h] => (
                                AsmPrivilegeExitKind::InterruptReturnFullContext,
                                vec![
                                    lower_u64(lowerer, *rip)?,
                                    lower_u64(lowerer, *cs)?,
                                    lower_u64(lowerer, *rflags)?,
                                    lower_u64(lowerer, *rsp)?,
                                    lower_u64(lowerer, *ss)?,
                                ],
                                None,
                                Some(lower_array_borrow(
                                    lowerer,
                                    *regs_h,
                                    15,
                                    "restored registers",
                                )?),
                            ),
                            _ => {
                                return Err(reject(
                                    lowerer.machine_id,
                                    instr_source,
                                    "assembly `iretq` requires 5 u64 frame operands (or `@frame`), with optional trailing `@regs`",
                                ));
                            }
                        }
                    }
                    AsmPrivilegeExitKind::SystemReturn
                    | AsmPrivilegeExitKind::SystemReturnFullContext => {
                        match operand_handles.as_ref() {
                            [rip, rflags] => (
                                AsmPrivilegeExitKind::SystemReturn,
                                vec![lower_u64(lowerer, *rip)?, lower_u64(lowerer, *rflags)?],
                                None,
                                None,
                            ),
                            [rip, rflags, rsp, regs_h] => (
                                AsmPrivilegeExitKind::SystemReturnFullContext,
                                vec![
                                    lower_u64(lowerer, *rip)?,
                                    lower_u64(lowerer, *rflags)?,
                                    lower_u64(lowerer, *rsp)?,
                                ],
                                None,
                                Some(lower_array_borrow(
                                    lowerer,
                                    *regs_h,
                                    15,
                                    "restored registers",
                                )?),
                            ),
                            _ => {
                                return Err(reject(
                                    lowerer.machine_id,
                                    instr_source,
                                    "assembly `sysretq` requires (rip, rflags) or (rip, rflags, user_rsp, @regs)",
                                ));
                            }
                        }
                    }
                };
                out.push(Statement::PrivilegeExit {
                    kind,
                    operands,
                    frame,
                    restored_registers,
                    source_machine_control,
                    machine_control,
                    source_interrupt_control,
                    interrupt_control,
                    source: instr_source,
                });
                *pending_exit = PendingExit::PrivilegeExit;
            }
            _ => {
                return Err(refuse(
                    lowerer.machine_id,
                    Construct::Machine,
                    Unserved::Statement(
                        "unsupported authored assembly instruction in side-table lowering",
                    ),
                ));
            }
        }
        lowerer.assembly_target_requirement = lowerer
            .assembly_target_requirement
            .intersect(contract.target)
            .ok_or_else(|| {
                reject(
                    lowerer.machine_id,
                    instr_source,
                    "assembly instructions require incompatible target architectures",
                )
            })?;
    }
    Ok(())
}

fn assembly_array_matches(
    lowerer: &BodyLowerer<'_, '_>,
    place: &Expression,
    count: u64,
    bits: u16,
) -> bool {
    use crate::body::StorageShape;
    use terminal_psi::ArrayExtent;
    let Some(ValueType::Record(record, ..)) = place.result else {
        return false;
    };
    let Some(StorageShape::FixedArray {
        element,
        length: ArrayExtent::Literal(length),
        qualification,
    }) = lowerer
        .context
        .records
        .get(record)
        .map(|record| &record.shape)
    else {
        return false;
    };
    *length == count
        && qualification.is_none()
        && matches!(
            lowerer.context.records.get(*element).map(|record| &record.shape),
            Some(StorageShape::PrimitiveScalar { scalar_type: ScalarType::Integer(integer), qualification })
                if qualification.is_none() && Some(*integer) == IntegerType::new(IntegerSign::Unsigned, bits).ok()
        )
}

fn emit_arithmetic_flags(
    fs: &FlagSlots,
    result_slot: usize,
    producer: FlagProducer,
    u32_ty: ValueType,
    u64_ty: ValueType,
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) {
    let left_u32 = || slot_expr(fs.sub_left, u32_ty, source);
    let right_u32 = || slot_expr(fs.sub_right, u32_ty, source);
    let dest_u32 = || slot_expr(result_slot, u32_ty, source);
    let widen = |expr: Expression| Expression {
        call_context: None,
        kind: ExpressionKind::Cast(Box::new(expr)),
        result: Some(u64_ty),
        source,
    };
    let masked_shift = |val: Expression, mask: u64, shift: u64| {
        let masked = strict_bin(
            Strict::BitwiseAnd,
            None,
            val,
            u32_literal(mask, source),
            u32_ty,
            source,
        );
        strict_bin(
            Strict::ShiftRight,
            None,
            masked,
            u32_literal(shift, source),
            u32_ty,
            source,
        )
    };

    let cf = match producer {
        FlagProducer::Subtract => {
            let sum = strict_bin(
                Strict::Add,
                None,
                widen(left_u32()),
                u64_literal(4_294_967_296, source),
                u64_ty,
                source,
            );
            let diff = strict_bin(
                Strict::Subtract,
                None,
                sum,
                widen(right_u32()),
                u64_ty,
                source,
            );
            let high = strict_bin(
                Strict::ShiftRight,
                None,
                diff,
                u64_literal(32, source),
                u64_ty,
                source,
            );
            strict_bin(
                Strict::BitwiseXor,
                None,
                high,
                u64_literal(1, source),
                u64_ty,
                source,
            )
        }
        FlagProducer::Add => {
            let sum = strict_bin(
                Strict::Add,
                None,
                widen(left_u32()),
                widen(right_u32()),
                u64_ty,
                source,
            );
            strict_bin(
                Strict::ShiftRight,
                None,
                sum,
                u64_literal(32, source),
                u64_ty,
                source,
            )
        }
        FlagProducer::BitwiseAnd => u64_literal(0, source),
    };

    let of = match producer {
        FlagProducer::Subtract => {
            let diff = strict_bin(
                Strict::BitwiseXor,
                None,
                left_u32(),
                dest_u32(),
                u32_ty,
                source,
            );
            let ops = strict_bin(
                Strict::BitwiseXor,
                None,
                left_u32(),
                right_u32(),
                u32_ty,
                source,
            );
            let ovf = strict_bin(Strict::BitwiseAnd, None, ops, diff, u32_ty, source);
            masked_shift(ovf, 0x8000_0000, 20)
        }
        FlagProducer::Add => {
            let ldiff = strict_bin(
                Strict::BitwiseXor,
                None,
                left_u32(),
                dest_u32(),
                u32_ty,
                source,
            );
            let rdiff = strict_bin(
                Strict::BitwiseXor,
                None,
                right_u32(),
                dest_u32(),
                u32_ty,
                source,
            );
            let ovf = strict_bin(Strict::BitwiseAnd, None, ldiff, rdiff, u32_ty, source);
            masked_shift(ovf, 0x8000_0000, 20)
        }
        FlagProducer::BitwiseAnd => u32_literal(0, source),
    };

    let ops = strict_bin(
        Strict::BitwiseXor,
        None,
        left_u32(),
        right_u32(),
        u32_ty,
        source,
    );
    let af_raw = strict_bin(Strict::BitwiseXor, None, ops, dest_u32(), u32_ty, source);
    let af = masked_shift(af_raw, 16, 0);
    let sf = masked_shift(dest_u32(), 0x8000_0000, 24);
    let negated = strict_bin(
        Strict::Subtract,
        Some(Policy::Wrapping),
        u32_literal(0, source),
        dest_u32(),
        u32_ty,
        source,
    );
    let nonzero = strict_bin(Strict::BitwiseOr, None, dest_u32(), negated, u32_ty, source);
    let inverted = strict_bin(
        Strict::BitwiseXor,
        None,
        nonzero,
        u32_literal(0x8000_0000, source),
        u32_ty,
        source,
    );
    let zf = masked_shift(inverted, 0x8000_0000, 25);

    let upper = strict_bin(
        Strict::ShiftRight,
        None,
        dest_u32(),
        u32_literal(4, source),
        u32_ty,
        source,
    );
    let folded = strict_bin(Strict::BitwiseXor, None, dest_u32(), upper, u32_ty, source);
    let nibble = strict_bin(
        Strict::BitwiseAnd,
        None,
        folded,
        u32_literal(15, source),
        u32_ty,
        source,
    );
    let parity_shifted = strict_bin(
        Strict::ShiftRight,
        None,
        u32_literal(0x9669, source),
        nibble,
        u32_ty,
        source,
    );
    let parity = strict_bin(
        Strict::BitwiseAnd,
        None,
        parity_shifted,
        u32_literal(1, source),
        u32_ty,
        source,
    );
    let pf = strict_bin(
        Strict::ShiftLeft,
        None,
        parity,
        u32_literal(2, source),
        u32_ty,
        source,
    );

    let mut value = cf;
    for bits in [pf, af, zf, sf, of] {
        value = strict_bin(Strict::BitwiseOr, None, value, widen(bits), u64_ty, source);
    }
    out.push(Statement::Bind {
        slot: fs.flags,
        value,
    });
    // `0x8d5` is the x86_64 RFLAGS arithmetic status mask:
    // CF (bit 0) | PF (bit 2) | AF (bit 4) | ZF (bit 6) | SF (bit 7) | OF (bit 11).
    out.push(Statement::Bind {
        slot: fs.flags_mask,
        value: u64_literal(0x8d5, source),
    });
}

fn emit_assignment(
    lowerer: &BodyLowerer<'_, '_>,
    target_expr: Expression,
    value: Expression,
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) {
    if let ExpressionKind::Slot(slot) = target_expr.kind {
        if lowerer.scope.is_borrowed(slot) || lowerer.scope.is_homed(slot) {
            let slot_home = if lowerer.scope.is_homed(slot)
                && let Some(ValueType::Scalar(scalar, qualification)) = target_expr.result
            {
                Some(lowerer.context.scalar_home_identity(scalar, qualification))
            } else {
                None
            };
            out.push(Statement::Store {
                slot_home,
                destination: target_expr,
                value,
                source,
            });
        } else {
            out.push(Statement::Bind { slot, value });
        }
    } else {
        out.push(Statement::Store {
            slot_home: None,
            destination: target_expr,
            value,
            source,
        });
    }
}

fn is_untyped_integer_literal(
    syntax: &syntax_trees::SyntaxTrees,
    handle: ExpressionHandle,
) -> bool {
    matches!(
        syntax.expressions.expression(handle),
        ExpressionNode::Integer(lit) if lit.landing().is_none()
    )
}

fn reject_scalar_width(
    machine_id: semantic_vocabulary::MachineId,
    source: SourceOrigin,
    actual: Option<ScalarType>,
    expected: &str,
) -> terminal_check_tables::Refusal {
    let actual_desc = match actual {
        Some(ScalarType::Integer(int_ty)) => {
            let prefix = if int_ty.sign() == IntegerSign::Signed {
                "i"
            } else {
                "u"
            };
            match int_ty.bits() {
                Some(bits) => format!("{prefix}{bits}"),
                None => prefix.to_owned(),
            }
        }
        Some(ScalarType::BooleanBits(width)) => format!("bool{}", width.bits()),
        Some(ScalarType::IeeeFloat(fmt)) => format!("{fmt:?}"),
        Some(ScalarType::Callable(_)) => "callable".to_owned(),
        None => "unknown".to_owned(),
    };
    reject(
        machine_id,
        source,
        format!(
            "scalar carrier `{actual_desc}` cannot be used where context requires `{expected}`"
        ),
    )
}

fn emit_register_clobbers(
    register_slots: &[(String, usize, AsmTargetApplicability, AsmRegisterView)],
    clobbers: &[&str],
    skip_slot: Option<usize>,
    out: &mut Vec<Statement>,
) {
    if clobbers.is_empty() {
        return;
    }
    for (reg_name, slot, _, _) in register_slots {
        if skip_slot == Some(*slot) {
            continue;
        }
        if let Some((_, _, clobber_name)) = scratch_register(reg_name)
            && clobbers.contains(&clobber_name)
        {
            out.push(Statement::AssemblyRegister { slot: *slot });
        }
    }
}

fn resolve_single_asm_service(
    lowerer: &mut BodyLowerer<'_, '_>,
    service: super::context::IntrinsicService,
    source: SourceOrigin,
) -> Checked<(ServiceReachId, semantic_vocabulary::ServiceId)> {
    let service_name = service.name();
    let key = lowerer.context.resolve_assembly_service_key(service);
    let service_id = lowerer.context.intern_service_key(key);
    let reach_id = ServiceReachId(service_id.get() as u32);
    if let Some(sig) = lowerer.signatures.get(lowerer.machine_id)
        && let crate::body::Ceiling::Authored(ref allowed) = sig.reaches
        && !allowed.contains(&service_id)
    {
        return Err(reject(
            lowerer.machine_id,
            source,
            format!(
                "assembly operation reaches {service_name} outside this machine's authored service ceiling"
            ),
        ));
    }
    Ok((reach_id, service_id))
}

fn resolve_asm_dual_authority(
    lowerer: &mut BodyLowerer<'_, '_>,
    source: SourceOrigin,
) -> Checked<(
    (ServiceReachId, semantic_vocabulary::ServiceId),
    (ServiceReachId, semantic_vocabulary::ServiceId),
)> {
    use super::context::IntrinsicService;
    let machine = resolve_single_asm_service(lowerer, IntrinsicService::MachineControl, source)?;
    let interrupt =
        resolve_single_asm_service(lowerer, IntrinsicService::InterruptControl, source)?;
    Ok((machine, interrupt))
}

fn resolve_asm_authority(
    lowerer: &mut BodyLowerer<'_, '_>,
    authority: AsmAuthorityRequirement,
    source: SourceOrigin,
) -> Checked<(
    Option<ServiceReachId>,
    Option<semantic_vocabulary::ServiceId>,
)> {
    use super::context::IntrinsicService;
    match authority {
        AsmAuthorityRequirement::None => Ok((None, None)),
        AsmAuthorityRequirement::PortIo => {
            let (reach, id) =
                resolve_single_asm_service(lowerer, IntrinsicService::PortIo, source)?;
            Ok((Some(reach), Some(id)))
        }
        AsmAuthorityRequirement::MachineOwner => {
            let (reach, id) =
                resolve_single_asm_service(lowerer, IntrinsicService::MachineControl, source)?;
            Ok((Some(reach), Some(id)))
        }
        AsmAuthorityRequirement::MachineAndInterruptControl
        | AsmAuthorityRequirement::IdtControl => {
            let ((reach, id), _) = resolve_asm_dual_authority(lowerer, source)?;
            Ok((Some(reach), Some(id)))
        }
    }
}

fn check_no_zf_write(
    lowerer: &BodyLowerer<'_, '_>,
    dst_handle: ExpressionHandle,
    source: SourceOrigin,
) -> Checked<()> {
    if bare_identifier(lowerer.context.syntax, dst_handle) == Some("zf") {
        return Err(reject(
            lowerer.machine_id,
            source,
            "mov/sub/subs/add/cmp cannot directly write ZF",
        ));
    }
    Ok(())
}

fn check_operand_targets(
    lowerer: &BodyLowerer<'_, '_>,
    contract_target: &mut AsmTargetApplicability,
    operands: &[ExpressionHandle],
    source: SourceOrigin,
) -> Checked<()> {
    for &op in operands {
        if let Some(name) = bare_identifier(lowerer.context.syntax, op)
            && let Some((_, reg_target, _)) = scratch_register(name)
        {
            *contract_target = contract_target.intersect(reg_target).ok_or_else(|| {
                reject(
                    lowerer.machine_id,
                    source,
                    "assembly instruction and register operands require incompatible targets",
                )
            })?;
        }
    }
    Ok(())
}

fn validate_modeled_register(
    lowerer: &BodyLowerer<'_, '_>,
    handle: ExpressionHandle,
    mnemonic: &str,
    source: SourceOrigin,
) -> Checked<AsmTargetApplicability> {
    let Some(name) = bare_identifier(lowerer.context.syntax, handle) else {
        return Err(reject(
            lowerer.machine_id,
            source,
            format!("{mnemonic} requires a modeled 32-bit register destination"),
        ));
    };
    let Some((_, reg_target, _)) = scratch_register(name) else {
        return Err(reject(
            lowerer.machine_id,
            source,
            format!("{mnemonic} requires a modeled 32-bit register destination"),
        ));
    };
    Ok(reg_target)
}

fn validate_arithmetic_source(
    lowerer: &BodyLowerer<'_, '_>,
    handle: ExpressionHandle,
    register_target: AsmTargetApplicability,
    mnemonic: &str,
    source: SourceOrigin,
) -> Checked<()> {
    let admitted = match lowerer.context.syntax.expressions.expression(handle) {
        // AArch64 `add`/`sub`/`cmp` immediates fit either an unshifted 12-bit value
        // (`<= 4095`) or a 12-bit value shifted left by 12 (`low 12 bits == 0`).
        ExpressionNode::Integer(literal) => literal.value_u64().is_some_and(|value| {
            value <= u64::from(u32::MAX)
                && (register_target != AsmTargetApplicability::Aarch64
                    || value <= 4095
                    || (value & 4095 == 0 && (value >> 12) <= 4095))
        }),
        _ => bare_identifier(lowerer.context.syntax, handle)
            .and_then(scratch_register)
            .is_some_and(|(_, src_target, _)| src_target == register_target),
    };
    if !admitted {
        return Err(reject(
            lowerer.machine_id,
            source,
            format!(
                "{mnemonic} requires a modeled 32-bit register or a fitting unsigned 32-bit immediate source"
            ),
        ));
    }
    Ok(())
}

struct AssemblyClauseEnv<'a> {
    scalar_names: &'a [(String, ValueId, ScalarType)],
    structural_names: &'a [(String, PlaceId, ValueType)],
}

fn lower_asm_proposition(
    lowerer: &BodyLowerer<'_, '_>,
    env: &AssemblyClauseEnv<'_>,
    handle: ExpressionHandle,
    source: SourceOrigin,
) -> Checked<Proposition> {
    let expr = lowerer.context.syntax.expressions.expression(handle);
    match expr {
        ExpressionNode::Boolean(true) => Ok(Proposition::Truth),
        ExpressionNode::Boolean(false) => Ok(Proposition::Falsehood),
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            Ok(Proposition::Implication {
                premise: Box::new(lower_asm_proposition(lowerer, env, unary.operand, source)?),
                conclusion: Box::new(Proposition::Falsehood),
            })
        }
        ExpressionNode::Binary(bin) => match bin.operator {
            BinaryOperator::And => Ok(Proposition::Conjunction(vec![
                lower_asm_proposition(lowerer, env, bin.left, source)?,
                lower_asm_proposition(lowerer, env, bin.right, source)?,
            ])),
            BinaryOperator::Or => Ok(Proposition::Disjunction(vec![
                lower_asm_proposition(lowerer, env, bin.left, source)?,
                lower_asm_proposition(lowerer, env, bin.right, source)?,
            ])),
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                let (left, left_ty) = lower_asm_scalar_term(lowerer, env, bin.left, None, source)?;
                let (right, _) =
                    lower_asm_scalar_term(lowerer, env, bin.right, Some(left_ty), source)?;
                match bin.operator {
                    BinaryOperator::Equal => {
                        crate::canonical::equal(left, right, lowerer.machine_id)
                    }
                    BinaryOperator::NotEqual => Ok(Proposition::Implication {
                        premise: Box::new(crate::canonical::equal(
                            left,
                            right,
                            lowerer.machine_id,
                        )?),
                        conclusion: Box::new(Proposition::Falsehood),
                    }),
                    BinaryOperator::Less => Ok(Proposition::LessThan(left, right)),
                    BinaryOperator::LessOrEqual => Ok(Proposition::LessOrEqual(left, right)),
                    BinaryOperator::Greater => Ok(Proposition::LessThan(right, left)),
                    BinaryOperator::GreaterOrEqual => Ok(Proposition::LessOrEqual(right, left)),
                    _ => unreachable!(),
                }
            }
            _ => Err(refuse(
                lowerer.machine_id,
                Construct::Machine,
                Unserved::Statement("unsupported binary proposition in authored assembly clause"),
            )),
        },
        _ => Err(refuse(
            lowerer.machine_id,
            Construct::Machine,
            Unserved::Statement("unsupported proposition form in authored assembly clause"),
        )),
    }
}

fn assembly_field_place(
    context: &super::context::SideTableContext<'_>,
    env: &AssemblyClauseEnv<'_>,
    handle: ExpressionHandle,
) -> Option<(PlaceId, Vec<CanonicalStructuralPathSegment>, ValueType)> {
    if let ExpressionNode::Member(member_handle) = context.syntax.expressions.expression(handle) {
        let member = context.syntax.expressions.member(*member_handle);
        let (root, mut path, ValueType::Record(record, ..)) =
            assembly_field_place(context, env, member.receiver)?
        else {
            return None;
        };
        let (segments, field_type) = super::contracts::lookup_record_or_sum_field(
            context,
            record,
            member.member.as_str(context.syntax),
            None,
        )?;
        // Block contracts have no active sum case to justify a payload projection.
        if !matches!(
            segments.as_slice(),
            [CanonicalStructuralPathSegment::Field(_)]
        ) {
            return None;
        }
        path.extend(segments);
        return Some((root, path, field_type));
    }
    let name = bare_identifier(context.syntax, handle)?;
    let (_, root, value_type) = env
        .structural_names
        .iter()
        .find(|(formal, ..)| formal == name)?;
    Some((*root, Vec::new(), *value_type))
}

fn lower_asm_scalar_term(
    lowerer: &BodyLowerer<'_, '_>,
    env: &AssemblyClauseEnv<'_>,
    handle: ExpressionHandle,
    hint: Option<ScalarType>,
    source: SourceOrigin,
) -> Checked<(ScalarTerm, ScalarType)> {
    let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let expr = lowerer.context.syntax.expressions.expression(handle);
    match expr {
        ExpressionNode::Integer(literal) => {
            let int_ty = match hint {
                Some(ScalarType::Integer(ty)) => ty,
                _ => u64_int,
            };
            let raw = if let Some(u) = literal.value_u64() {
                bignum::BigInt::from(u)
            } else if let Some(i) = literal.value_i64() {
                bignum::BigInt::from(i)
            } else {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    "assembly clause integer literal out of range",
                ));
            };
            let term = ScalarTerm::integer_literal(int_ty, raw).map_err(|_| {
                reject(
                    lowerer.machine_id,
                    source,
                    "assembly clause integer literal out of range for target type",
                )
            })?;
            Ok((term, ScalarType::Integer(int_ty)))
        }
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            let idents = lowerer
                .context
                .syntax
                .expressions
                .identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(lowerer.context.syntax);
                if let Some(&(_, value_id, scalar_type)) =
                    env.scalar_names.iter().find(|(n, _, _)| n == name)
                {
                    return Ok((ScalarTerm::value(value_id, scalar_type), scalar_type));
                }
            }
            let const_symbol = lowerer
                .context
                .resolved
                .expression_symbol(lowerer.context.dense_index, handle)
                .or_else(|| {
                    if idents.len() != 1 {
                        return None;
                    }
                    let name = idents[0].as_str(lowerer.context.syntax);
                    lowerer
                        .context
                        .syntax
                        .root_item_handles()
                        .iter()
                        .copied()
                        .find_map(|item_handle| {
                            let syntax_trees::item::Item::Const(const_def) =
                                lowerer.context.syntax.root_item(item_handle)
                            else {
                                return None;
                            };
                            if const_def.declaration.name.as_str(lowerer.context.syntax) != name {
                                return None;
                            }
                            lowerer
                                .context
                                .resolved
                                .item_symbol(lowerer.context.dense_index, item_handle)
                        })
                });
            if let Some(symbol) = const_symbol
                && let Some(const_val) = lowerer.context.prepared.symbol_const_value(symbol.raw())
            {
                let int_ty = match hint {
                    Some(ScalarType::Integer(ty)) => ty,
                    _ => u64_int,
                };
                let raw = match const_val {
                    prepared_source::side_table::PreparedConstValue::Uint(v) => {
                        Some(bignum::BigInt::from(v))
                    }
                    prepared_source::side_table::PreparedConstValue::Int(v) => {
                        Some(bignum::BigInt::from(v))
                    }
                    _ => None,
                };
                if let Some(raw) = raw {
                    let term = ScalarTerm::integer_literal(int_ty, raw).map_err(|_| {
                        reject(
                            lowerer.machine_id,
                            source,
                            "assembly clause constant out of range for target type",
                        )
                    })?;
                    return Ok((term, ScalarType::Integer(int_ty)));
                }
            }
            Err(reject(
                lowerer.machine_id,
                source,
                "assembly block clause names an unmodeled identifier",
            ))
        }
        ExpressionNode::Member(_) => {
            if let Some((root, path, field_type)) =
                assembly_field_place(lowerer.context, env, handle)
                && let Some(ScalarType::Integer(integer)) = field_type.scalar()
            {
                return Ok((
                    ScalarTerm::IntegerField {
                        version: ContentPlaceVersion::Current,
                        root,
                        path,
                        scalar_type: integer,
                    },
                    ScalarType::Integer(integer),
                ));
            }
            Err(reject(
                lowerer.machine_id,
                source,
                "assembly block clause requires an integer field of a record formal",
            ))
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
            if let Some(name) = bare_identifier(lowerer.context.syntax, unary.operand)
                && let Some(&(_, place_id, val_ty)) =
                    env.structural_names.iter().find(|(n, _, _)| n == name)
                && let Some(ScalarType::Integer(int_ty)) = val_ty.scalar()
            {
                return Ok((
                    ScalarTerm::IntegerField {
                        version: ContentPlaceVersion::Current,
                        root: place_id,
                        path: Vec::<CanonicalStructuralPathSegment>::new(),
                        scalar_type: int_ty,
                    },
                    ScalarType::Integer(int_ty),
                ));
            }
            Err(reject(
                lowerer.machine_id,
                source,
                "assembly block clause dereference must name a borrowed scalar formal",
            ))
        }
        ExpressionNode::Binary(bin) => {
            let (left, left_ty) = lower_asm_scalar_term(lowerer, env, bin.left, hint, source)?;
            let (right, _) = lower_asm_scalar_term(lowerer, env, bin.right, Some(left_ty), source)?;
            let ScalarType::Integer(int_ty) = left_ty else {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    "assembly block clause binary term requires integer operands",
                ));
            };
            let built = match bin.operator {
                BinaryOperator::Add => ScalarTerm::exact_integer_add(int_ty, left, right),
                BinaryOperator::Subtract => ScalarTerm::exact_integer_subtract(int_ty, left, right),
                BinaryOperator::Multiply => ScalarTerm::exact_integer_multiply(int_ty, left, right),
                BinaryOperator::Divide => ScalarTerm::exact_integer_divide(int_ty, left, right),
                BinaryOperator::Modulo => ScalarTerm::exact_integer_remainder(int_ty, left, right),
                BinaryOperator::BitwiseAnd => ScalarTerm::integer_bitwise_and(int_ty, left, right),
                BinaryOperator::BitwiseOr => ScalarTerm::integer_bitwise_or(int_ty, left, right),
                BinaryOperator::BitwiseXor => ScalarTerm::integer_bitwise_xor(int_ty, left, right),
                BinaryOperator::ShiftLeft => {
                    ScalarTerm::exact_integer_shift_left(int_ty, int_ty, left, right)
                }
                BinaryOperator::ShiftRight => {
                    ScalarTerm::exact_integer_shift_right(int_ty, int_ty, left, right)
                }
                _ => {
                    return Err(refuse(
                        lowerer.machine_id,
                        Construct::Machine,
                        Unserved::Statement("unsupported binary term in authored assembly clause"),
                    ));
                }
            };
            let term = built.map_err(|_| {
                reject(
                    lowerer.machine_id,
                    source,
                    "invalid binary integer term in authored assembly clause",
                )
            })?;
            Ok((term, ScalarType::Integer(int_ty)))
        }
        _ => Err(refuse(
            lowerer.machine_id,
            Construct::Machine,
            Unserved::Statement("unsupported scalar term in authored assembly clause"),
        )),
    }
}

fn bare_identifier(syntax: &syntax_trees::SyntaxTrees, handle: ExpressionHandle) -> Option<&str> {
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax.expressions.expression(handle)
    else {
        return None;
    };
    let [ident] = syntax.expressions.identifier_path_members(*members) else {
        return None;
    };
    Some(ident.as_str(syntax))
}

fn collect_scratch_register_names(
    syntax: &syntax_trees::SyntaxTrees,
    handle: ExpressionHandle,
    out: &mut Vec<String>,
) {
    if !handle.is_valid() {
        return;
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            if let [ident] = syntax.expressions.identifier_path_members(*members) {
                let name = ident.as_str(syntax);
                if scratch_register(name).is_some() && !out.iter().any(|existing| existing == name)
                {
                    out.push(name.to_owned());
                }
            }
        }
        ExpressionNode::Unary(unary) => collect_scratch_register_names(syntax, unary.operand, out),
        ExpressionNode::Binary(bin) => {
            collect_scratch_register_names(syntax, bin.left, out);
            collect_scratch_register_names(syntax, bin.right, out);
        }
        ExpressionNode::Cast(cast_handle) => {
            collect_scratch_register_names(syntax, syntax.expressions.cast(*cast_handle).value, out)
        }
        ExpressionNode::Member(member_handle) => collect_scratch_register_names(
            syntax,
            syntax.expressions.member(*member_handle).receiver,
            out,
        ),
        ExpressionNode::Indexed(indexed) => {
            collect_scratch_register_names(syntax, indexed.collection, out);
            collect_scratch_register_names(syntax, indexed.index, out);
        }
        _ => {}
    }
}

fn slot_expr(slot: usize, ty: ValueType, source: SourceOrigin) -> Expression {
    Expression {
        call_context: None,
        kind: ExpressionKind::Slot(slot),
        result: Some(ty),
        source,
    }
}

fn u32_literal(value: u64, source: SourceOrigin) -> Expression {
    let ty = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"),
    ));
    Expression {
        call_context: None,
        kind: ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(value))),
        result: Some(ty),
        source,
    }
}

fn u64_literal(value: u64, source: SourceOrigin) -> Expression {
    let ty = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
    ));
    Expression {
        call_context: None,
        kind: ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(value))),
        result: Some(ty),
        source,
    }
}

fn strict_bin(
    operation: Strict,
    policy: Option<Policy>,
    left: Expression,
    right: Expression,
    result: ValueType,
    source: SourceOrigin,
) -> Expression {
    Expression {
        call_context: None,
        kind: ExpressionKind::Strict {
            operation,
            policy,
            left: Box::new(left),
            right: Box::new(right),
        },
        result: Some(result),
        source,
    }
}
