// Support for `side_table_lowering`: lowers checked `asm machine` bodies
// (`StatementNode::AuthoredAssembly`), modeled registers, arithmetic flag
// materialization, and block contracts into `Statement::AssemblyGraph`.

use arena::Handle;
use language_core::inline_assembly::{
    AsmAuthorityRequirement, AsmCatalogEntry, AsmFenceKind, AsmInstructionShape,
    AsmMemoryTransferKind, AsmRegisterOperation, AsmRegisterView, AsmSchedulingHintKind,
    AsmTargetApplicability, asm_catalog_entry, scratch_register,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, IntegerSign, IntegerType, IntegerValue,
    PlaceId, Proposition, ScalarTerm, ScalarType, ServiceReachId, ValueId,
};
use syntax_trees::expression::{BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator};
use syntax_trees::statement::{
    AssemblyOperands, AuthoredAssembly, AuthoredAssemblyBlock, TransitionTargetNode,
};
use terminal_check_tables::Checked;

use super::bodies::BodyLowerer;
use crate::body::{
    AssemblyGraphBlock, AssemblyGraphExit, Expression, ExpressionKind, Policy, Statement, Strict,
    ValueType,
};
use crate::{SourceOrigin, Unserved, reject};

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
    lowerer.assembly_verbatim |= authored.verbatim;
    let asm_source = SourceOrigin::of(authored.source_span);

    let formal_count = lowerer.scope.slot_count();

    let mut scratch_slots: Vec<usize> = Vec::new();
    let mut hardware_registers: Vec<(usize, AsmRegisterView)> = Vec::new();
    let mut register_slots: Vec<(String, usize, AsmTargetApplicability, AsmRegisterView)> =
        Vec::new();

    // 1. Bind any explicit register initializers.
    for (register_ident, register_expression_handle) in authored.registers.iter() {
        if register_expression_handle.is_valid() {
            let register_source = SourceOrigin::of(register_ident.source_span());
            let reg_name = register_ident.as_str(lowerer.context.syntax).to_owned();
            let Some((scratch_idx, target, _)) = scratch_register(&reg_name) else {
                return Err(reject(
                    lowerer.machine_id,
                    register_source,
                    format!(
                        "assembly `registers` binding `{reg_name}` must name a modeled hardware register"
                    ),
                ));
            };
            let Some(view) = AsmRegisterView::from_scratch_slot(scratch_idx) else {
                return Err(reject(
                    lowerer.machine_id,
                    register_source,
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
                    register_source,
                    format!("assembly `registers` binds `{reg_name}` more than once"),
                ));
            }
            let register_value = lowerer.lower_expression(*register_expression_handle)?;
            if let Some(val_type) = register_value.result {
                let slot = lowerer.scope.push_local(val_type, None, reg_name.clone());
                out.push(Statement::Bind {
                    slot,
                    value: register_value,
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
    let bool_type = ValueType::plain(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));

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

    for &(_, _, register_target, _) in &register_slots {
        lowerer.assembly_target_requirement = lowerer
            .assembly_target_requirement
            .intersect(register_target)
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
    for block in authored.blocks.iter() {
        if !block.requires.is_empty() || !block.ensures.is_empty() {
            has_block_clauses = true;
        }
        for instruction in block.instructions.iter() {
            let spelling = instruction.mnemonic.as_str(lowerer.context.syntax);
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
                    AsmInstructionShape::CheckedReturn
                    | AsmInstructionShape::JumpState
                    | AsmInstructionShape::Halt
                    | AsmInstructionShape::SwapGsBase
                    | AsmInstructionShape::SoftwareInterrupt
                    | AsmInstructionShape::PortOut
                    | AsmInstructionShape::PortIn
                    | AsmInstructionShape::PortOut16
                    | AsmInstructionShape::PortIn16
                    | AsmInstructionShape::PortOut32
                    | AsmInstructionShape::PortIn32
                    | AsmInstructionShape::RegisterMove
                    | AsmInstructionShape::MemoryTransfer(_)
                    | AsmInstructionShape::MemoryFence(_)
                    | AsmInstructionShape::InterruptControl(_)
                    | AsmInstructionShape::MsrRead
                    | AsmInstructionShape::MsrWrite
                    | AsmInstructionShape::TimeStampCounterRead
                    | AsmInstructionShape::ControlRegisterRead(_)
                    | AsmInstructionShape::ControlRegisterWrite(_)
                    | AsmInstructionShape::SystemRegisterRead(_)
                    | AsmInstructionShape::SystemRegisterWrite(_)
                    | AsmInstructionShape::InstructionSerialization(_)
                    | AsmInstructionShape::SchedulingHint(_)
                    | AsmInstructionShape::CacheOperation(_)
                    | AsmInstructionShape::DescriptorTableLoad
                    | AsmInstructionShape::GlobalDescriptorTable(_)
                    | AsmInstructionShape::FxState(_)
                    | AsmInstructionShape::PrivilegeExit(_)
                    | AsmInstructionShape::PackedInteger(_)
                    | AsmInstructionShape::DerivedExit => {}
                }
            }
        }
    }

    let zf_slot = if has_flag_producer || has_zero_branch {
        let slot = lowerer.scope.push_local(bool_type, None, "zf".to_owned());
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
    let mut scalar_clause_names: Vec<(std::sync::Arc<str>, ValueId, ScalarType)> = Vec::new();
    let mut structural_clause_slots: Vec<usize> = Vec::new();
    let mut structural_clause_names: Vec<(std::sync::Arc<str>, PlaceId, ValueType)> = Vec::new();

    for slot in 0..formal_count {
        let Some(val_ty) = lowerer.scope.slot_type(slot) else {
            continue;
        };
        let Some(name) = lowerer.scope.name_for_slot(slot).map(std::sync::Arc::from) else {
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
        scalar_clause_names.push((
            std::sync::Arc::from(reg_name.as_str()),
            value_id,
            u32_scalar,
        ));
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
        .map(|(block_index, block)| {
            block
                .label
                .as_ref()
                .map(|ident| ident.as_str(lowerer.context.syntax).to_owned())
                .unwrap_or_else(|| format!("asm_{block_index}"))
        })
        .collect();

    // Each authored block occupies exactly one slot in lexical preorder.
    let mut lowered_blocks = Vec::with_capacity(authored.blocks.len());
    let mut implicit_return_source: Option<SourceOrigin> = None;
    for (block_index, block) in authored.blocks.iter().enumerate() {
        let block_source = block
            .label
            .as_ref()
            .map(|ident| SourceOrigin::of(ident.source_span()))
            .unwrap_or(asm_source);

        let mut requires = Vec::new();
        if block_index == 0 {
            for &req_handle in authored.requires.iter() {
                requires.push(lower_asm_proposition(
                    lowerer,
                    &clause_env,
                    req_handle,
                    block_source,
                )?);
            }
        }
        for &req_handle in block.requires.iter() {
            requires.push(lower_asm_proposition(
                lowerer,
                &clause_env,
                req_handle,
                block_source,
            )?);
        }

        let mut ensures = Vec::new();
        for &ens_handle in block.ensures.iter() {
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

        let mut exit = lower_block_instructions(
            lowerer,
            block,
            &raw_labels,
            &register_slots,
            zf_slot,
            flag_slots.as_ref(),
            &mut block_stmts,
        )?;

        if let Some(adjacent) = &block.adjacent {
            let name = adjacent.as_str(lowerer.context.syntax);
            let next = block_index + 1;
            let visible = authored.blocks.get(next).is_some_and(|target| {
                (target.parent == Some(block_index as u32) || target.parent == block.parent)
                    && target
                        .label
                        .as_ref()
                        .is_some_and(|label| label.as_str(lowerer.context.syntax) == name)
            });
            if !visible {
                return Err(reject(
                    lowerer.machine_id,
                    SourceOrigin::of(adjacent.source_span()),
                    format!(
                        "assembly transition requires an adjacent visible block named `{name}`"
                    ),
                ));
            }
            match exit {
                AssemblyGraphExit::Fallthrough => exit = AssemblyGraphExit::Jump(next),
                // The not-taken edge already enters the next block.
                AssemblyGraphExit::ZeroFlag { .. } => {}
                _ => {
                    return Err(reject(
                        lowerer.machine_id,
                        block_source,
                        "assembly transition follows a completed transfer",
                    ));
                }
            }
        } else if matches!(exit, AssemblyGraphExit::ZeroFlag { .. }) {
            return Err(reject(
                lowerer.machine_id,
                block_source,
                "a conditional branch requires a complete explicit terminator followed by `transition -> next;`",
            ));
        } else if exit == AssemblyGraphExit::Fallthrough {
            let has_nested_continuations = authored
                .blocks
                .iter()
                .any(|child| child.parent == Some(block_index as u32));
            if has_nested_continuations {
                return Err(reject(
                    lowerer.machine_id,
                    block_source,
                    "assembly block with nested continuations requires an explicit transfer or exit",
                ));
            }
            exit = AssemblyGraphExit::Return;
            if implicit_return_source.is_none() {
                implicit_return_source = Some(block_source);
            }
        }

        lowered_blocks.push(AssemblyGraphBlock {
            label: std::sync::Arc::from(raw_labels[block_index].as_str()),
            requires: std::sync::Arc::from(requires),
            ranking,
            statements: std::sync::Arc::from(block_stmts),
            ensures: std::sync::Arc::from(ensures),
            exit,
            source: block_source,
        });
    }

    let has_exact_control_privilege_exit = lowered_blocks.iter().any(|block| {
        block.statements.iter().any(|statement| {
            matches!(
                statement,
                Statement::PrivilegeExit {
                    kind: language_core::inline_assembly::AsmPrivilegeExitKind::SystemReturn
                        | language_core::inline_assembly::AsmPrivilegeExitKind::InterruptReturn,
                    ..
                }
            )
        })
    });
    if has_exact_control_privilege_exit {
        if !authored.registers.is_empty() {
            return Err(reject(
                lowerer.machine_id,
                asm_source,
                "exact-control hardware entry cannot synthesize compiler-generated `registers` moves",
            ));
        }
        if let Some(return_source) = implicit_return_source {
            return Err(reject(
                lowerer.machine_id,
                return_source,
                "exact-control hardware entry rejects implicit `}` completion and requires an explicit exit",
            ));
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
                block.exit == AssemblyGraphExit::Return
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
        scratch_slots: std::sync::Arc::from(scratch_slots),
        hardware_registers: std::sync::Arc::from(hardware_registers),
        scalar_clause_slots: std::sync::Arc::from(scalar_clause_slots),
        structural_clause_slots: std::sync::Arc::from(structural_clause_slots),
        result_type: if is_tail { lowerer.result_type } else { None },
        blocks: std::sync::Arc::from(lowered_blocks),
        source: asm_source,
    });
    Ok(())
}

fn lower_block_instructions(
    lowerer: &mut BodyLowerer<'_, '_>,
    block: &AuthoredAssemblyBlock,
    raw_labels: &[String],
    register_slots: &[(String, usize, AsmTargetApplicability, AsmRegisterView)],
    zf_slot: Option<usize>,
    flag_slots: Option<&FlagSlots>,
    out: &mut Vec<Statement>,
) -> Checked<AssemblyGraphExit> {
    let mut exit = AssemblyGraphExit::Fallthrough;
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"));
    let u8_ty = ValueType::plain(u8_scalar);
    let u16_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).expect("u16"));
    let u16_ty = ValueType::plain(u16_scalar);
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"));
    let u32_ty = ValueType::plain(u32_scalar);
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
    let u64_ty = ValueType::plain(u64_scalar);
    let bool_type = ValueType::plain(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));

    for instruction in block.instructions.iter() {
        let instr_source = SourceOrigin::of(instruction.source_span);
        if exit != AssemblyGraphExit::Fallthrough {
            return Err(reject(
                lowerer.machine_id,
                instr_source,
                "assembly instruction follows a terminating instruction",
            ));
        }
        let mnemonic = instruction
            .mnemonic
            .as_str(lowerer.context.syntax)
            .to_owned();

        // A jump with a parsed target still emits a branch. Zero-instruction
        // transitions are carried separately by the enclosing block.
        if let AssemblyOperands::Transition(target_handle) = instruction.operands {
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
            exit = AssemblyGraphExit::Jump(target_raw);
            continue;
        }

        let AssemblyOperands::Expressions(ref operand_handles) = instruction.operands else {
            unreachable!();
        };

        let Some(AsmCatalogEntry::Contract(mut contract)) = asm_catalog_entry(&mnemonic) else {
            return Err(Unserved::Statement(
                "unsupported authored assembly mnemonic in side-table lowering",
            )
            .at_machine(lowerer.machine_id));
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
                exit = AssemblyGraphExit::Return;
            }
            AsmInstructionShape::JumpState => {
                let target_raw = resolve_branch_target(
                    lowerer,
                    operand_handles,
                    raw_labels,
                    "jump",
                    "jump",
                    instr_source,
                )?;
                exit = AssemblyGraphExit::Jump(target_raw);
            }
            AsmInstructionShape::JumpZeroFlag { when_set } => {
                let target_raw = resolve_branch_target(
                    lowerer,
                    operand_handles,
                    raw_labels,
                    "zero-flag branch",
                    "branch",
                    instr_source,
                )?;
                let zf = zf_slot.expect("zf slot allocated when JumpZeroFlag is present");
                exit = AssemblyGraphExit::ZeroFlag {
                    zf_slot: zf,
                    target: target_raw,
                    when_set,
                };
            }
            AsmInstructionShape::RegisterMove | AsmInstructionShape::MemoryTransfer(_) => {
                let [first, second] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires two operands"),
                    ));
                };
                let (destination_handle, source_handle) = match contract.shape {
                    AsmInstructionShape::MemoryTransfer(AsmMemoryTransferKind::Store) => {
                        (*second, *first)
                    }
                    _ => (*first, *second),
                };
                check_no_zf_write(lowerer, destination_handle, instr_source)?;
                if contract.shape == AsmInstructionShape::RegisterMove {
                    check_operand_targets(
                        lowerer,
                        &mut contract.target,
                        &[destination_handle, source_handle],
                        instr_source,
                    )?;
                }
                let destination_expression = lowerer.lower_expression(destination_handle)?;
                let mut src_expr = lowerer.lower_expression(source_handle)?;
                if let Some(dest_ty) = destination_expression.result
                    && src_expr.result != Some(dest_ty)
                {
                    lowerer.coerce_literal_expression(source_handle, &mut src_expr, dest_ty);
                }
                emit_assignment(lowerer, destination_expression, src_expr, instr_source, out);
            }
            AsmInstructionShape::Add
            | AsmInstructionShape::Subtract
            | AsmInstructionShape::SubtractThreeOperand
            | AsmInstructionShape::Compare
            | AsmInstructionShape::Test => {
                let three_operand = contract.shape == AsmInstructionShape::SubtractThreeOperand;
                let (destination_handle, left_handle, right_handle) = if three_operand {
                    let [destination, left, right] = operand_handles.as_ref() else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("assembly `{mnemonic}` requires three operands"),
                        ));
                    };
                    (*destination, *left, *right)
                } else {
                    let [destination, right] = operand_handles.as_ref() else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("assembly `{mnemonic}` requires two operands"),
                        ));
                    };
                    (*destination, *destination, *right)
                };
                check_no_zf_write(lowerer, destination_handle, instr_source)?;
                let destination_register = validate_modeled_register(
                    lowerer,
                    destination_handle,
                    &mnemonic,
                    instr_source,
                )?;
                let left_register = if three_operand {
                    let lr =
                        validate_modeled_register(lowerer, left_handle, &mnemonic, instr_source)?;
                    if lr != destination_register {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("{mnemonic} requires a modeled 32-bit register left input"),
                        ));
                    }
                    lr
                } else {
                    destination_register
                };
                check_operand_targets(
                    lowerer,
                    &mut contract.target,
                    &[destination_handle, left_handle, right_handle],
                    instr_source,
                )?;
                validate_arithmetic_source(
                    lowerer,
                    right_handle,
                    left_register,
                    &mnemonic,
                    instr_source,
                )?;

                let left_expression = lowerer.lower_expression(left_handle)?;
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
                        value: left_expression.clone(),
                    });
                    out.push(Statement::Bind {
                        slot: fs.sub_right,
                        value: right_expr.clone(),
                    });
                }

                let result_expression = match producer {
                    FlagProducer::Subtract => strict_bin(
                        Strict::Subtract,
                        Some(Policy::Wrapping),
                        left_expression,
                        right_expr,
                        u32_ty,
                        instr_source,
                    ),
                    FlagProducer::Add => strict_bin(
                        Strict::Add,
                        Some(Policy::Wrapping),
                        left_expression,
                        right_expr,
                        u32_ty,
                        instr_source,
                    ),
                    FlagProducer::BitwiseAnd => match (&left_expression.kind, &right_expr.kind) {
                        (ExpressionKind::Slot(left_slot), ExpressionKind::Slot(right_slot))
                            if left_slot == right_slot =>
                        {
                            left_expression
                        }
                        _ => strict_bin(
                            Strict::BitwiseAnd,
                            None,
                            left_expression,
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
                        value: result_expression,
                    });
                    cmp_slot
                } else {
                    let destination_expression = lowerer.lower_expression(destination_handle)?;
                    let ExpressionKind::Slot(dst_slot) = destination_expression.kind else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!("{mnemonic} requires a modeled register destination"),
                        ));
                    };
                    out.push(Statement::Bind {
                        slot: dst_slot,
                        value: result_expression,
                    });
                    dst_slot
                };

                if let Some(zf) = zf_slot {
                    let zero_cmp = strict_bin(
                        Strict::Equal,
                        None,
                        slot_expr(result_slot, u32_ty, instr_source),
                        u32_literal(0, instr_source),
                        bool_type,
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
                    let msg =
                        "dmb requires an explicit supported full-system option: ld, st, or sy";
                    let [opt_handle] = operand_handles.as_ref() else {
                        return Err(reject(lowerer.machine_id, instr_source, msg));
                    };
                    let Some(opt_str) = bare_identifier(lowerer.context.syntax, *opt_handle) else {
                        return Err(reject(lowerer.machine_id, instr_source, msg));
                    };
                    AsmFenceKind::from_aarch64_option(opt_str)
                        .ok_or_else(|| reject(lowerer.machine_id, instr_source, msg))?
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
                    return Err(
                        Unserved::Statement("unknown memory fence register operation")
                            .at_machine(lowerer.machine_id),
                    );
                };
                push_register_access(out, operation, &[], None, None, None, instr_source);
            }
            AsmInstructionShape::SchedulingHint(kind) => {
                if !operand_handles.is_empty() {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` takes no operands"),
                    ));
                }
                match kind {
                    AsmSchedulingHintKind::Nop => {
                        push_register_access(
                            out,
                            AsmRegisterOperation::CpuNop,
                            &[],
                            None,
                            None,
                            None,
                            instr_source,
                        );
                    }
                    AsmSchedulingHintKind::SpinPause => {
                        push_register_access(
                            out,
                            AsmRegisterOperation::CpuPause,
                            &[],
                            None,
                            None,
                            None,
                            instr_source,
                        );
                    }
                    AsmSchedulingHintKind::Yield
                    | AsmSchedulingHintKind::WaitForEvent
                    | AsmSchedulingHintKind::WaitForInterrupt
                    | AsmSchedulingHintKind::SendEvent
                    | AsmSchedulingHintKind::SendEventLocal => {}
                }
            }
            AsmInstructionShape::TimeStampCounterRead => {
                let [destination_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `rdtsc` requires a single destination operand",
                    ));
                };
                let Some(operation) = AsmRegisterOperation::from_intrinsic_name("asm#rdtsc") else {
                    return Err(Unserved::Statement("missing asm#rdtsc register operation")
                        .at_machine(lowerer.machine_id));
                };
                let raw_tsc =
                    register_access_expr(operation, &[], None, None, u64_ty, instr_source);
                let destination_expression = lowerer.lower_expression(*destination_handle)?;
                emit_assignment(lowerer, destination_expression, raw_tsc, instr_source, out);
            }
            AsmInstructionShape::FlagsSnapshot => {
                let [destination_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `pushfq` requires a single destination operand",
                    ));
                };
                let Some(operation) = AsmRegisterOperation::from_intrinsic_name("asm#pushfq")
                else {
                    return Err(Unserved::Statement("missing asm#pushfq register operation")
                        .at_machine(lowerer.machine_id));
                };
                let raw_env =
                    register_access_expr(operation, &[], None, None, u64_ty, instr_source);
                let destination_expression = lowerer.lower_expression(*destination_handle)?;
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
                        destination_expression,
                        slot_expr(fs.flags_snapshot, u64_ty, instr_source),
                        instr_source,
                        out,
                    );
                } else {
                    emit_assignment(lowerer, destination_expression, raw_env, instr_source, out);
                }
            }
            AsmInstructionShape::FlagsRestore => {
                let [source_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `popfq` requires a single saved-flags place operand",
                    ));
                };
                let is_place = matches!(
                    lowerer
                        .context
                        .syntax
                        .expressions
                        .expression(*source_handle),
                    ExpressionNode::Name {
                        application: None,
                        ..
                    } | ExpressionNode::Member(_)
                        | ExpressionNode::Indexed(_)
                ) || matches!(
                    lowerer.context.syntax.expressions.expression(*source_handle),
                    ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference
                );
                if !is_place {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "asm instruction `popfq` requires a saved-flags `u64` place, not a literal or computed value",
                    ));
                }
                let src_expr = lowerer.lower_expression(*source_handle)?;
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
                    return Err(Unserved::Statement("missing asm#popfq register operation")
                        .at_machine(lowerer.machine_id));
                };
                push_register_access(
                    out,
                    operation,
                    &[src_expr],
                    None,
                    source_service,
                    service,
                    instr_source,
                );
            }
            AsmInstructionShape::FxState(operation) => {
                let (operand, access) = extract_borrowed_byte_array(
                    lowerer,
                    operand_handles,
                    &mnemonic,
                    512,
                    "buffer loan",
                    operation.writes_operand(),
                    instr_source,
                )?;
                out.push(Statement::FxState {
                    operation,
                    operand,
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
                let destination_expression = lowerer.lower_expression(operand_handles[0])?;
                let mut operands = Vec::with_capacity(primitive.inputs());
                for &input_handle in &operand_handles[1..1 + primitive.inputs()] {
                    let input_expression = lowerer.lower_expression(input_handle)?;
                    let borrowed_input =
                        if matches!(input_expression.kind, ExpressionKind::Borrow { .. }) {
                            input_expression
                        } else {
                            let input_result = input_expression.result;
                            Expression::new(
                                ExpressionKind::Borrow {
                                    access: language_core::ReferenceAccess::Shared,
                                    place: std::sync::Arc::new(input_expression),
                                    window: None,
                                    home: None,
                                },
                                input_result,
                                instr_source,
                            )
                        };
                    operands.push(borrowed_input);
                }
                let mut indices = Vec::with_capacity(primitive.immediates());
                let max_imm = crate::read::Program::packed_integer_immediate_limit(primitive);
                for &imm_handle in &operand_handles[1 + primitive.inputs()..] {
                    let immediate_expression = lowerer.lower_expression(imm_handle)?;
                    let imm_value = match immediate_expression.kind {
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
                let packed_expression = Expression::new(
                    ExpressionKind::PackedInteger {
                        obligations: std::sync::Arc::from(obligations),
                        operation,
                        operands: std::sync::Arc::from(operands),
                    },
                    destination_expression.result,
                    instr_source,
                );
                emit_assignment(
                    lowerer,
                    destination_expression,
                    packed_expression,
                    instr_source,
                    out,
                );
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
                let port_expression = coerce_scalar_width(
                    lowerer,
                    *port_handle,
                    u16_scalar,
                    u16_ty,
                    "u16",
                    instr_source,
                )?;
                let value_expression = coerce_scalar_width(
                    lowerer,
                    *val_handle,
                    val_scalar,
                    val_ty,
                    val_name,
                    instr_source,
                )?;
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                push_register_access(
                    out,
                    operation,
                    &[port_expression, value_expression],
                    None,
                    source_service,
                    service,
                    instr_source,
                );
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
                let [destination_handle, port_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires destination and port operands"),
                    ));
                };
                check_no_zf_write(lowerer, *destination_handle, instr_source)?;
                let destination_expression = lowerer.lower_expression(*destination_handle)?;
                if destination_expression.result.and_then(ValueType::scalar) != Some(dst_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!(
                            "assembly `{mnemonic}` destination operand must have type `{dst_name}`"
                        ),
                    ));
                }
                let port_expression = coerce_scalar_operand(
                    lowerer,
                    *port_handle,
                    u16_scalar,
                    u16_ty,
                    &format!("assembly `{mnemonic}` port operand must have type `u16`"),
                    instr_source,
                )?;
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let read_expression = register_access_expr(
                    operation,
                    &[port_expression],
                    source_service,
                    service,
                    dst_ty,
                    instr_source,
                );
                emit_read_with_clobbers(
                    lowerer,
                    destination_expression,
                    read_expression,
                    register_slots,
                    contract.clobbers,
                    instr_source,
                    out,
                );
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
                    ExpressionKind::Integer(IntegerValue::Unsigned(unsigned_value)) => {
                        u8::try_from(unsigned_value).ok()
                    }
                    ExpressionKind::Integer(IntegerValue::Signed(signed_value))
                        if signed_value >= 0 =>
                    {
                        u8::try_from(signed_value).ok()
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
                push_register_access(
                    out,
                    AsmRegisterOperation::SoftwareInterrupt(vector),
                    &[],
                    None,
                    source_service,
                    service,
                    instr_source,
                );
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::InterruptControl(_)
            | AsmInstructionShape::Halt
            | AsmInstructionShape::SwapGsBase => {
                let (operation, err_msg) = match contract.shape {
                    AsmInstructionShape::InterruptControl(kind) => (
                        AsmRegisterOperation::InterruptControl(kind),
                        format!("assembly `{mnemonic}` takes no operands"),
                    ),
                    AsmInstructionShape::Halt => (
                        AsmRegisterOperation::ProcessorHalt,
                        "assembly `hlt` takes no operands".to_owned(),
                    ),
                    _ => (
                        AsmRegisterOperation::SwapGsBase,
                        "assembly `swapgs` takes no operands".to_owned(),
                    ),
                };
                if !operand_handles.is_empty() {
                    return Err(reject(lowerer.machine_id, instr_source, err_msg));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                push_register_access(
                    out,
                    operation,
                    &[],
                    None,
                    source_service,
                    service,
                    instr_source,
                );
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::MsrRead => {
                let [destination_handle, index_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `rdmsr` requires destination and MSR index operands",
                    ));
                };
                check_no_zf_write(lowerer, *destination_handle, instr_source)?;
                let destination_expression = lowerer.lower_expression(*destination_handle)?;
                if destination_expression.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `rdmsr` destination operand must have type `u64`",
                    ));
                }
                let index_expression = coerce_scalar_operand(
                    lowerer,
                    *index_handle,
                    u32_scalar,
                    u32_ty,
                    "assembly `rdmsr` index operand must have type `u32`",
                    instr_source,
                )?;
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let read_expression = register_access_expr(
                    AsmRegisterOperation::ModelSpecificRead,
                    &[index_expression],
                    source_service,
                    service,
                    u64_ty,
                    instr_source,
                );
                emit_read_with_clobbers(
                    lowerer,
                    destination_expression,
                    read_expression,
                    register_slots,
                    contract.clobbers,
                    instr_source,
                    out,
                );
            }
            AsmInstructionShape::MsrWrite => {
                let [index_handle, val_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "assembly `wrmsr` requires MSR index and value operands",
                    ));
                };
                let index_expression = coerce_scalar_operand(
                    lowerer,
                    *index_handle,
                    u32_scalar,
                    u32_ty,
                    "assembly `wrmsr` index operand must have type `u32`",
                    instr_source,
                )?;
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
                                && let syntax_trees::item::Item::Machine(machine) =
                                    lowerer.context.syntax.items.item(item_handle)
                                && machine.name.as_str(lowerer.context.syntax) == name
                            {
                                Some(plan.machine_id)
                            } else {
                                None
                            }
                        })
                    });
                if let Some(target_machine) = entry_target {
                    push_register_access(
                        out,
                        AsmRegisterOperation::ModelSpecificEntryWrite,
                        &[index_expression],
                        Some(target_machine),
                        source_service,
                        service,
                        instr_source,
                    );
                } else {
                    let value_expression = coerce_scalar_operand(
                        lowerer,
                        *val_handle,
                        u64_scalar,
                        u64_ty,
                        "assembly `wrmsr` value operand must have type `u64`",
                        instr_source,
                    )?;
                    push_register_access(
                        out,
                        AsmRegisterOperation::ModelSpecificWrite,
                        &[index_expression, value_expression],
                        None,
                        source_service,
                        service,
                        instr_source,
                    );
                }
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::ControlRegisterRead(_)
            | AsmInstructionShape::SystemRegisterRead(_) => {
                let sys_register = match contract.shape {
                    AsmInstructionShape::ControlRegisterRead(control_reg) => {
                        language_core::inline_assembly::AsmSystemRegister::Control(control_reg)
                    }
                    AsmInstructionShape::SystemRegisterRead(sys_register) => sys_register,
                    _ => {
                        return Err(Unserved::Statement("invalid system register read shape")
                            .at_machine(lowerer.machine_id));
                    }
                };
                let [destination_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires a single destination operand"),
                    ));
                };
                check_no_zf_write(lowerer, *destination_handle, instr_source)?;
                let destination_expression = lowerer.lower_expression(*destination_handle)?;
                if destination_expression.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` destination operand must have type `u64`"),
                    ));
                }
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                let read_expression = register_access_expr(
                    AsmRegisterOperation::SystemRead(sys_register),
                    &[],
                    source_service,
                    service,
                    u64_ty,
                    instr_source,
                );
                emit_read_with_clobbers(
                    lowerer,
                    destination_expression,
                    read_expression,
                    register_slots,
                    contract.clobbers,
                    instr_source,
                    out,
                );
            }
            AsmInstructionShape::ControlRegisterWrite(_)
            | AsmInstructionShape::SystemRegisterWrite(_) => {
                let sys_register = match contract.shape {
                    AsmInstructionShape::ControlRegisterWrite(control_reg) => {
                        language_core::inline_assembly::AsmSystemRegister::Control(control_reg)
                    }
                    AsmInstructionShape::SystemRegisterWrite(sys_register) => sys_register,
                    _ => {
                        return Err(Unserved::Statement("invalid system register write shape")
                            .at_machine(lowerer.machine_id));
                    }
                };
                let [source_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires a single source operand"),
                    ));
                };
                let src_expr = coerce_scalar_operand(
                    lowerer,
                    *source_handle,
                    u64_scalar,
                    u64_ty,
                    &format!("assembly `{mnemonic}` source operand must have type `u64`"),
                    instr_source,
                )?;
                let (source_service, service) =
                    resolve_asm_authority(lowerer, contract.required_authority, instr_source)?;
                push_register_access(
                    out,
                    AsmRegisterOperation::SystemWrite(sys_register),
                    &[src_expr],
                    None,
                    source_service,
                    service,
                    instr_source,
                );
                emit_register_clobbers(register_slots, contract.clobbers, None, out);
            }
            AsmInstructionShape::GlobalDescriptorTable(operation) => {
                let (operand, access) = extract_borrowed_byte_array(
                    lowerer,
                    operand_handles,
                    &mnemonic,
                    10,
                    "[u8; 10] descriptor borrow",
                    operation.writes_operand(),
                    instr_source,
                )?;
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
                    operand,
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
                let u64_err = format!("assembly `{mnemonic}` scalar operand must have type `u64`");
                let lower_u64 = |lowerer: &mut BodyLowerer<'_, '_>, handle: ExpressionHandle| {
                    coerce_scalar_operand(
                        lowerer,
                        handle,
                        u64_scalar,
                        u64_ty,
                        &u64_err,
                        instr_source,
                    )
                };
                let lower_array_borrow =
                    |lowerer: &mut BodyLowerer<'_, '_>,
                     operand_handle: ExpressionHandle,
                     count: u64,
                     label: &str|
                     -> Checked<(Expression, ReferenceAccess)> {
                        let expr = lowerer.lower_expression(operand_handle)?;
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
                        Ok((std::sync::Arc::unwrap_or_clone(place), access))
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
                    operands: std::sync::Arc::from(operands),
                    frame,
                    restored_registers,
                    source_machine_control,
                    machine_control,
                    source_interrupt_control,
                    interrupt_control,
                    source: instr_source,
                });
                exit = AssemblyGraphExit::PrivilegeExit;
            }
            _ => {
                return Err(Unserved::Statement(
                    "unsupported authored assembly instruction in side-table lowering",
                )
                .at_machine(lowerer.machine_id));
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
    Ok(exit)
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
    let widen = |expr: Expression| {
        Expression::new(
            ExpressionKind::Cast(std::sync::Arc::new(expr)),
            Some(u64_ty),
            source,
        )
    };
    let masked_shift = |operand: Expression, mask: u64, shift: u64| {
        let masked = strict_bin(
            Strict::BitwiseAnd,
            None,
            operand,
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
    target_expression: Expression,
    value: Expression,
    source: SourceOrigin,
    out: &mut Vec<Statement>,
) {
    if let ExpressionKind::Slot(slot) = target_expression.kind {
        if lowerer.scope.is_borrowed(slot) || lowerer.scope.is_homed(slot) {
            let slot_home = if lowerer.scope.is_homed(slot)
                && let Some(ValueType::Scalar(scalar, qualification)) = target_expression.result
            {
                Some(lowerer.context.scalar_home_identity(scalar, qualification))
            } else {
                None
            };
            out.push(Statement::Store {
                slot_home,
                destination: target_expression,
                value,
                source,
            });
        } else {
            out.push(Statement::Bind { slot, value });
        }
    } else {
        out.push(Statement::Store {
            slot_home: None,
            destination: target_expression,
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
        Some(ScalarType::UnsizedBoolean) => "bool".to_owned(),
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
    let service_id = lowerer
        .context
        .intern_service_key(lowerer.machine_id, key)?;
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
    let service = match authority {
        AsmAuthorityRequirement::None => None,
        AsmAuthorityRequirement::PortIo => Some(resolve_single_asm_service(
            lowerer,
            IntrinsicService::PortIo,
            source,
        )?),
        AsmAuthorityRequirement::MachineOwner => Some(resolve_single_asm_service(
            lowerer,
            IntrinsicService::MachineControl,
            source,
        )?),
        AsmAuthorityRequirement::MachineAndInterruptControl
        | AsmAuthorityRequirement::IdtControl => {
            Some(resolve_asm_dual_authority(lowerer, source)?.0)
        }
    };
    Ok(service.unzip())
}

fn check_no_zf_write(
    lowerer: &BodyLowerer<'_, '_>,
    destination_handle: ExpressionHandle,
    source: SourceOrigin,
) -> Checked<()> {
    if bare_identifier(lowerer.context.syntax, destination_handle) == Some("zf") {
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
    for &operand in operands {
        if let Some(name) = bare_identifier(lowerer.context.syntax, operand)
            && let Some((_, register_target, _)) = scratch_register(name)
        {
            *contract_target = contract_target.intersect(register_target).ok_or_else(|| {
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
    let Some((_, register_target, _)) =
        bare_identifier(lowerer.context.syntax, handle).and_then(scratch_register)
    else {
        return Err(reject(
            lowerer.machine_id,
            source,
            format!("{mnemonic} requires a modeled 32-bit register destination"),
        ));
    };
    Ok(register_target)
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
    scalar_names: &'a [(std::sync::Arc<str>, ValueId, ScalarType)],
    structural_names: &'a [(std::sync::Arc<str>, PlaceId, ValueType)],
}

fn lower_asm_proposition(
    lowerer: &BodyLowerer<'_, '_>,
    env: &AssemblyClauseEnv<'_>,
    handle: ExpressionHandle,
    source: SourceOrigin,
) -> Checked<Proposition> {
    let expression = lowerer.context.syntax.expressions.expression(handle);
    match expression {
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
                let (left, left_type) =
                    lower_asm_scalar_term(lowerer, env, bin.left, None, source)?;
                let (right, _) =
                    lower_asm_scalar_term(lowerer, env, bin.right, Some(left_type), source)?;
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
            _ => Err(Unserved::Statement(
                "unsupported binary proposition in authored assembly clause",
            )
            .at_machine(lowerer.machine_id)),
        },
        _ => Err(
            Unserved::Statement("unsupported proposition form in authored assembly clause")
                .at_machine(lowerer.machine_id),
        ),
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
        .find(|(formal, ..)| formal.as_ref() == name)?;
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
    let expression = lowerer.context.syntax.expressions.expression(handle);
    match expression {
        ExpressionNode::Integer(literal) => {
            let integer_type = match hint {
                Some(ScalarType::Integer(ty)) => ty,
                _ => u64_int,
            };
            let raw = if let Some(unsigned_value) = literal.value_u64() {
                bignum::BigInt::from(unsigned_value)
            } else if let Some(signed_value) = literal.value_i64() {
                bignum::BigInt::from(signed_value)
            } else {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    "assembly clause integer literal out of range",
                ));
            };
            let term = ScalarTerm::integer_literal(integer_type, raw).map_err(|_| {
                reject(
                    lowerer.machine_id,
                    source,
                    "assembly clause integer literal out of range for target type",
                )
            })?;
            Ok((term, ScalarType::Integer(integer_type)))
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
                if let Some(&(_, value_id, scalar_type)) = env
                    .scalar_names
                    .iter()
                    .find(|(entry_name, _, _)| entry_name.as_ref() == name)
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
                let integer_type = match hint {
                    Some(ScalarType::Integer(ty)) => ty,
                    _ => u64_int,
                };
                let raw = match const_val {
                    prepared_source::side_table::PreparedConstValue::Uint(unsigned_value) => {
                        Some(bignum::BigInt::from(unsigned_value))
                    }
                    prepared_source::side_table::PreparedConstValue::Int(signed_value) => {
                        Some(bignum::BigInt::from(signed_value))
                    }
                    _ => None,
                };
                if let Some(raw) = raw {
                    let term = ScalarTerm::integer_literal(integer_type, raw).map_err(|_| {
                        reject(
                            lowerer.machine_id,
                            source,
                            "assembly clause constant out of range for target type",
                        )
                    })?;
                    return Ok((term, ScalarType::Integer(integer_type)));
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
                assembly_field_place(&lowerer.context, env, handle)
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
                && let Some(&(_, place_id, val_ty)) = env
                    .structural_names
                    .iter()
                    .find(|(entry_name, _, _)| entry_name.as_ref() == name)
                && let Some(ScalarType::Integer(integer_type)) = val_ty.scalar()
            {
                return Ok((
                    ScalarTerm::IntegerField {
                        version: ContentPlaceVersion::Current,
                        root: place_id,
                        path: Vec::<CanonicalStructuralPathSegment>::new(),
                        scalar_type: integer_type,
                    },
                    ScalarType::Integer(integer_type),
                ));
            }
            Err(reject(
                lowerer.machine_id,
                source,
                "assembly block clause dereference must name a borrowed scalar formal",
            ))
        }
        ExpressionNode::Binary(bin) => {
            let (left, left_type) = lower_asm_scalar_term(lowerer, env, bin.left, hint, source)?;
            let (right, _) =
                lower_asm_scalar_term(lowerer, env, bin.right, Some(left_type), source)?;
            let ScalarType::Integer(integer_type) = left_type else {
                return Err(reject(
                    lowerer.machine_id,
                    source,
                    "assembly block clause binary term requires integer operands",
                ));
            };
            let built = match bin.operator {
                BinaryOperator::Add => ScalarTerm::exact_integer_add(integer_type, left, right),
                BinaryOperator::Subtract => {
                    ScalarTerm::exact_integer_subtract(integer_type, left, right)
                }
                BinaryOperator::Multiply => {
                    ScalarTerm::exact_integer_multiply(integer_type, left, right)
                }
                BinaryOperator::Divide => {
                    ScalarTerm::exact_integer_divide(integer_type, left, right)
                }
                BinaryOperator::Modulo => {
                    ScalarTerm::exact_integer_remainder(integer_type, left, right)
                }
                BinaryOperator::BitwiseAnd => {
                    ScalarTerm::integer_bitwise_and(integer_type, left, right)
                }
                BinaryOperator::BitwiseOr => {
                    ScalarTerm::integer_bitwise_or(integer_type, left, right)
                }
                BinaryOperator::BitwiseXor => {
                    ScalarTerm::integer_bitwise_xor(integer_type, left, right)
                }
                BinaryOperator::ShiftLeft => {
                    ScalarTerm::exact_integer_shift_left(integer_type, integer_type, left, right)
                }
                BinaryOperator::ShiftRight => {
                    ScalarTerm::exact_integer_shift_right(integer_type, integer_type, left, right)
                }
                _ => {
                    return Err(Unserved::Statement(
                        "unsupported binary term in authored assembly clause",
                    )
                    .at_machine(lowerer.machine_id));
                }
            };
            let term = built.map_err(|_| {
                reject(
                    lowerer.machine_id,
                    source,
                    "invalid binary integer term in authored assembly clause",
                )
            })?;
            Ok((term, ScalarType::Integer(integer_type)))
        }
        _ => Err(
            Unserved::Statement("unsupported scalar term in authored assembly clause")
                .at_machine(lowerer.machine_id),
        ),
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
    scratch_register_names: &mut Vec<String>,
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
                if scratch_register(name).is_some()
                    && !scratch_register_names
                        .iter()
                        .any(|existing| existing == name)
                {
                    scratch_register_names.push(name.to_owned());
                }
            }
        }
        ExpressionNode::Unary(unary) => {
            collect_scratch_register_names(syntax, unary.operand, scratch_register_names)
        }
        ExpressionNode::Binary(bin) => {
            collect_scratch_register_names(syntax, bin.left, scratch_register_names);
            collect_scratch_register_names(syntax, bin.right, scratch_register_names);
        }
        ExpressionNode::Cast(cast_handle) => collect_scratch_register_names(
            syntax,
            syntax.expressions.cast(*cast_handle).value,
            scratch_register_names,
        ),
        ExpressionNode::Member(member_handle) => collect_scratch_register_names(
            syntax,
            syntax.expressions.member(*member_handle).receiver,
            scratch_register_names,
        ),
        ExpressionNode::Indexed(indexed) => {
            collect_scratch_register_names(syntax, indexed.collection, scratch_register_names);
            collect_scratch_register_names(syntax, indexed.index, scratch_register_names);
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Call(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
}

fn resolve_branch_target(
    lowerer: &BodyLowerer<'_, '_>,
    operand_handles: &[ExpressionHandle],
    raw_labels: &[String],
    operand_kind: &str,
    unknown_kind: &str,
    instruction_source: SourceOrigin,
) -> Checked<usize> {
    let [target_handle] = operand_handles else {
        return Err(reject(
            lowerer.machine_id,
            instruction_source,
            format!("assembly {operand_kind} requires a single target label"),
        ));
    };
    let Some(label_name) = bare_identifier(lowerer.context.syntax, *target_handle) else {
        return Err(reject(
            lowerer.machine_id,
            instruction_source,
            format!("assembly {operand_kind} requires a target block label"),
        ));
    };
    raw_labels
        .iter()
        .position(|label| label == label_name)
        .ok_or_else(|| {
            reject(
                lowerer.machine_id,
                instruction_source,
                format!("assembly {unknown_kind} names unknown block `{label_name}`"),
            )
        })
}

fn push_register_access(
    out: &mut Vec<Statement>,
    operation: AsmRegisterOperation,
    inputs: &[Expression],
    entry_target: Option<semantic_vocabulary::MachineId>,
    source_service: Option<ServiceReachId>,
    service: Option<semantic_vocabulary::ServiceId>,
    source: SourceOrigin,
) {
    out.push(Statement::RegisterAccess {
        operation,
        inputs: std::sync::Arc::from(inputs),
        entry_target,
        source_service,
        service,
        source,
    });
}

fn register_access_expr(
    operation: AsmRegisterOperation,
    inputs: &[Expression],
    source_service: Option<ServiceReachId>,
    service: Option<semantic_vocabulary::ServiceId>,
    result: ValueType,
    source: SourceOrigin,
) -> Expression {
    Expression::new(
        ExpressionKind::RegisterAccess {
            operation,
            inputs: std::sync::Arc::from(inputs),
            source_service,
            service,
        },
        Some(result),
        source,
    )
}

fn emit_read_with_clobbers(
    lowerer: &mut BodyLowerer<'_, '_>,
    destination_expression: Expression,
    read_expression: Expression,
    register_slots: &[(String, usize, AsmTargetApplicability, AsmRegisterView)],
    clobbers: &[&str],
    instruction_source: SourceOrigin,
    out: &mut Vec<Statement>,
) {
    let destination_slot = match destination_expression.kind {
        ExpressionKind::Slot(slot) => Some(slot),
        _ => None,
    };
    emit_assignment(
        lowerer,
        destination_expression,
        read_expression,
        instruction_source,
        out,
    );
    emit_register_clobbers(register_slots, clobbers, destination_slot, out);
}

fn coerce_scalar_width(
    lowerer: &mut BodyLowerer<'_, '_>,
    handle: ExpressionHandle,
    expected: ScalarType,
    value_type: ValueType,
    expected_name: &'static str,
    instruction_source: SourceOrigin,
) -> Checked<Expression> {
    let mut expr = lowerer.lower_expression(handle)?;
    if expr.result.and_then(ValueType::scalar) != Some(expected)
        && is_untyped_integer_literal(lowerer.context.syntax, handle)
    {
        lowerer.coerce_literal_expression(handle, &mut expr, value_type);
    }
    if expr.result.and_then(ValueType::scalar) != Some(expected) {
        return Err(reject_scalar_width(
            lowerer.machine_id,
            instruction_source,
            expr.result.and_then(ValueType::scalar),
            expected_name,
        ));
    }
    Ok(expr)
}

fn coerce_scalar_operand(
    lowerer: &mut BodyLowerer<'_, '_>,
    handle: ExpressionHandle,
    expected: ScalarType,
    value_type: ValueType,
    error_message: &str,
    instruction_source: SourceOrigin,
) -> Checked<Expression> {
    let mut expr = lowerer.lower_expression(handle)?;
    if expr.result.and_then(ValueType::scalar) != Some(expected) {
        lowerer.coerce_literal_expression(handle, &mut expr, value_type);
    }
    if expr.result.and_then(ValueType::scalar) != Some(expected) {
        return Err(reject(
            lowerer.machine_id,
            instruction_source,
            error_message,
        ));
    }
    Ok(expr)
}

fn extract_borrowed_byte_array(
    lowerer: &mut BodyLowerer<'_, '_>,
    operand_handles: &[ExpressionHandle],
    mnemonic: &str,
    byte_count: u64,
    arity_desc: &str,
    writes_operand: bool,
    instruction_source: SourceOrigin,
) -> Checked<(Expression, language_core::ReferenceAccess)> {
    use language_core::ReferenceAccess;
    let [handle] = operand_handles else {
        return Err(reject(
            lowerer.machine_id,
            instruction_source,
            format!("{mnemonic} requires one {arity_desc}"),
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
            instruction_source,
            format!("{mnemonic} requires a borrowed [u8; {byte_count}] place"),
        ));
    };
    let valid_access = if writes_operand {
        matches!(
            access,
            ReferenceAccess::Mutable | ReferenceAccess::WriteOnly
        )
    } else {
        access == ReferenceAccess::Shared
    };
    if !valid_access || !assembly_array_matches(lowerer, &place, byte_count, 8) {
        let qualifier = if writes_operand {
            "a writable"
        } else {
            "a shared"
        };
        return Err(reject(
            lowerer.machine_id,
            instruction_source,
            format!("{mnemonic} requires {qualifier} [u8; {byte_count}]"),
        ));
    }
    Ok((std::sync::Arc::unwrap_or_clone(place), access))
}

fn slot_expr(slot: usize, value_type: ValueType, source: SourceOrigin) -> Expression {
    Expression::new(ExpressionKind::Slot(slot), Some(value_type), source)
}

fn unsigned_literal(bits: u16, value: u64, source: SourceOrigin) -> Expression {
    let integer_type = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, bits).expect("valid unsigned width"),
    ));
    Expression::new(
        ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(value))),
        Some(integer_type),
        source,
    )
}

fn u32_literal(value: u64, source: SourceOrigin) -> Expression {
    unsigned_literal(32, value, source)
}

fn u64_literal(value: u64, source: SourceOrigin) -> Expression {
    unsigned_literal(64, value, source)
}

fn strict_bin(
    operation: Strict,
    policy: Option<Policy>,
    left: Expression,
    right: Expression,
    result: ValueType,
    source: SourceOrigin,
) -> Expression {
    Expression::new(
        ExpressionKind::Strict {
            operation,
            policy,
            left: std::sync::Arc::new(left),
            right: std::sync::Arc::new(right),
        },
        Some(result),
        source,
    )
}
