// Support for `side_table_lowering`: lowers checked `asm machine` bodies
// (`StatementNode::AuthoredAssembly`), modeled registers, arithmetic flag
// materialization, and block contracts into `Statement::AssemblyGraph`.

use arena::Handle;
use language_core::inline_assembly::{
    AsmAuthorityRequirement, AsmCatalogEntry, AsmFenceKind, AsmFlagsDataFlow,
    AsmInstructionContract, AsmInstructionShape, AsmMemoryTransferKind, AsmRegisterOperation,
    AsmRegisterView, AsmSchedulingHintKind, AsmTargetApplicability, AsmTimingStateKind, CarryChain,
    FlagEffects, FlagTest, IndexMode, ProductForm, TransformInputs, WordOperands, WordOperation,
    WordTransform, resolve_asm_form, scratch_register,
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

#[path = "register_bank.rs"]
mod register_bank;
#[path = "word_atomic.rs"]
mod word_atomic;
#[path = "word_divide.rs"]
mod word_divide;
#[path = "word_flags.rs"]
mod word_flags;
#[path = "word_memory.rs"]
mod word_memory;
#[path = "word_product.rs"]
mod word_product;
#[path = "word_transform.rs"]
mod word_transform;
use register_bank::{RegisterBank, cast_word, view_of, word_type};
use word_flags::{ArithmeticResult, Chains};

struct FlagSlots {
    flags: usize, // Materialized x86_64 RFLAGS arithmetic bits (CF/PF/AF/ZF/SF/OF, mask `0x8d5`).
    flags_mask: usize, // Bitmask of arithmetic flag bits currently defined (`0` until first producer, then `0x8d5`).
    flags_env: usize, // Raw `pushfq` environment snapshot before overlaying modeled arithmetic flags.
    flags_snapshot: usize, // Merged RFLAGS image written to the `pushfq` destination operand.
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
    // Resolve once in source order. A transition has no instruction form.
    // The same contracts drive flag liveness and lowering.
    let mut contracts = Vec::with_capacity(
        authored
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum(),
    );
    let mut implicit: register_bank::Views =
        [None; language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT];
    let mut chain_inputs = 0;
    let mut has_product = false;
    let mut has_flag_producer = false;
    let mut has_zero_branch = false;
    let mut has_flags_snapshot = false;
    let mut has_block_clauses = !authored.requires.is_empty() || !authored.ensures.is_empty();
    for block in authored.blocks.iter() {
        if !block.requires.is_empty() || !block.ensures.is_empty() {
            has_block_clauses = true;
        }
        for instruction in block.instructions.iter() {
            if let AssemblyOperands::Expressions(ref operands) = instruction.operands {
                let spelling = instruction.mnemonic.as_str(lowerer.context.syntax);
                let Some(AsmCatalogEntry::Contract(contract)) = resolve_asm_form(
                    spelling,
                    Some(operands.len()),
                    operands
                        .last()
                        .and_then(|handle| bare_identifier(lowerer.context.syntax, *handle)),
                ) else {
                    return Err(reject(
                        lowerer.machine_id,
                        SourceOrigin::of(instruction.source_span),
                        format!("unsupported assembly instruction `{spelling}`"),
                    ));
                };
                if let AsmInstructionShape::Arithmetic(form) = contract.shape {
                    chain_inputs |= form.operation.flags(contract.target).reads;
                }
                if let AsmInstructionShape::ConditionalJump { test, .. }
                | AsmInstructionShape::ConditionalMove { test, .. }
                | AsmInstructionShape::ConditionalSelect { test, .. }
                | AsmInstructionShape::ConditionalSet { test, .. } = contract.shape
                {
                    if matches!(
                        contract.shape,
                        AsmInstructionShape::ConditionalJump {
                            test: FlagTest::Zero,
                            ..
                        }
                    ) {
                        has_zero_branch = true;
                    } else {
                        chain_inputs |= test.inputs();
                    }
                    if authored.verbatim
                        && !matches!(
                            contract.shape,
                            AsmInstructionShape::ConditionalJump {
                                test: FlagTest::Zero,
                                ..
                            }
                        )
                    {
                        return Err(reject(
                            lowerer.machine_id,
                            SourceOrigin::of(instruction.source_span),
                            "verbatim assembly requires an exact conditional encoding",
                        ));
                    }
                }
                if let AsmInstructionShape::Atomic(form) = contract.shape
                    && form.result
                        == language_core::inline_assembly::AtomicResult::ReplaceAccumulator
                    && let [_, input] = operands.as_ref()
                    && let Some(view) = view_of(lowerer, *input)
                {
                    register_bank::record_view(&mut implicit, word_product::accumulator(view));
                }
                if let AsmInstructionShape::Product(form) = contract.shape {
                    has_product = true;
                    if matches!(form, ProductForm::Split | ProductForm::Accumulator { .. })
                        && let AssemblyOperands::Expressions(operands) = &instruction.operands
                        && let Some(first) = operands
                            .first()
                            .and_then(|handle| view_of(lowerer, *handle))
                    {
                        register_bank::record_view(
                            &mut implicit,
                            word_product::implicit_data(first),
                        );
                        if matches!(form, ProductForm::Accumulator { .. }) {
                            register_bank::record_view(
                                &mut implicit,
                                word_product::accumulator(first),
                            );
                        }
                    }
                }
                if let AsmInstructionShape::Divide { .. } = contract.shape {
                    has_product = true;
                    if let AssemblyOperands::Expressions(operands) = &instruction.operands
                        && let Some(first) = operands
                            .first()
                            .and_then(|handle| view_of(lowerer, *handle))
                    {
                        register_bank::record_view(
                            &mut implicit,
                            word_product::implicit_data(first),
                        );
                        register_bank::record_view(&mut implicit, word_product::accumulator(first));
                    }
                }
                if authored.verbatim
                    && matches!(contract.shape, AsmInstructionShape::PackedInteger(_))
                {
                    return Err(reject(
                        lowerer.machine_id,
                        SourceOrigin::of(instruction.source_span),
                        "verbatim assembly requires an exact encoding for packed instructions",
                    ));
                }
                contracts.push(contract);
                match contract.flags_data_flow {
                    AsmFlagsDataFlow::ArithmeticResult => has_flag_producer = true,
                    AsmFlagsDataFlow::SnapshotToOperand => has_flags_snapshot = true,
                    AsmFlagsDataFlow::ConditionalBranch
                    | AsmFlagsDataFlow::RestoreFromOperand
                    | AsmFlagsDataFlow::None => {}
                }
            }
        }
    }

    let register_slots =
        RegisterBank::allocate(lowerer, &authored, implicit, out, &mut scratch_slots)?;
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
    let u64_ty = ValueType::plain(u64_scalar);
    let bool_type = ValueType::plain(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));

    for register in register_slots.iter() {
        lowerer.assembly_target_requirement = lowerer
            .assembly_target_requirement
            .intersect(register.storage.target())
            .ok_or_else(|| {
                reject(
                    lowerer.machine_id,
                    asm_source,
                    "assembly registers require incompatible target architectures",
                )
            })?;
    }

    let chains = Chains::allocate(lowerer, chain_inputs, &mut scratch_slots, out);

    // Arithmetic becomes ordinary Psi operations. They carry the result but
    // cannot certify the original encoding, register assignment or flag write.
    if authored.verbatim
        && (has_product
            || contracts.iter().any(|contract| {
                matches!(
                    contract.shape,
                    AsmInstructionShape::Arithmetic(_)
                        | AsmInstructionShape::Atomic(_)
                        | AsmInstructionShape::Transform(..)
                        | AsmInstructionShape::EffectiveAddress
                        | AsmInstructionShape::MemoryTransfer(_, IndexMode::Pre | IndexMode::Post)
                        | AsmInstructionShape::MemoryTransfer(
                            AsmMemoryTransferKind::LoadPair
                                | AsmMemoryTransferKind::StorePair
                                | AsmMemoryTransferKind::Narrow { .. },
                            IndexMode::Direct
                        )
                )
            }))
    {
        return Err(reject(
            lowerer.machine_id,
            asm_source,
            "verbatim assembly requires an exact encoding for arithmetic instructions",
        ));
    }

    let zf_slot = if has_zero_branch {
        let slot = lowerer.scope.push_local(bool_type, None, "zf".to_owned());
        out.push(Statement::AssemblyRegister { slot });
        scratch_slots.push(slot);
        Some(slot)
    } else {
        None
    };

    let materialize_flags =
        has_flags_snapshot && (has_flag_producer || has_block_clauses || has_zero_branch);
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
        for slot in [flags, flags_mask, flags_env, flags_snapshot] {
            out.push(Statement::AssemblyRegister { slot });
            scratch_slots.push(slot);
        }
        Some(FlagSlots {
            flags,
            flags_mask,
            flags_env,
            flags_snapshot,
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
    for register in register_slots.iter() {
        scalar_clause_slots.push(register.slot);
        let value_id = ValueId::new(scalar_clause_slots.len() as u64).expect("value id");
        scalar_clause_names.push((
            std::sync::Arc::from(register.storage.name()),
            value_id,
            word_type(register.storage.bits())
                .scalar()
                .expect("integer"),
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
    let mut contracts = contracts.into_iter();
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
            let Some(register) = register_slots
                .iter()
                .find(|register| register.storage.name() == reg_name)
            else {
                return Err(reject(
                    lowerer.machine_id,
                    block_source,
                    "assembly block `terminates by` names an unmodeled register",
                ));
            };
            Some(register.slot)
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
            &mut contracts,
            ObservedFlags {
                zero: zf_slot,
                chains,
                snapshot: flag_slots.as_ref(),
            },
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
    verify_authored_assembly_timing_state(lowerer.machine_id, &lowered_blocks, asm_source)?;

    out.push(Statement::AssemblyGraph {
        hardware_entry,
        scratch_slots: std::sync::Arc::from(scratch_slots),
        hardware_registers: register_slots
            .iter()
            .map(|register| (register.slot, register.storage))
            .collect(),
        scalar_clause_slots: std::sync::Arc::from(scalar_clause_slots),
        structural_clause_slots: std::sync::Arc::from(structural_clause_slots),
        result_type: if is_tail { lowerer.result_type } else { None },
        blocks: std::sync::Arc::from(lowered_blocks),
        source: asm_source,
    });
    Ok(())
}

struct ObservedFlags<'a> {
    chains: Chains,
    zero: Option<usize>,
    snapshot: Option<&'a FlagSlots>,
}

fn lower_block_instructions(
    lowerer: &mut BodyLowerer<'_, '_>,
    block: &AuthoredAssemblyBlock,
    raw_labels: &[String],
    register_slots: &RegisterBank,
    contracts: &mut std::vec::IntoIter<AsmInstructionContract>,
    flags: ObservedFlags<'_>,
    out: &mut Vec<Statement>,
) -> Checked<AssemblyGraphExit> {
    let ObservedFlags {
        zero: zf_slot,
        snapshot: flag_slots,
        chains,
    } = flags;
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
        let mnemonic = instruction.mnemonic.as_str(lowerer.context.syntax);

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

        let mut contract = contracts
            .next()
            .expect("one resolved form per expression instruction");

        if let Some(feature) = contract.word_feature() {
            match lowerer.context.target.cpu_support(feature) {
                Some(false) => {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("{mnemonic} requires a disabled CPU feature"),
                    ));
                }
                Some(true) => {}
                None => {
                    let supported = Expression::new(
                        ExpressionKind::CpuSupports(feature),
                        Some(bool_type),
                        instr_source,
                    );
                    let absent = Expression::new(
                        ExpressionKind::Not(std::sync::Arc::new(supported)),
                        Some(bool_type),
                        instr_source,
                    );
                    out.push(Statement::Arm {
                        guard: crate::body::ArmGuard::When(absent),
                        target: crate::body::Target::Crash(semantic_vocabulary::CrashCause::Trap),
                        source: instr_source,
                    });
                }
            }
        }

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
            AsmInstructionShape::ConditionalJump { test, when_set } => {
                let target_raw = resolve_branch_target(
                    lowerer,
                    operand_handles,
                    raw_labels,
                    "conditional branch",
                    "branch",
                    instr_source,
                )?;
                let predicate = if test == FlagTest::Zero {
                    zf_slot.expect("allocated zero predicate")
                } else {
                    let slot = lowerer.scope.push_local(bool_type, None, "asm#predicate");
                    let bit = chains.predicate(test, instr_source);
                    out.push(Statement::Bind {
                        slot,
                        value: strict_bin(
                            Strict::Equal,
                            None,
                            bit,
                            u64_literal(1, instr_source),
                            bool_type,
                            instr_source,
                        ),
                    });
                    slot
                };
                exit = AssemblyGraphExit::ZeroFlag {
                    zf_slot: predicate,
                    target: target_raw,
                    when_set,
                };
            }
            AsmInstructionShape::ConditionalSet { test, when_set }
                if contract.target == AsmTargetApplicability::X86_64 =>
            {
                let bit = chains.predicate(test, instr_source);
                word_memory::store_bit(
                    lowerer,
                    operand_handles.as_ref(),
                    bit,
                    when_set,
                    instr_source,
                    out,
                )?;
            }
            AsmInstructionShape::ConditionalMove { test, when_set }
            | AsmInstructionShape::ConditionalSelect { test, when_set }
            | AsmInstructionShape::ConditionalSet { test, when_set } => {
                let bit = chains.predicate(test, instr_source);
                out.push(word_flags::select(
                    lowerer,
                    register_slots,
                    contract,
                    operand_handles.as_ref(),
                    bit,
                    when_set,
                    instr_source,
                )?);
            }
            AsmInstructionShape::Atomic(form) => word_atomic::lower(
                lowerer,
                register_slots,
                form,
                operand_handles.as_ref(),
                instr_source,
                &flags,
                out,
            )?,
            AsmInstructionShape::EffectiveAddress => word_memory::address(
                lowerer,
                register_slots,
                operand_handles.as_ref(),
                instr_source,
                out,
            )?,
            AsmInstructionShape::MemoryTransfer(kind, mode) => word_memory::transfer(
                lowerer,
                register_slots,
                kind,
                mode,
                operand_handles.as_ref(),
                instr_source,
                out,
            )?,
            AsmInstructionShape::RegisterMove => {
                let &[destination_handle, source_handle] = operand_handles.as_ref() else {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires two operands"),
                    ));
                };
                check_no_zf_write(lowerer, destination_handle, instr_source)?;
                check_operand_targets(
                    lowerer,
                    &mut contract.target,
                    &[destination_handle, source_handle],
                    instr_source,
                )?;
                let mut value = match view_of(lowerer, source_handle) {
                    Some(view) => register_slots.read(view, instr_source),
                    None => lowerer.lower_expression(source_handle)?,
                };
                if let Some(view) = view_of(lowerer, destination_handle) {
                    let expected = word_type(view.bits());
                    if value.result != Some(expected) {
                        lowerer.coerce_literal_expression(source_handle, &mut value, expected);
                    }
                    if value.result != Some(expected) {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly move requires matching register widths",
                        ));
                    }
                    out.push(register_slots.write(view, value, instr_source));
                } else {
                    let destination = lowerer.lower_expression(destination_handle)?;
                    if let Some(expected) = destination.result
                        && value.result != Some(expected)
                    {
                        lowerer.coerce_literal_expression(source_handle, &mut value, expected);
                    }
                    emit_assignment(lowerer, destination, value, instr_source, out);
                }
            }
            AsmInstructionShape::Product(form) => word_product::lower(
                lowerer,
                register_slots,
                form,
                operand_handles.as_ref(),
                instr_source,
                &flags,
                out,
            )?,
            AsmInstructionShape::Divide { signed } => word_divide::lower(
                lowerer,
                register_slots,
                signed,
                operand_handles.as_ref(),
                instr_source,
                &flags,
                out,
            )?,
            AsmInstructionShape::Transform(..) => {
                word_transform::lower(
                    lowerer,
                    register_slots,
                    contract,
                    operand_handles.as_ref(),
                    instr_source,
                    &flags,
                    out,
                )?;
            }
            AsmInstructionShape::Arithmetic(form) => {
                let Some((destination, left_handle, right_handle)) =
                    form.bind(operand_handles.as_ref())
                else {
                    let arity = match form.operands {
                        WordOperands::SeparateDestination => "three",
                        WordOperands::InPlace | WordOperands::FlagsOnly => "two",
                    };
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("assembly `{mnemonic}` requires {arity} operands"),
                    ));
                };
                let left = view_of(lowerer, left_handle).ok_or_else(|| {
                    reject(
                        lowerer.machine_id,
                        instr_source,
                        format!("{mnemonic} requires a modeled register source"),
                    )
                })?;
                let destination = destination
                    .map(|handle| {
                        check_no_zf_write(lowerer, handle, instr_source)?;
                        view_of(lowerer, handle)
                            .filter(|view| view.bits() == left.bits())
                            .ok_or_else(|| {
                                reject(
                                    lowerer.machine_id,
                                    instr_source,
                                    format!(
                                        "{mnemonic} requires a matching-width register destination"
                                    ),
                                )
                            })
                    })
                    .transpose()?;
                check_operand_targets(
                    lowerer,
                    &mut contract.target,
                    operand_handles.as_ref(),
                    instr_source,
                )?;
                if left.target() == AsmTargetApplicability::Aarch64
                    && matches!(
                        form.operation,
                        WordOperation::BitwiseAnd
                            | WordOperation::BitwiseOr
                            | WordOperation::BitwiseXor
                    )
                    && view_of(lowerer, right_handle).is_none()
                {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "Arm logical form requires register sources",
                    ));
                }
                validate_arithmetic_source(lowerer, right_handle, left, mnemonic, instr_source)?;
                let bits = left.bits();
                let carrier = word_type(bits);
                let effects = form.operation.flags(left.target());
                if effects.reads != 0 && view_of(lowerer, right_handle).is_none() {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "add with carry requires register sources",
                    ));
                }
                let left_value = register_slots.read(left, instr_source);
                let right_value = match view_of(lowerer, right_handle) {
                    Some(view) => register_slots.read(view, instr_source),
                    None => {
                        let mut literal = lowerer.lower_expression(right_handle)?;
                        lowerer.coerce_literal_expression(right_handle, &mut literal, carrier);
                        literal
                    }
                };
                let (operation, policy) = match form.operation {
                    WordOperation::Add | WordOperation::AddWithCarry(_) => {
                        (Strict::Add, Some(Policy::Wrapping))
                    }
                    WordOperation::Subtract => (Strict::Subtract, Some(Policy::Wrapping)),
                    WordOperation::BitwiseAnd => (Strict::BitwiseAnd, None),
                    WordOperation::BitwiseOr => (Strict::BitwiseOr, None),
                    WordOperation::BitwiseXor => (Strict::BitwiseXor, None),
                };
                let result = if matches!(
                    form.operation,
                    WordOperation::BitwiseAnd | WordOperation::BitwiseOr
                ) && view_of(lowerer, right_handle) == Some(left)
                {
                    left_value.clone()
                } else {
                    strict_bin(
                        operation,
                        policy,
                        left_value.clone(),
                        right_value.clone(),
                        carrier,
                        instr_source,
                    )
                };
                let result = if effects.reads != 0 {
                    strict_bin(
                        Strict::Add,
                        Some(Policy::Wrapping),
                        result,
                        chains.read(effects.reads, bits, instr_source),
                        carrier,
                        instr_source,
                    )
                } else {
                    result
                };
                // Resolve all flag inputs against the pre-write versions, even for
                // an in-place operation or an aliased three-register destination.
                let writes_status = contract.flags_data_flow == AsmFlagsDataFlow::ArithmeticResult;
                let result = if writes_status
                    && (flag_slots.is_some() || zf_slot.is_some() || chains.live())
                {
                    let slot = lowerer
                        .scope
                        .push_local(carrier, None, "asm#arithmetic_result");
                    out.push(Statement::Bind {
                        slot,
                        value: result,
                    });
                    slot_expr(slot, carrier, instr_source)
                } else {
                    result
                };
                if writes_status && flag_slots.is_some() && effects.undefined != 0 {
                    return Err(reject(
                        lowerer.machine_id,
                        instr_source,
                        "cannot snapshot undefined auxiliary carry after test or logical instruction",
                    ));
                }
                if writes_status {
                    ArithmeticResult {
                        operation: form.operation,
                        target: left.target(),
                        bits,
                        left: left_value,
                        right: right_value,
                        result: result.clone(),
                        source: instr_source,
                    }
                    .publish(&flags, out);
                }
                if let Some(view) = destination {
                    out.push(register_slots.write(view, result, instr_source));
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
            AsmInstructionShape::TimingState(kind) => match kind {
                AsmTimingStateKind::ReadDit => {
                    let &[destination_handle, sysreg_handle] = operand_handles.as_ref() else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `mrs` requires two operands: `mrs Xt, DIT`",
                        ));
                    };
                    let Some(sysreg_name) = bare_identifier(lowerer.context.syntax, sysreg_handle)
                    else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `mrs` only admits the EL0 timing-state register `DIT`",
                        ));
                    };
                    if !sysreg_name.eq_ignore_ascii_case("DIT") {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!(
                                "assembly `mrs` only admits `DIT` at EL0; `{sysreg_name}` is not admitted"
                            ),
                        ));
                    }
                    let Some(dest_view) = view_of(lowerer, destination_handle) else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `mrs Xt, DIT` destination must be a 64-bit AArch64 register",
                        ));
                    };
                    if dest_view.target() != AsmTargetApplicability::Aarch64
                        || dest_view.bits() != 64
                    {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `mrs Xt, DIT` destination must be a 64-bit AArch64 `x` register",
                        ));
                    }
                    let read_expr = register_access_expr(
                        AsmRegisterOperation::Aarch64ReadDit,
                        &[],
                        None,
                        None,
                        u64_ty,
                        instr_source,
                    );
                    out.push(register_slots.write(dest_view, read_expr, instr_source));
                }
                AsmTimingStateKind::WriteDit => {
                    let &[sysreg_handle, source_handle] = operand_handles.as_ref() else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `msr` requires two operands: `msr DIT, #1` or `msr DIT, Xt`",
                        ));
                    };
                    let Some(sysreg_name) = bare_identifier(lowerer.context.syntax, sysreg_handle)
                    else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `msr` only admits the EL0 timing-state register `DIT`",
                        ));
                    };
                    if !sysreg_name.eq_ignore_ascii_case("DIT") {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            format!(
                                "assembly `msr` only admits `DIT` at EL0; `{sysreg_name}` is not admitted"
                            ),
                        ));
                    }
                    if let ExpressionNode::Integer(literal) =
                        lowerer.context.syntax.expressions.expression(source_handle)
                    {
                        match literal.value_u64() {
                            Some(1) => {
                                push_register_access(
                                    out,
                                    AsmRegisterOperation::Aarch64EnableDit,
                                    &[],
                                    None,
                                    None,
                                    None,
                                    instr_source,
                                );
                            }
                            Some(0) => {
                                return Err(reject(
                                    lowerer.machine_id,
                                    instr_source,
                                    "assembly `msr DIT, #0` is forbidden; restore the saved state with `msr DIT, Xt`",
                                ));
                            }
                            _ => {
                                return Err(reject(
                                    lowerer.machine_id,
                                    instr_source,
                                    "assembly `msr DIT` immediate operand must be `#1`",
                                ));
                            }
                        }
                    } else if let Some(src_view) = view_of(lowerer, source_handle) {
                        if src_view.target() != AsmTargetApplicability::Aarch64
                            || src_view.bits() != 64
                        {
                            return Err(reject(
                                lowerer.machine_id,
                                instr_source,
                                "assembly `msr DIT, Xt` source must be a 64-bit AArch64 `x` register",
                            ));
                        }
                        let src_expr = register_slots.read(src_view, instr_source);
                        push_register_access(
                            out,
                            AsmRegisterOperation::Aarch64RestoreDit,
                            &[src_expr],
                            None,
                            None,
                            None,
                            instr_source,
                        );
                    } else {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `msr DIT` expects `#1` or a 64-bit AArch64 register `Xt`",
                        ));
                    }
                }
                AsmTimingStateKind::SpeculationBarrier => {
                    if !operand_handles.is_empty() {
                        return Err(reject(
                            lowerer.machine_id,
                            instr_source,
                            "assembly `sb` takes no operands",
                        ));
                    }
                    push_register_access(
                        out,
                        AsmRegisterOperation::Aarch64SpeculationBarrier,
                        &[],
                        None,
                        None,
                        None,
                        instr_source,
                    );
                }
            },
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
                // Restore establishes a new flag version. Capture a place once,
                // so subsequent control and snapshots observe the same value.
                let input = if zf_slot.is_some() || flag_slots.is_some() || chains.live() {
                    let slot = lowerer.scope.push_local(u64_ty, None, "asm#restored_flags");
                    out.push(Statement::Bind {
                        slot,
                        value: src_expr,
                    });
                    slot_expr(slot, u64_ty, instr_source)
                } else {
                    src_expr
                };
                push_register_access(
                    out,
                    operation,
                    std::slice::from_ref(&input),
                    None,
                    source_service,
                    service,
                    instr_source,
                );
                chains.restore(&input, instr_source, out);
                let masked = |mask| {
                    strict_bin(
                        Strict::BitwiseAnd,
                        None,
                        input.clone(),
                        u64_literal(mask, instr_source),
                        u64_ty,
                        instr_source,
                    )
                };
                if let Some(slot) = zf_slot {
                    out.push(Statement::Bind {
                        slot,
                        value: strict_bin(
                            Strict::Equal,
                            None,
                            masked(64),
                            u64_literal(64, instr_source),
                            bool_type,
                            instr_source,
                        ),
                    });
                }
                if let Some(flags) = flag_slots {
                    out.push(Statement::Bind {
                        slot: flags.flags,
                        value: masked(0x8d5),
                    });
                    out.push(Statement::Bind {
                        slot: flags.flags_mask,
                        value: u64_literal(0x8d5, instr_source),
                    });
                }
            }
            AsmInstructionShape::FxState(operation) => {
                let (operand, access) = extract_borrowed_byte_array(
                    lowerer,
                    operand_handles,
                    mnemonic,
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
                let first_input = usize::from(!primitive.reads_destination());
                let first_immediate = first_input + primitive.inputs();
                let expected_operands = first_immediate + primitive.immediates();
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
                for &input_handle in &operand_handles[first_input..first_immediate] {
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
                for &imm_handle in &operand_handles[first_immediate..] {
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
                    mnemonic,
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
            AsmInstructionShape::InstructionSerialization(_) => {
                return Err(reject(
                    lowerer.machine_id,
                    instr_source,
                    format!("`{mnemonic}` requires a modeled instruction serialization event"),
                ));
            }
            AsmInstructionShape::CacheOperation(_) => {
                return Err(reject(
                    lowerer.machine_id,
                    instr_source,
                    format!(
                        "`{mnemonic}` requires a modeled cache effect and execution environment"
                    ),
                ));
            }
            AsmInstructionShape::DescriptorTableLoad | AsmInstructionShape::DerivedExit => {
                return Err(reject(
                    lowerer.machine_id,
                    instr_source,
                    format!("`{mnemonic}` is reserved for generated assembly"),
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
    register_slots: &RegisterBank,
    clobbers: &[&str],
    skip_slot: Option<usize>,
    out: &mut Vec<Statement>,
) {
    if clobbers.is_empty() {
        return;
    }
    for register in register_slots.iter() {
        if skip_slot != Some(register.slot) && clobbers.contains(&register.storage.clobber()) {
            out.push(Statement::AssemblyRegister {
                slot: register.slot,
            });
        }
    }
}

pub(super) fn resolve_single_asm_service(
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

fn validate_arithmetic_source(
    lowerer: &BodyLowerer<'_, '_>,
    handle: ExpressionHandle,
    left: AsmRegisterView,
    mnemonic: &str,
    source: SourceOrigin,
) -> Checked<()> {
    let admitted = match lowerer.context.syntax.expressions.expression(handle) {
        // AArch64 `add`/`sub`/`cmp` immediates fit either an unshifted 12-bit value
        // (`<= 4095`) or a 12-bit value shifted left by 12 (`low 12 bits == 0`).
        ExpressionNode::Integer(literal) => literal.value_u64().is_some_and(|value| {
            if left.target() == AsmTargetApplicability::Aarch64 {
                value <= 4095 || (value & 4095 == 0 && (value >> 12) <= 4095)
            } else if left.bits() == 64 {
                value == (value as i32 as i64 as u64)
            } else {
                u32::try_from(value).is_ok()
            }
        }),
        _ => view_of(lowerer, handle)
            .is_some_and(|view| view.bits() == left.bits() && view.target() == left.target()),
    };
    if !admitted {
        return Err(reject(
            lowerer.machine_id,
            source,
            format!("{mnemonic} requires a matching-width register or a fitting immediate source"),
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
                if let Some(view) = AsmRegisterView::from_name(name)
                    && view.bits() == 32
                    && let Some(&(_, value_id, ScalarType::Integer(storage))) = env
                        .scalar_names
                        .iter()
                        .find(|(entry, _, _)| entry.as_ref() == view.clobber())
                    && storage == u64_int
                {
                    let low_type = IntegerType::new(IntegerSign::Unsigned, 32).expect("u32");
                    let full = ScalarTerm::value(value_id, ScalarType::Integer(storage));
                    let low = ScalarTerm::integer_literal(
                        storage,
                        bignum::BigInt::from(u64::from(u32::MAX)),
                    )
                    .and_then(|mask| ScalarTerm::integer_bitwise_and(storage, full, mask))
                    .and_then(|term| ScalarTerm::integer_exact_cast(storage, low_type, term))
                    .map_err(|_| {
                        reject(
                            lowerer.machine_id,
                            source,
                            "invalid assembly register projection",
                        )
                    })?;
                    return Ok((low, ScalarType::Integer(low_type)));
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
    register_slots: &RegisterBank,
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

#[derive(Clone, PartialEq, Eq)]
struct AuthoredTimingState {
    active_stack: Vec<(u32, bool)>,
    slot_saves: std::collections::BTreeMap<usize, u32>,
}

fn expression_is_pure_move_or_literal(expr: &Expression) -> bool {
    match &expr.kind {
        ExpressionKind::Slot(_) | ExpressionKind::Integer(_) => true,
        ExpressionKind::Cast(inner) => expression_is_pure_move_or_literal(inner),
        ExpressionKind::RegisterAccess {
            operation: AsmRegisterOperation::Aarch64ReadDit,
            ..
        } => true,
        _ => false,
    }
}

fn is_cpu_supports_guard(expr: &Expression) -> bool {
    match &expr.kind {
        ExpressionKind::CpuSupports(_) => true,
        ExpressionKind::Not(inner) => is_cpu_supports_guard(inner),
        _ => false,
    }
}

fn statement_requires_dit_synchronization(statement: &Statement) -> bool {
    match statement {
        Statement::AssemblyRegister { .. } => false,
        Statement::Arm {
            guard: crate::body::ArmGuard::When(expr),
            target: crate::body::Target::Crash(_),
            ..
        } => !is_cpu_supports_guard(expr),
        Statement::Bind { value, .. } => !expression_is_pure_move_or_literal(value),
        Statement::RegisterAccess { operation, .. } => !matches!(
            operation,
            AsmRegisterOperation::Aarch64ReadDit
                | AsmRegisterOperation::Aarch64EnableDit
                | AsmRegisterOperation::Aarch64RestoreDit
                | AsmRegisterOperation::Aarch64SpeculationBarrier
                | AsmRegisterOperation::CpuNop
                | AsmRegisterOperation::CpuPause
        ),
        _ => true,
    }
}

fn statement_has_timing_op(statement: &Statement) -> bool {
    match statement {
        Statement::RegisterAccess { operation, .. } => matches!(
            operation,
            AsmRegisterOperation::Aarch64ReadDit
                | AsmRegisterOperation::Aarch64EnableDit
                | AsmRegisterOperation::Aarch64RestoreDit
                | AsmRegisterOperation::Aarch64SpeculationBarrier
        ),
        Statement::Bind { value, .. } => matches!(
            value.kind,
            ExpressionKind::RegisterAccess {
                operation: AsmRegisterOperation::Aarch64ReadDit
                    | AsmRegisterOperation::Aarch64EnableDit
                    | AsmRegisterOperation::Aarch64RestoreDit
                    | AsmRegisterOperation::Aarch64SpeculationBarrier,
                ..
            }
        ),
        _ => false,
    }
}

fn extract_full_slot(expr: &Expression) -> Option<usize> {
    match &expr.kind {
        ExpressionKind::Slot(slot) => Some(*slot),
        ExpressionKind::Cast(inner) => {
            if inner.result == expr.result {
                extract_full_slot(inner)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn verify_authored_assembly_timing_state(
    machine_id: semantic_vocabulary::MachineId,
    blocks: &[AssemblyGraphBlock],
    asm_source: SourceOrigin,
) -> Checked<()> {
    let has_timing_ops = blocks
        .iter()
        .any(|block| block.statements.iter().any(statement_has_timing_op));
    if !has_timing_ops || blocks.is_empty() {
        return Ok(());
    }

    let mut entry_states: Vec<Option<AuthoredTimingState>> = vec![None; blocks.len()];
    entry_states[0] = Some(AuthoredTimingState {
        active_stack: Vec::new(),
        slot_saves: std::collections::BTreeMap::new(),
    });
    let mut worklist = std::collections::VecDeque::new();
    worklist.push_back(0usize);

    let save_id_for = |block_index: usize, stmt_index: usize| -> u32 {
        (((block_index as u32) << 16) ^ (stmt_index as u32)).saturating_add(1)
    };

    while let Some(block_index) = worklist.pop_front() {
        let mut state = entry_states[block_index]
            .clone()
            .expect("queued block has entry timing state");
        let block = &blocks[block_index];

        for (stmt_index, statement) in block.statements.iter().enumerate() {
            if state
                .active_stack
                .last()
                .is_some_and(|&(_, synchronized)| !synchronized)
                && statement_requires_dit_synchronization(statement)
            {
                return Err(reject(
                    machine_id,
                    asm_source,
                    "assembly operation executed after `msr DIT, #1` before `sb` synchronization",
                ));
            }
            match statement {
                Statement::Bind { slot, value } => {
                    if matches!(
                        value.kind,
                        ExpressionKind::RegisterAccess {
                            operation: AsmRegisterOperation::Aarch64ReadDit,
                            ..
                        }
                    ) {
                        let id = save_id_for(block_index, stmt_index);
                        state.slot_saves.insert(*slot, id);
                    } else if let Some(src_slot) = extract_full_slot(value)
                        && let Some(&save_id) = state.slot_saves.get(&src_slot)
                    {
                        state.slot_saves.insert(*slot, save_id);
                    } else {
                        state.slot_saves.remove(slot);
                    }
                }
                Statement::RegisterAccess {
                    operation,
                    inputs,
                    source,
                    ..
                } => match operation {
                    AsmRegisterOperation::Aarch64EnableDit => {
                        let candidate = state
                            .slot_saves
                            .values()
                            .copied()
                            .filter(|id| {
                                !state.active_stack.iter().any(|&(active, _)| active == *id)
                            })
                            .max();
                        let Some(save_id) = candidate else {
                            return Err(reject(
                                machine_id,
                                *source,
                                "assembly `msr DIT, #1` requires a live saved DIT value from `mrs Xt, DIT`",
                            ));
                        };
                        state.active_stack.push((save_id, false));
                    }
                    AsmRegisterOperation::Aarch64SpeculationBarrier => {
                        for entry in &mut state.active_stack {
                            entry.1 = true;
                        }
                    }
                    AsmRegisterOperation::Aarch64RestoreDit => {
                        let Some((expected_id, _)) = state.active_stack.pop() else {
                            return Err(reject(
                                machine_id,
                                *source,
                                "assembly `msr DIT, Xt` restores DIT without an active owned DIT interval",
                            ));
                        };
                        let src_slot = inputs.first().and_then(extract_full_slot);
                        if src_slot.and_then(|s| state.slot_saves.get(&s).copied())
                            != Some(expected_id)
                        {
                            return Err(reject(
                                machine_id,
                                *source,
                                "assembly `msr DIT, Xt` operand does not hold the live saved value for the innermost DIT interval",
                            ));
                        }
                        // Consume the save identity across all aliases so copies never duplicate restoration rights.
                        state.slot_saves.retain(|_, id| *id != expected_id);
                    }
                    _ => {}
                },
                _ => {}
            }
        }

        let mut successors = Vec::new();
        match block.exit {
            AssemblyGraphExit::Return | AssemblyGraphExit::PrivilegeExit => {
                if !state.active_stack.is_empty() {
                    return Err(reject(
                        machine_id,
                        asm_source,
                        "assembly exits with an unrestored DIT interval; restore with `msr DIT, Xt` before exiting",
                    ));
                }
            }
            AssemblyGraphExit::Jump(target) => {
                successors.push(target);
            }
            AssemblyGraphExit::Fallthrough => {
                if block_index + 1 < blocks.len() {
                    successors.push(block_index + 1);
                } else if !state.active_stack.is_empty() {
                    return Err(reject(
                        machine_id,
                        asm_source,
                        "assembly completes with an unrestored DIT interval; restore with `msr DIT, Xt` before exiting",
                    ));
                }
            }
            AssemblyGraphExit::ZeroFlag { target, .. } => {
                successors.push(target);
                if block_index + 1 < blocks.len() {
                    successors.push(block_index + 1);
                } else if !state.active_stack.is_empty() {
                    return Err(reject(
                        machine_id,
                        asm_source,
                        "assembly completes with an unrestored DIT interval; restore with `msr DIT, Xt` before exiting",
                    ));
                }
            }
        }

        for succ in successors {
            if let Some(existing) = &mut entry_states[succ] {
                if existing.active_stack.len() != state.active_stack.len()
                    || existing
                        .active_stack
                        .iter()
                        .zip(&state.active_stack)
                        .any(|(left, right)| left.0 != right.0)
                {
                    return Err(reject(
                        machine_id,
                        asm_source,
                        "assembly control-flow join has mismatched active DIT restoration obligations",
                    ));
                }
                let mut changed = false;
                for (left, right) in existing.active_stack.iter_mut().zip(&state.active_stack) {
                    let merged_sync = left.1 && right.1;
                    if left.1 != merged_sync {
                        left.1 = merged_sync;
                        changed = true;
                    }
                }
                let before_len = existing.slot_saves.len();
                existing
                    .slot_saves
                    .retain(|slot, id| state.slot_saves.get(slot) == Some(id));
                if existing.slot_saves.len() != before_len {
                    changed = true;
                }
                if changed {
                    worklist.push_back(succ);
                }
            } else {
                entry_states[succ] = Some(state.clone());
                worklist.push_back(succ);
            }
        }
    }

    Ok(())
}
