//! Resolve an authored instruction against its target contract and build its value operations.
use super::{error, generated_statements};
use arena::HandleSpan;
use diagnostics::{Diagnostic, ResolutionRefusalKind};
use language_core::inline_assembly::{
    AsmCatalogEntry, AsmFenceKind, AsmInstructionAvailability, AsmInstructionRefusal,
    AsmInstructionShape, AsmMemoryTransferKind, AsmPrivilegeExitKind, AsmTargetApplicability,
    asm_catalog_entry, scratch_register,
};
use source_text::SourceSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, TableCallExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::statement::{
    AssemblyInstruction, AssemblyOperands, StatementHandle, StatementNode, TableAssignment,
    TableCall, TableTransition, TransitionExit, TransitionGuardNode, TransitionTargetHandle,
};

#[derive(Clone, Copy)]
pub(super) struct Arithmetic {
    pub(super) left: ExpressionHandle,
    pub(super) right: ExpressionHandle,
    pub(super) result: ExpressionHandle,
    pub(super) primitive: ExpressionHandle,
    pub(super) producer: generated_statements::ArithmeticFlagProducer,
}

pub(super) struct PreparedInstruction {
    pub(super) statement: StatementHandle,
    pub(super) contract: language_core::inline_assembly::AsmInstructionContract,
    pub(super) arithmetic: Option<Arithmetic>,
}

impl PreparedInstruction {
    fn new(
        statement: StatementHandle,
        contract: language_core::inline_assembly::AsmInstructionContract,
    ) -> Self {
        Self {
            statement,
            contract,
            arithmetic: None,
        }
    }
}
fn bare_identifier_str(syntax_trees: &SyntaxTrees, expr: ExpressionHandle) -> Option<&str> {
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax_trees.expressions.expression(expr)
    else {
        return None;
    };
    let [name] = syntax_trees.expressions.identifier_path_members(*members) else {
        return None;
    };
    Some(name.as_str(syntax_trees))
}

fn missing_operand_error(
    syntax_trees: &SyntaxTrees,
    mnemonic: &Identifier,
    mnemonic_site: SourceSpan,
) -> Diagnostic {
    error(
        mnemonic_site,
        ResolutionRefusalKind::InvalidAssemblyOperand,
        format!(
            "assembly instruction `{}` is missing an operand",
            mnemonic.as_str(syntax_trees)
        ),
    )
}

fn reject_bracketed_asm_operand(
    syntax_trees: &SyntaxTrees,
    mnemonic_site: SourceSpan,
    mnemonic: &str,
    operand: ExpressionHandle,
) -> Result<(), Diagnostic> {
    if matches!(
        syntax_trees.expressions.expression(operand),
        ExpressionNode::ArrayLiteral(_)
    ) {
        return Err(error(
            mnemonic_site,
            ResolutionRefusalKind::UnsupportedAssemblyAddressing,
            format!(
                "asm instruction `{mnemonic}` operand uses bracketed `[...]` memory \
             addressing: spell authorized access as a typed Omega place such as \
             `self.buffer[index]` — the place carries the provenance/permission \
             contract raw addresses cannot express"
            ),
        ));
    }
    Ok(())
}

fn intrinsic_instruction(
    syntax_trees: &mut SyntaxTrees,
    mnemonic: &Identifier,
    intrinsic_name: &'static str,
    contract: language_core::inline_assembly::AsmInstructionContract,
) -> Result<PreparedInstruction, Diagnostic> {
    Ok(PreparedInstruction::new(
        asm_intrinsic_call(syntax_trees, mnemonic, intrinsic_name, HandleSpan::empty()),
        contract,
    ))
}

fn asm_intrinsic_call(
    syntax_trees: &mut SyntaxTrees,
    mnemonic: &Identifier,
    intrinsic_name: &'static str,
    arguments: HandleSpan<ExpressionHandle>,
) -> StatementHandle {
    let expression = syntax_trees
        .expressions
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            callee: ExpressionHandle::invalid(),
            target_is_static: false,
            receiver: ExpressionHandle::invalid(),
            target: Identifier::new(intrinsic_name, mnemonic.source_span()),
            lifetime_arguments: Box::default(),
            machine_arguments: Box::default(),
            arguments,
            evidence_arguments: Default::default(),
            operational_acknowledgement: Default::default(),
        })));
    syntax_trees
        .statements
        .insert(StatementNode::Call(TableCall {
            expression,
            discards_result: false,
        }))
}

fn asm_intrinsic_result_assignment(
    syntax_trees: &mut SyntaxTrees,
    mnemonic: &Identifier,
    intrinsic_name: &'static str,
    arguments: HandleSpan<ExpressionHandle>,
    destination: ExpressionHandle,
) -> StatementHandle {
    let value = syntax_trees
        .expressions
        .insert(ExpressionNode::Call(Box::new(TableCallExpression {
            callee: ExpressionHandle::invalid(),
            target_is_static: false,
            receiver: ExpressionHandle::invalid(),
            target: Identifier::new(intrinsic_name, mnemonic.source_span()),
            lifetime_arguments: Box::default(),
            machine_arguments: Box::default(),
            arguments,
            evidence_arguments: Default::default(),
            operational_acknowledgement: Default::default(),
        })));
    syntax_trees
        .statements
        .insert(StatementNode::Assignment(TableAssignment {
            target: destination,
            value,
        }))
}

fn arithmetic_flag_producer(
    shape: AsmInstructionShape,
) -> Option<generated_statements::ArithmeticFlagProducer> {
    match shape {
        AsmInstructionShape::Subtract
        | AsmInstructionShape::SubtractThreeOperand
        | AsmInstructionShape::Compare => {
            Some(generated_statements::ArithmeticFlagProducer::Subtract)
        }
        AsmInstructionShape::Add => Some(generated_statements::ArithmeticFlagProducer::Add),
        AsmInstructionShape::Test => Some(generated_statements::ArithmeticFlagProducer::BitwiseAnd),
        _ => None,
    }
}

/// A packed instruction's constant operand becomes a const argument of its
/// contract declaration: an integer literal or the name of a constant in scope.
fn packed_immediate(
    syntax_trees: &SyntaxTrees,
    mnemonic_site: SourceSpan,
    mnemonic: &str,
    operand: ExpressionHandle,
) -> Result<StaticMachineArgument, Diagnostic> {
    let mut argument = StaticMachineArgument {
        type_reference: syntax_trees::types::TypeReferenceHandle::invalid(),
        path: Box::default(),
        application: None,
        const_literal: None,
        evidence_projection: None,
    };
    match syntax_trees.expressions.expression(operand) {
        ExpressionNode::Integer(literal) => {
            argument.type_reference = Default::default();
            argument.const_literal = Some(literal.clone());
        }
        ExpressionNode::Name {
            members,
            application: None,
        } => {
            argument.path = syntax_trees
                .expressions
                .identifier_path_members(*members)
                .to_vec()
                .into_boxed_slice();
        }
        _ => {
            return Err(error(
                mnemonic_site,
                ResolutionRefusalKind::InvalidAssemblyOperand,
                format!(
                    "asm instruction `{mnemonic}` needs a constant operand: an integer literal \
                     or the name of a constant"
                ),
            ));
        }
    }
    Ok(argument)
}

pub(super) fn prepare_instruction(
    syntax_trees: &mut SyntaxTrees,
    instruction: &AssemblyInstruction,
) -> Result<PreparedInstruction, Diagnostic> {
    let mnemonic = &instruction.mnemonic;
    let mnemonic_site = instruction.source_span;
    let values = match &instruction.operands {
        AssemblyOperands::Expressions(values) => values.as_ref(),
        AssemblyOperands::Transition(_) => &[],
    };
    let mut operands = values.iter().copied();
    let Some(entry) = asm_catalog_entry(mnemonic.as_str(syntax_trees)) else {
        return Err(error(
            mnemonic_site,
            ResolutionRefusalKind::UnknownAssemblyMnemonic,
            format!(
                "unknown asm instruction `{}`: only known-contract instructions compile \
             (`hlt`, `in`, `out`, `jmp`, `mov`/`movq`, `lfence`, `sfence`, `mfence`, `dmb`, `cli`, `sti`, \
             `serialize`, `isb`, `pause`, `yield`, `wfe`, `wfi`, `sev`, `sevl`, `nop`, `pushfq`, `popfq`, \
             `rdmsr`, `wrmsr`, `wbinvd`, `invd`, `wbnoinvd`, \
             `ldr`, `str`, structured `read_crN`/`write_crN`/`read_<sysreg>`/`write_<sysreg>`, \
             x86-64 packed-integer forms such as `vpaddw`); opaque \
             forms (`db`, raw bytes) are rejected",
                mnemonic.as_str(syntax_trees)
            ),
        ));
    };
    let mut contract = match entry {
        AsmCatalogEntry::Contract(contract) => contract,
        AsmCatalogEntry::Refused(AsmInstructionRefusal::HiddenControlExit) => {
            return Err(error(
                mnemonic_site,
                ResolutionRefusalKind::UnsupportedAssemblyInstruction,
                format!(
                    "asm instruction `{}` creates a hidden control exit: user assembly may not \
                 return, call, or branch indirectly; spell control flow as `jmp state(...)`",
                    mnemonic.as_str(syntax_trees)
                ),
            ));
        }
        AsmCatalogEntry::Refused(AsmInstructionRefusal::UnmodeledMemoryAccess) => {
            return Err(error(
                mnemonic_site,
                ResolutionRefusalKind::UnsupportedAssemblyInstruction,
                format!(
                    "asm instruction `{}` may access memory, but no structured operand \
                 provenance/permission contract is modeled for it yet; use typed Omega \
                 place/view operations until that instruction contract lands",
                    mnemonic.as_str(syntax_trees)
                ),
            ));
        }
    };
    if contract.availability == AsmInstructionAvailability::DeriverOnly {
        return Err(error(
            mnemonic_site,
            ResolutionRefusalKind::UnsupportedAssemblyInstruction,
            format!(
                "asm instruction `{}` is deriver-only: user-authored assembly may not spell \
             entry/exit protocol operations or manufacture an unmodeled control exit",
                mnemonic.as_str(syntax_trees)
            ),
        ));
    }

    let prepared = match contract.shape {
        AsmInstructionShape::CheckedReturn => Err(error(
            mnemonic_site,
            ResolutionRefusalKind::UnsupportedAssemblyInstruction,
            "an inline assembly region cannot return from its enclosing machine; declare an `asm machine` for a checked return",
        )),
        AsmInstructionShape::JumpZeroFlag { .. } => Err(error(
            mnemonic_site,
            ResolutionRefusalKind::InvalidAssemblyControlFlow,
            format!(
                "{} requires a declared local assembly label",
                mnemonic.as_str(syntax_trees)
            ),
        )),
        AsmInstructionShape::Subtract
        | AsmInstructionShape::SubtractThreeOperand
        | AsmInstructionShape::Add
        | AsmInstructionShape::Compare
        | AsmInstructionShape::Test
        | AsmInstructionShape::RegisterMove => {
            let destination = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let first_source = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let three_operand = contract.shape == AsmInstructionShape::SubtractThreeOperand;
            let (left, source) = if three_operand {
                let right = operands
                    .next()
                    .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
                (first_source, right)
            } else {
                (destination, first_source)
            };
            let mnemonic_spelling = mnemonic.as_str(syntax_trees);
            reject_bracketed_asm_operand(
                syntax_trees,
                mnemonic_site,
                mnemonic_spelling,
                destination,
            )?;
            if three_operand {
                reject_bracketed_asm_operand(syntax_trees, mnemonic_site, mnemonic_spelling, left)?;
            }
            reject_bracketed_asm_operand(syntax_trees, mnemonic_site, mnemonic_spelling, source)?;
            let dst_ident = bare_identifier_str(syntax_trees, destination);
            let src_ident = bare_identifier_str(syntax_trees, source);
            if contract.shape == AsmInstructionShape::RegisterMove {
                let dst_is_cr2 = dst_ident == Some("cr2");
                let src_is_cr2 = src_ident == Some("cr2");
                let dst_is_cr3 = dst_ident == Some("cr3");
                let src_is_cr3 = src_ident == Some("cr3");
                if dst_is_cr2 {
                    return Err(error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        "asm instruction `mov` cannot write read-only control register `cr2`",
                    ));
                }
                if dst_is_cr3 && (src_is_cr3 || src_is_cr2) {
                    return Err(error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        if src_is_cr3 {
                            "asm instruction `mov` cannot transfer `cr3` directly to `cr3`"
                        } else {
                            "asm instruction `mov` cannot transfer `cr2` directly to `cr3`"
                        },
                    ));
                }
                if dst_is_cr3 {
                    let Some(AsmCatalogEntry::Contract(cr3_contract)) =
                        asm_catalog_entry("write_cr3")
                    else {
                        unreachable!("write_cr3 contract must exist");
                    };
                    let arguments = syntax_trees.expressions.insert_expression_handles([source]);
                    if operands.next().is_some() {
                        return Err(error(
                            mnemonic_site,
                            ResolutionRefusalKind::InvalidAssemblyOperand,
                            format!(
                                "assembly instruction `{}` has extra operands",
                                mnemonic.as_str(syntax_trees)
                            ),
                        ));
                    }
                    return Ok(PreparedInstruction::new(
                        asm_intrinsic_call(syntax_trees, mnemonic, "asm#write_cr3", arguments),
                        cr3_contract,
                    ));
                }
                if src_is_cr2 {
                    let Some(AsmCatalogEntry::Contract(cr2_contract)) =
                        asm_catalog_entry("read_cr2")
                    else {
                        unreachable!("read_cr2 contract must exist");
                    };
                    if operands.next().is_some() {
                        return Err(error(
                            mnemonic_site,
                            ResolutionRefusalKind::InvalidAssemblyOperand,
                            format!(
                                "assembly instruction `{}` has extra operands",
                                mnemonic.as_str(syntax_trees)
                            ),
                        ));
                    }
                    return Ok(PreparedInstruction::new(
                        asm_intrinsic_result_assignment(
                            syntax_trees,
                            mnemonic,
                            "asm#read_cr2",
                            HandleSpan::empty(),
                            destination,
                        ),
                        cr2_contract,
                    ));
                }
                if src_is_cr3 {
                    let Some(AsmCatalogEntry::Contract(cr3_contract)) =
                        asm_catalog_entry("read_cr3")
                    else {
                        unreachable!("read_cr3 contract must exist");
                    };
                    if operands.next().is_some() {
                        return Err(error(
                            mnemonic_site,
                            ResolutionRefusalKind::InvalidAssemblyOperand,
                            format!(
                                "assembly instruction `{}` has extra operands",
                                mnemonic.as_str(syntax_trees)
                            ),
                        ));
                    }
                    return Ok(PreparedInstruction::new(
                        asm_intrinsic_result_assignment(
                            syntax_trees,
                            mnemonic,
                            "asm#read_cr3",
                            HandleSpan::empty(),
                            destination,
                        ),
                        cr3_contract,
                    ));
                }
            }
            if dst_ident == Some("zf") {
                return Err(error(
                    mnemonic_site,
                    ResolutionRefusalKind::InvalidAssemblyOperand,
                    "mov/sub/subs/add/cmp cannot directly write ZF; its version is established by the catalog arithmetic result",
                ));
            }
            let left_ident = if three_operand {
                bare_identifier_str(syntax_trees, left)
            } else {
                dst_ident
            };
            let dst_reg_target = dst_ident
                .and_then(scratch_register)
                .map(|(_, target, _)| target);
            let left_reg_target = if three_operand {
                left_ident
                    .and_then(scratch_register)
                    .map(|(_, target, _)| target)
            } else {
                dst_reg_target
            };
            let src_reg_target = src_ident
                .and_then(scratch_register)
                .map(|(_, target, _)| target);
            for target in [dst_reg_target, left_reg_target, src_reg_target]
                .into_iter()
                .flatten()
            {
                contract.target = contract.target.intersect(target).ok_or_else(|| {
                    error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        "assembly instruction and register operands require incompatible targets",
                    )
                })?;
            }
            let producer = arithmetic_flag_producer(contract.shape);
            let value = if let Some(producer) = producer {
                let spelling = mnemonic.as_str(syntax_trees);
                let ExpressionNode::Name {
                    application: path_application,
                    ..
                } = syntax_trees.expressions.expression(destination)
                else {
                    return Err(error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        format!("{spelling} requires a modeled 32-bit register destination"),
                    ));
                };
                if path_application.is_some() {
                    return Err(error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        format!("{spelling} requires an unapplied modeled register destination"),
                    ));
                }
                let Some(register_target) = dst_reg_target else {
                    return Err(error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        format!("{spelling} requires a modeled 32-bit register destination"),
                    ));
                };
                if three_operand && left_reg_target != Some(register_target) {
                    return Err(error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        format!("{spelling} requires a modeled 32-bit register left input"),
                    ));
                }
                if contract.shape == AsmInstructionShape::Compare {
                    contract.clobbers = match register_target {
                        AsmTargetApplicability::Aarch64 => &["nzcv"],
                        _ => &["rflags"],
                    };
                }
                let admitted_source = match syntax_trees.expressions.expression(source) {
                    ExpressionNode::Integer(literal) => literal.value_u64().is_some_and(|value| {
                        value <= u32::MAX as u64
                            && (register_target != AsmTargetApplicability::Aarch64
                                || value <= 4095
                                || (value & 4095 == 0 && value >> 12 <= 4095))
                    }),
                    _ => src_reg_target == Some(register_target),
                };
                if !admitted_source {
                    return Err(error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        format!(
                            "{spelling} requires a modeled 32-bit register or a fitting unsigned 32-bit immediate source"
                        ),
                    ));
                }
                let same_register = left_ident.is_some() && left_ident == src_ident;
                match producer {
                    generated_statements::ArithmeticFlagProducer::Subtract => {
                        generated_statements::subtraction(syntax_trees, left, source)
                    }
                    generated_statements::ArithmeticFlagProducer::Add => {
                        generated_statements::addition(syntax_trees, left, source)
                    }
                    generated_statements::ArithmeticFlagProducer::BitwiseAnd => {
                        if same_register {
                            left
                        } else {
                            generated_statements::bitwise_and(syntax_trees, left, source)
                        }
                    }
                }
            } else {
                source
            };
            let result = if matches!(
                contract.shape,
                AsmInstructionShape::Compare | AsmInstructionShape::Test
            ) {
                generated_statements::name(syntax_trees, "asm#comparison_result")
            } else {
                destination
            };
            let statement =
                syntax_trees
                    .statements
                    .insert(StatementNode::Assignment(TableAssignment {
                        target: result,
                        value,
                    }));
            let arithmetic = producer.map(|producer| Arithmetic {
                left,
                right: source,
                result,
                primitive: value,
                producer,
            });
            Ok(PreparedInstruction {
                statement,
                contract,
                arithmetic,
            })
        }
        AsmInstructionShape::MemoryTransfer(kind) => {
            let first = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let second = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let mnemonic_spelling = mnemonic.as_str(syntax_trees);
            reject_bracketed_asm_operand(syntax_trees, mnemonic_site, mnemonic_spelling, first)?;
            reject_bracketed_asm_operand(syntax_trees, mnemonic_site, mnemonic_spelling, second)?;
            let (target, value) = match kind {
                AsmMemoryTransferKind::Load => (first, second),
                AsmMemoryTransferKind::Store => (second, first),
            };
            Ok(PreparedInstruction::new(
                syntax_trees
                    .statements
                    .insert(StatementNode::Assignment(TableAssignment { target, value })),
                contract,
            ))
        }
        AsmInstructionShape::JumpState => {
            let AssemblyOperands::Transition(target) = instruction.operands else {
                return Err(error(
                    mnemonic_site,
                    ResolutionRefusalKind::InvalidAssemblyControlFlow,
                    "assembly jump requires a label or an enclosing transition target",
                ));
            };
            Ok(PreparedInstruction::new(
                syntax_trees
                    .statements
                    .insert(StatementNode::Transition(TableTransition {
                        patterns: HandleSpan::empty(),
                        target,
                        continuation: TransitionTargetHandle::invalid(),
                        guard: TransitionGuardNode::Always,
                        proof_selectors: HandleSpan::empty(),
                        exit: TransitionExit::Ordinary,
                        subject_count: 0,
                        ends_dispatch: true,
                        source_span: Default::default(),
                    })),
                contract,
            ))
        }
        AsmInstructionShape::Halt => Ok(PreparedInstruction::new(
            asm_intrinsic_call(syntax_trees, mnemonic, "asm#hlt", HandleSpan::empty()),
            contract,
        )),
        AsmInstructionShape::SwapGsBase => Ok(PreparedInstruction::new(
            asm_intrinsic_call(syntax_trees, mnemonic, "asm#swapgs", HandleSpan::empty()),
            contract,
        )),
        AsmInstructionShape::SoftwareInterrupt => {
            let vector = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let arguments = syntax_trees.expressions.insert_expression_handles([vector]);
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(syntax_trees, mnemonic, "asm#int", arguments),
                contract,
            ))
        }
        AsmInstructionShape::PortOut
        | AsmInstructionShape::PortOut16
        | AsmInstructionShape::PortOut32 => {
            let port = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let value = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let arguments = syntax_trees
                .expressions
                .insert_expression_handles([port, value]);
            let intrinsic = match contract.shape {
                AsmInstructionShape::PortOut => "asm#port_out",
                AsmInstructionShape::PortOut16 => "asm#port_out16",
                AsmInstructionShape::PortOut32 => "asm#port_out32",
                _ => unreachable!(),
            };
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(syntax_trees, mnemonic, intrinsic, arguments),
                contract,
            ))
        }
        AsmInstructionShape::PortIn
        | AsmInstructionShape::PortIn16
        | AsmInstructionShape::PortIn32 => {
            let destination = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let port = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let arguments = syntax_trees.expressions.insert_expression_handles([port]);
            let intrinsic = match contract.shape {
                AsmInstructionShape::PortIn => "asm#port_in",
                AsmInstructionShape::PortIn16 => "asm#port_in16",
                AsmInstructionShape::PortIn32 => "asm#port_in32",
                _ => unreachable!(),
            };
            let statement = asm_intrinsic_result_assignment(
                syntax_trees,
                mnemonic,
                intrinsic,
                arguments,
                destination,
            );
            Ok(PreparedInstruction::new(statement, contract))
        }
        AsmInstructionShape::TimeStampCounterRead => {
            let destination = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let statement = asm_intrinsic_result_assignment(
                syntax_trees,
                mnemonic,
                "asm#rdtsc",
                HandleSpan::empty(),
                destination,
            );
            Ok(PreparedInstruction::new(statement, contract))
        }
        AsmInstructionShape::MemoryFence(kind) => {
            let kind = if kind.target() == AsmTargetApplicability::Aarch64 {
                let option = operands
                    .next()
                    .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
                let value = bare_identifier_str(syntax_trees, option)
                    .and_then(AsmFenceKind::from_aarch64_option);
                value.ok_or_else(|| {
                    error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        "dmb requires an explicit supported full-system option: ld, st, or sy",
                    )
                })?
            } else {
                kind
            };
            intrinsic_instruction(
                syntax_trees,
                mnemonic,
                kind.intrinsic_name(),
                language_core::inline_assembly::AsmInstructionContract::memory_fence(kind),
            )
        }
        AsmInstructionShape::InterruptControl(kind) => {
            intrinsic_instruction(syntax_trees, mnemonic, kind.intrinsic_name(), contract)
        }
        AsmInstructionShape::InstructionSerialization(kind) => {
            intrinsic_instruction(syntax_trees, mnemonic, kind.intrinsic_name(), contract)
        }
        AsmInstructionShape::SchedulingHint(kind) => {
            intrinsic_instruction(syntax_trees, mnemonic, kind.intrinsic_name(), contract)
        }
        AsmInstructionShape::CacheOperation(kind) => Ok(PreparedInstruction::new(
            asm_intrinsic_call(
                syntax_trees,
                mnemonic,
                kind.intrinsic_name(),
                HandleSpan::empty(),
            ),
            contract,
        )),
        AsmInstructionShape::FlagsSnapshot => {
            let destination = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let statement = asm_intrinsic_result_assignment(
                syntax_trees,
                mnemonic,
                "asm#pushfq",
                HandleSpan::empty(),
                destination,
            );
            Ok(PreparedInstruction::new(statement, contract))
        }
        AsmInstructionShape::FlagsRestore => {
            let source = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let is_place = matches!(
                syntax_trees.expressions.expression(source),
                ExpressionNode::Name {
                    application: None,
                    ..
                } | ExpressionNode::Member(_)
                    | ExpressionNode::Indexed(_)
            ) || matches!(
                syntax_trees.expressions.expression(source),
                ExpressionNode::Unary(unary)
                    if unary.operator == syntax_trees::expression::UnaryOperator::Dereference
            );
            if !is_place {
                return Err(error(
                    mnemonic_site,
                    ResolutionRefusalKind::InvalidAssemblyOperand,
                    "asm instruction `popfq` requires a saved-flags `u64` place, not a literal or computed value",
                ));
            }
            let arguments = syntax_trees.expressions.insert_expression_handles([source]);
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(syntax_trees, mnemonic, "asm#popfq", arguments),
                contract,
            ))
        }
        AsmInstructionShape::MsrRead => {
            let destination = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let index = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let arguments = syntax_trees.expressions.insert_expression_handles([index]);
            let statement = asm_intrinsic_result_assignment(
                syntax_trees,
                mnemonic,
                "asm#rdmsr",
                arguments,
                destination,
            );
            Ok(PreparedInstruction::new(statement, contract))
        }
        AsmInstructionShape::MsrWrite => {
            let index = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let value = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let arguments = syntax_trees
                .expressions
                .insert_expression_handles([index, value]);
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(syntax_trees, mnemonic, "asm#wrmsr", arguments),
                contract,
            ))
        }
        AsmInstructionShape::ControlRegisterRead(register) => {
            let destination = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let statement = asm_intrinsic_result_assignment(
                syntax_trees,
                mnemonic,
                register.read_intrinsic_name(),
                HandleSpan::empty(),
                destination,
            );
            Ok(PreparedInstruction::new(statement, contract))
        }
        AsmInstructionShape::ControlRegisterWrite(register) => {
            let source = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let arguments = syntax_trees.expressions.insert_expression_handles([source]);
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(
                    syntax_trees,
                    mnemonic,
                    register
                        .write_intrinsic_name()
                        .expect("writable control-register shape"),
                    arguments,
                ),
                contract,
            ))
        }
        AsmInstructionShape::SystemRegisterRead(register) => {
            let destination = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let statement = asm_intrinsic_result_assignment(
                syntax_trees,
                mnemonic,
                register.read_intrinsic_name(),
                HandleSpan::empty(),
                destination,
            );
            Ok(PreparedInstruction::new(statement, contract))
        }
        AsmInstructionShape::SystemRegisterWrite(register) => {
            let source = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let arguments = syntax_trees.expressions.insert_expression_handles([source]);
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(
                    syntax_trees,
                    mnemonic,
                    register
                        .write_intrinsic_name()
                        .expect("writable system-register shape"),
                    arguments,
                ),
                contract,
            ))
        }
        AsmInstructionShape::GlobalDescriptorTable(operation) => {
            let operand = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let arguments = syntax_trees
                .expressions
                .insert_expression_handles([operand]);
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(
                    syntax_trees,
                    mnemonic,
                    operation.intrinsic_name(),
                    arguments,
                ),
                contract,
            ))
        }
        AsmInstructionShape::FxState(operation) => {
            let operand = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            reject_bracketed_asm_operand(
                syntax_trees,
                mnemonic_site,
                mnemonic.as_str(syntax_trees),
                operand,
            )?;
            let arguments = syntax_trees
                .expressions
                .insert_expression_handles([operand]);
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(
                    syntax_trees,
                    mnemonic,
                    operation.intrinsic_name(),
                    arguments,
                ),
                contract,
            ))
        }
        AsmInstructionShape::PrivilegeExit(kind) => {
            let collected: Vec<ExpressionHandle> = operands.by_ref().collect();
            let mnemonic_spelling = mnemonic.as_str(syntax_trees);
            for &operand in &collected {
                reject_bracketed_asm_operand(
                    syntax_trees,
                    mnemonic_site,
                    mnemonic_spelling,
                    operand,
                )?;
            }
            match kind {
                AsmPrivilegeExitKind::InterruptReturn
                | AsmPrivilegeExitKind::InterruptReturnFullContext => {
                    if !matches!(collected.len(), 1 | 2 | 5 | 6) {
                        return Err(error(
                            mnemonic_site,
                            ResolutionRefusalKind::InvalidAssemblyOperand,
                            "asm instruction `iretq` requires a 5-qword hardware frame (`rip, cs, rflags, rsp, ss` or `@frame` of `[u64; 5]`), optionally followed by `@regs` of `[u64; 15]`",
                        ));
                    }
                }
                AsmPrivilegeExitKind::SystemReturn
                | AsmPrivilegeExitKind::SystemReturnFullContext => {
                    if !matches!(collected.len(), 2 | 4) {
                        return Err(error(
                            mnemonic_site,
                            ResolutionRefusalKind::InvalidAssemblyOperand,
                            "asm instruction `sysret`/`sysretq` requires either `rip, rflags` or full-context `rip, rflags, user_rsp, @regs`",
                        ));
                    }
                }
            }
            let arguments = syntax_trees
                .expressions
                .insert_expression_handles(collected);
            Ok(PreparedInstruction::new(
                asm_intrinsic_call(syntax_trees, mnemonic, kind.intrinsic_name(), arguments),
                contract,
            ))
        }
        AsmInstructionShape::PackedInteger(primitive) => {
            let destination = operands
                .next()
                .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
            let mut inputs = Vec::with_capacity(primitive.inputs());
            for _ in 0..primitive.inputs() {
                inputs.push(
                    operands.next().ok_or_else(|| {
                        missing_operand_error(syntax_trees, mnemonic, mnemonic_site)
                    })?,
                );
            }
            let immediate_count = primitive.immediates();
            let mut machine_arguments = Vec::with_capacity(immediate_count);
            let mnemonic_spelling = mnemonic.as_str(syntax_trees);
            for &operand in std::iter::once(&destination).chain(&inputs) {
                reject_bracketed_asm_operand(
                    syntax_trees,
                    mnemonic_site,
                    mnemonic_spelling,
                    operand,
                )?;
                if bare_identifier_str(syntax_trees, operand)
                    .and_then(scratch_register)
                    .is_some()
                {
                    return Err(error(
                        mnemonic_site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        format!(
                            "asm instruction `{mnemonic_spelling}` reads and writes typed array places, not \
                             scratch registers"
                        ),
                    ));
                }
            }
            for _ in 0..immediate_count {
                let immediate = operands
                    .next()
                    .ok_or_else(|| missing_operand_error(syntax_trees, mnemonic, mnemonic_site))?;
                machine_arguments.push(packed_immediate(
                    syntax_trees,
                    mnemonic_site,
                    mnemonic_spelling,
                    immediate,
                )?);
            }
            // The shared formals lend owned arrays and forward existing references.
            let arguments = syntax_trees.expressions.insert_expression_handles(inputs);
            // The parser imported the contracts under this alias for every file
            // that spells a packed instruction.
            let target = Identifier::new(
                format!(
                    "|{}|::{}",
                    language_core::inline_assembly::PACKED_INTEGER_CONTRACTS_ALIAS,
                    primitive.mnemonic()
                ),
                mnemonic.source_span(),
            );
            let member = syntax_trees
                .expressions
                .append_identifier_path_member(target.clone());
            let callee = syntax_trees.expressions.insert(ExpressionNode::Name {
                members: HandleSpan::from_parts(member, 1),
                application: None,
            });
            let value = syntax_trees
                .expressions
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    callee,
                    target_is_static: true,
                    receiver: ExpressionHandle::invalid(),
                    target,
                    lifetime_arguments: Box::default(),
                    machine_arguments: machine_arguments.into_boxed_slice(),
                    arguments,
                    evidence_arguments: Default::default(),
                    operational_acknowledgement: Default::default(),
                })));
            syntax_trees
                .expressions
                .set_source_span(value, mnemonic_site);
            Ok(PreparedInstruction::new(
                syntax_trees
                    .statements
                    .insert(StatementNode::Assignment(TableAssignment {
                        target: destination,
                        value,
                    })),
                contract,
            ))
        }
        AsmInstructionShape::DerivedExit | AsmInstructionShape::DescriptorTableLoad => {
            unreachable!("deriver-only instructions refuse before source lowering")
        }
    }?;
    if operands.next().is_some() {
        return Err(error(
            mnemonic_site,
            ResolutionRefusalKind::InvalidAssemblyOperand,
            format!(
                "assembly instruction `{}` has extra operands",
                mnemonic.as_str(syntax_trees)
            ),
        ));
    }
    Ok(prepared)
}
