//! Turn authored assembly into the branches, value operations and scratch bindings consumed by resolution.
mod flags;
mod generated_statements;
mod instructions;

use diagnostics::{Diagnostic, ResolutionRefusalKind};
use instructions::prepare_instruction;
use language_core::inline_assembly::{
    AsmCatalogEntry, AsmInstructionShape, AsmSchedulingHintKind, AsmTargetApplicability,
    asm_catalog_entry, is_unmodeled_aarch64_scratch_view, scratch_register,
};
use source_text::SourceSpan;
use syntax_trees::{
    SyntaxTrees,
    expression::{ExpressionHandle, ExpressionNode},
    identifier::Identifier,
    statement::{AssemblyExit, AssemblyOperands, AuthoredAssembly, StatementHandle, StatementNode},
};

fn error(span: SourceSpan, kind: ResolutionRefusalKind, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_refusal_kind(kind)
        .with_source_span(span)
}

pub(crate) fn prepare(syntax: &mut SyntaxTrees) -> Result<(), Vec<Diagnostic>> {
    if !syntax.statements.has_authored_assemblies() {
        return Ok(());
    }
    let bodies: Vec<_> = syntax
        .items
        .statement_bodies()
        .filter(|(_, body)| {
            syntax.items.statements(*body).iter().any(|statement| {
                matches!(
                    syntax.statements.statement(*statement),
                    StatementNode::AuthoredAssembly(_)
                )
            })
        })
        .collect();
    for (owner, body) in bodies {
        let source_body = syntax.items.statements(body).to_vec();
        let mut prepared = Vec::with_capacity(source_body.len());
        let mut target = *syntax.items.assembly_target_requirement_mut(owner);
        for statement in source_body {
            if let StatementNode::AuthoredAssembly(handle) = syntax.statements.statement(statement)
            {
                // Rebinding register names and synthesizing flags only touches this block's operands.
                // The private tree also keeps instruction scans independent of package size.
                let mut local = SyntaxTrees::new(syntax.source_id);
                local.text.retain_from(&syntax.text);
                let assembly = syntax.statements.authored_assembly(*handle);
                let scope = syntax.expressions.expression_count();
                let (statements, requirement) =
                    expand(syntax, &mut local, assembly, scope).map_err(|error| vec![error])?;
                target = target.intersect(requirement).ok_or_else(|| {
                    vec![error(
                        assembly.source_span,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        "assembly regions in one body require incompatible targets",
                    )]
                })?;
                prepared.extend(syntax.copy_statements_from(&local, &statements));
            } else {
                prepared.push(statement);
            }
        }
        let mut body = arena::HandleSpan::empty();
        for statement in prepared {
            body.push_contiguous(syntax.items.append_statement_handle(statement));
        }
        syntax.items.set_statement_body(owner, body);
        *syntax.items.assembly_target_requirement_mut(owner) = target;
    }
    Ok(())
}

fn expand(
    source: &SyntaxTrees,
    syntax_trees: &mut SyntaxTrees,
    contract: &AuthoredAssembly,
    scope: usize,
) -> Result<(Vec<StatementHandle>, AsmTargetApplicability), Diagnostic> {
    let span = contract.source_span;
    let mut target_requirement = AsmTargetApplicability::Any;
    let mut blocks = Vec::with_capacity(contract.blocks.len());
    let mut primitives = Vec::new();
    let body_requires: Vec<_> = contract
        .requires
        .iter()
        .map(|&value| syntax_trees.copy_expression_from(source, value))
        .collect();
    let body_ensures: Vec<_> = contract
        .ensures
        .iter()
        .map(|&value| syntax_trees.copy_expression_from(source, value))
        .collect();
    let mut flags = flags::HardwareFlags::default();
    let mut realized_clobbers: Vec<&'static str> = Vec::new();
    let mut block_clobbers: Vec<&'static str> = Vec::new();
    let mut entry_register_inits = Vec::with_capacity(contract.registers.len());
    let mut entry_register_writes = Vec::with_capacity(contract.registers.len());
    if !contract.registers.is_empty() {
        if !contract.is_machine_body {
            return Err(error(
                span,
                ResolutionRefusalKind::InvalidAssemblyOperand,
                "assembly `registers` initialization is only permitted on an independently entered `asm machine`",
            ));
        }
        let mut bound_registers: Vec<&str> = Vec::with_capacity(contract.registers.len());
        for (binding_index, (register, expression)) in contract.registers.iter().enumerate() {
            let reg_name = register.as_str(source);
            let Some((_, register_target, clobber)) = scratch_register(reg_name) else {
                return Err(error(
                    register.source_span(),
                    ResolutionRefusalKind::InvalidAssemblyOperand,
                    format!(
                        "assembly `registers` binding `{reg_name}` requires a modeled 32-bit working register"
                    ),
                ));
            };
            if bound_registers.contains(&reg_name) {
                return Err(error(
                    register.source_span(),
                    ResolutionRefusalKind::InvalidAssemblyOperand,
                    format!("assembly `registers` binds `{reg_name}` more than once"),
                ));
            }
            bound_registers.push(reg_name);
            target_requirement =
                target_requirement
                    .intersect(register_target)
                    .ok_or_else(|| {
                        error(
                            register.source_span(),
                            ResolutionRefusalKind::InvalidAssemblyOperand,
                            "assembly `registers` bindings require incompatible targets",
                        )
                    })?;
            insert_sorted_unique(&mut realized_clobbers, clobber);
            let copied_value = syntax_trees.copy_expression_from(source, *expression);
            let temp_name = format!("asm#reg_init#{scope}#{binding_index}");
            let temp_type = generated_statements::unsigned_type(syntax_trees);
            entry_register_inits.push(syntax_trees.statements.insert(StatementNode::LocalData(
                syntax_trees::statement::TableLocalData {
                    role: Default::default(),
                    name: Identifier::generated(&temp_name),
                    type_reference: temp_type,
                    initial_value: copied_value,
                    is_mutable: false,
                    relevance: Default::default(),
                    pattern_fields: Default::default(),
                },
            )));
            let target = generated_statements::name(syntax_trees, reg_name);
            let value = generated_statements::name(syntax_trees, &temp_name);
            entry_register_writes.push(syntax_trees.statements.insert(StatementNode::Assignment(
                syntax_trees::statement::TableAssignment { target, value },
            )));
        }
    }
    // Whether every instruction only moves or computes typed Omega places.
    let mut place_forms_only = true;

    for (index, authored) in contract.blocks.iter().enumerate() {
        block_clobbers.clear();
        let mut requires = Vec::new();
        if index == 0 {
            requires.extend_from_slice(&body_requires);
        }
        requires.extend(
            authored
                .requires
                .iter()
                .map(|&value| syntax_trees.copy_expression_from(source, value)),
        );
        let mut block = PreparedBlock {
            label: authored
                .label
                .clone()
                .unwrap_or_else(|| Identifier::generated("asm#entry")),
            requires,
            ensures: authored
                .ensures
                .iter()
                .map(|&value| syntax_trees.copy_expression_from(source, value))
                .collect(),
            ranking: authored
                .ranking
                .iter()
                .map(|&value| syntax_trees.copy_expression_from(source, value))
                .collect(),
            instructions: if index == 0 {
                std::mem::take(&mut entry_register_writes)
            } else {
                Vec::new()
            },
            ..Default::default()
        };
        for instruction in &authored.instructions {
            let site = instruction.source_span;
            if !matches!(block.exit, AssemblyExit::Fallthrough) {
                return Err(error(
                    site,
                    ResolutionRefusalKind::InvalidAssemblyControlFlow,
                    "an asm control transfer must be the final instruction in its block (including a labeled block)",
                ));
            }
            let catalog_entry = asm_catalog_entry(instruction.mnemonic.as_str(source));
            if contract.is_machine_body
                && matches!(
                    catalog_entry,
                    Some(AsmCatalogEntry::Contract(entry))
                        if entry.shape == AsmInstructionShape::CheckedReturn
                )
            {
                if !matches!(&instruction.operands, AssemblyOperands::Expressions(values) if values.is_empty())
                {
                    return Err(error(
                        site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        "a checked assembly return takes no operands",
                    ));
                }
                block.exit = AssemblyExit::Return;
                continue;
            }
            if let Some(AsmCatalogEntry::Contract(entry)) = catalog_entry
                && matches!(
                    entry.shape,
                    AsmInstructionShape::JumpState | AsmInstructionShape::JumpZeroFlag { .. }
                )
                && let AssemblyOperands::Expressions(ref values) = instruction.operands
                && let [operand] = values.as_ref()
                && let ExpressionNode::Name {
                    members,
                    application: None,
                } = source.expressions.expression(*operand)
                && let [label] = source.expressions.identifier_path_members(*members)
            {
                let label = label.clone();
                target_requirement =
                    target_requirement.intersect(entry.target).ok_or_else(|| {
                        error(
                            site,
                            ResolutionRefusalKind::InvalidAssemblyOperand,
                            "assembly body mixes incompatible catalog targets",
                        )
                    })?;
                block.exit = if let AsmInstructionShape::JumpZeroFlag { when_set } = entry.shape {
                    generated_statements::name(syntax_trees, "zf");
                    AssemblyExit::ZeroFlag(label, when_set)
                } else {
                    AssemblyExit::Jump(label)
                };
                continue;
            }
            let mut instruction = instruction.clone();
            syntax_trees.copy_assembly_operands_from(source, &mut instruction.operands);
            let instruction = prepare_instruction(syntax_trees, &instruction)?;
            place_forms_only &= matches!(
                instruction.contract.shape,
                AsmInstructionShape::RegisterMove
                    | AsmInstructionShape::MemoryTransfer(_)
                    | AsmInstructionShape::PackedInteger(_)
            ) && instruction.arithmetic.is_none();
            target_requirement = target_requirement
                .intersect(instruction.contract.target)
                .ok_or_else(|| {
                    error(
                        site,
                        ResolutionRefusalKind::InvalidAssemblyOperand,
                        "assembly body mixes incompatible catalog targets",
                    )
                })?;
            for &clobber in instruction.contract.clobbers {
                insert_sorted_unique(&mut block_clobbers, clobber);
            }
            flags.record(&instruction);
            block.has_no_local_post_state |= matches!(
                instruction.contract.shape,
                AsmInstructionShape::Halt
                    | AsmInstructionShape::DerivedExit
                    | AsmInstructionShape::PrivilegeExit(_)
            );
            if matches!(
                instruction.contract.shape,
                AsmInstructionShape::PrivilegeExit(_)
            ) {
                block.exit = AssemblyExit::PrivilegeExit;
            }
            match syntax_trees.statements.statement(instruction.statement) {
                StatementNode::Assignment(assignment) => {
                    if let ExpressionNode::Name {
                        members: path,
                        application: path_application,
                    } = syntax_trees.expressions.expression(assignment.target)
                        && path_application.is_none()
                        && let [name] = syntax_trees
                            .expressions
                            .identifier_path_members(path.to_owned())
                        && let Some((_, _, clobber)) = scratch_register(name.as_str(syntax_trees))
                    {
                        insert_sorted_unique(&mut block_clobbers, clobber);
                    }
                }
                StatementNode::Transition(_) => {
                    block.exit = AssemblyExit::EnclosingTransition;
                }
                _ => {}
            }
            if instruction.contract.shape
                != AsmInstructionShape::SchedulingHint(AsmSchedulingHintKind::Nop)
            {
                block.instructions.push(instruction.statement);
            }
            if let Some(arithmetic) = instruction.arithmetic {
                primitives.push(arithmetic.primitive);
                let flag = generated_statements::zero_flag(syntax_trees, arithmetic.result);
                let StatementNode::Assignment(flag_write) = syntax_trees.statements.statement(flag)
                else {
                    unreachable!()
                };
                primitives.push(flag_write.value);
                block.instructions.push(flag);
            }
        }
        if let Some(target) = &authored.adjacent {
            if !matches!(
                block.exit,
                AssemblyExit::Fallthrough | AssemblyExit::ZeroFlag(..)
            ) {
                return Err(error(
                    span,
                    ResolutionRefusalKind::InvalidAssemblyControlFlow,
                    "assembly transition after a terminating instruction is not yet supported",
                ));
            }
            let target_name = target.as_str(source);
            let next = contract.blocks.get(index + 1).filter(|next| {
                next.label
                    .as_ref()
                    .is_some_and(|label| label.as_str(source) == target_name)
                    && (next.parent == Some(index as u32) || next.parent == authored.parent)
            });
            if next.is_none() {
                return Err(error(
                    target.source_span(),
                    ResolutionRefusalKind::InvalidAssemblyControlFlow,
                    format!(
                        "assembly transition requires an adjacent visible block named `{target_name}`"
                    ),
                ));
            }
            if matches!(block.exit, AssemblyExit::Fallthrough) {
                block.exit = AssemblyExit::Adjacent;
            }
        }
        if contract.is_machine_body
            && (matches!(block.exit, AssemblyExit::Fallthrough)
                || (matches!(block.exit, AssemblyExit::ZeroFlag(..))
                    && authored.adjacent.is_none()))
        {
            return Err(error(
                span,
                ResolutionRefusalKind::InvalidAssemblyControlFlow,
                "an assembly machine block needs a complete explicit terminator",
            ));
        }
        if let Some(clobbers) = &authored.clobbers {
            let declared = sorted_unique_names(clobbers.iter().map(|name| name.as_str(source)));
            validate_asm_clobber_contract(&declared, &block_clobbers, span)?;
        }
        for &clobber in &block_clobbers {
            insert_sorted_unique(&mut realized_clobbers, clobber);
        }
        blocks.push(block);
    }
    for (index, block) in blocks.iter().enumerate() {
        if block.has_no_local_post_state && !block.ensures.is_empty() {
            return Err(error(
                span,
                ResolutionRefusalKind::InvalidAssemblyControlFlow,
                "asm `ensures` requires a falling-through block; this instruction has no local post-state",
            ));
        }
        let block_label = block.label.as_str(syntax_trees);
        if blocks[..index].iter().enumerate().any(|(previous, prior)| {
            prior.label.as_str(syntax_trees) == block_label
                && (!contract.is_machine_body
                    || contract.blocks[index].parent == contract.blocks[previous].parent)
        }) {
            return Err(error(
                span,
                ResolutionRefusalKind::InvalidAssemblyControlFlow,
                format!("assembly label `{block_label}` is declared more than once"),
            ));
        }
        if let AssemblyExit::Jump(label) | AssemblyExit::ZeroFlag(label, _) = &block.exit {
            let target_label = label.as_str(syntax_trees);
            if !blocks
                .iter()
                .any(|target| target.label.as_str(syntax_trees) == target_label)
            {
                return Err(error(
                    span,
                    ResolutionRefusalKind::InvalidAssemblyControlFlow,
                    format!("assembly jump names undeclared label `{target_label}`"),
                ));
            }
        }
    }
    let mut uses_scratch = false;
    for (_, node) in syntax_trees.expressions.iter_expressions() {
        let ExpressionNode::Name {
            members: path,
            application: path_application,
        } = node
        else {
            continue;
        };
        if path_application.is_some() {
            continue;
        }
        let [name] = syntax_trees
            .expressions
            .identifier_path_members(path.to_owned())
        else {
            continue;
        };
        let name = name.as_str(syntax_trees);
        if is_unmodeled_aarch64_scratch_view(name) {
            return Err(error(
                span,
                ResolutionRefusalKind::UnsupportedAssemblyInstruction,
                format!(
                    "unsupported AArch64 scratch register view `{name}`: register aliases require shared-bit state modeling"
                ),
            ));
        }
        if language_core::inline_assembly::is_unmodeled_x86_scratch_view(name) {
            return Err(error(
                span,
                ResolutionRefusalKind::UnsupportedAssemblyInstruction,
                format!(
                    "unsupported x86 scratch register view `{name}`: register aliases require shared-bit state modeling"
                ),
            ));
        }
        if !uses_scratch
            && generated_statements::NAMES
                .iter()
                .any(|register| !register.is_empty() && *register == name)
        {
            uses_scratch = true;
        }
    }
    if target_requirement == AsmTargetApplicability::Aarch64 && flags.observes() {
        return Err(error(
            span,
            ResolutionRefusalKind::InvalidAssemblyOperand,
            "x86 flags snapshots/restoration cannot observe AArch64 scratch state",
        ));
    }
    if uses_scratch && flags.restores {
        return Err(error(
            span,
            ResolutionRefusalKind::UnsupportedAssemblyInstruction,
            "scratch-register CFG flags cannot yet be combined with hardware popfq restoration",
        ));
    }
    let last = blocks.last_mut().expect("assembly has a nonempty block");
    if !contract.ensures.is_empty()
        && (!matches!(last.exit, AssemblyExit::Fallthrough) || last.has_no_local_post_state)
    {
        return Err(error(
            span,
            ResolutionRefusalKind::InvalidAssemblyControlFlow,
            "asm `ensures` requires a falling-through block at the body exit",
        ));
    }
    last.ensures.extend(body_ensures);
    if let Some(declared_clobbers) = &contract.clobbers {
        let declared = sorted_unique_names(
            declared_clobbers
                .iter()
                .map(|clobber| clobber.as_str(syntax_trees)),
        );
        validate_asm_clobber_contract(&declared, &realized_clobbers, span)?;
    }
    // Place instructions run as ordinary assignments. Only an earlier write
    // in this region can supply a working register's value.
    if !contract.is_machine_body
        && place_forms_only
        && primitives.is_empty()
        && !flags.observes()
        && !flags.restores
        && body_requires.is_empty()
        && let [block] = blocks.as_slice()
        && contract.blocks.len() == 1
        && contract.blocks[0].label.is_none()
        && matches!(block.exit, AssemblyExit::Fallthrough)
        && block.requires.is_empty()
        && block.ensures.is_empty()
        && block.ranking.is_empty()
    {
        let block = blocks.pop().expect("single block");
        if uses_scratch {
            let (_, mut statements) = generated_statements::bind(syntax_trees, scope);
            statements.extend(block.instructions);
            return Ok((statements, target_requirement));
        }
        return Ok((block.instructions, target_requirement));
    }
    flags.materialize(syntax_trees, &mut blocks, body_requires, &mut primitives);
    let (scratch, bindings) = generated_statements::bind(syntax_trees, scope);
    let blocks: Vec<_> = blocks
        .into_iter()
        .map(|block| syntax_trees::statement::AssemblyBlock {
            label: block.label,
            requires: syntax_trees
                .statements
                .insert_assembly_expressions(block.requires),
            ensures: syntax_trees
                .statements
                .insert_assembly_expressions(block.ensures),
            ranking: syntax_trees
                .statements
                .insert_assembly_expressions(block.ranking),
            instructions: syntax_trees
                .statements
                .insert_assembly_instructions(block.instructions),
            exit: block.exit,
        })
        .collect();
    let blocks = syntax_trees.statements.insert_assembly_blocks(blocks);
    let primitives = syntax_trees
        .statements
        .insert_assembly_expressions(primitives);
    let graph =
        syntax_trees
            .statements
            .insert_assembly(syntax_trees::statement::AssemblyControlFlow {
                is_machine_body: contract.is_machine_body,
                target_requirement,
                blocks,
                scratch,
                primitives,
            });
    let statement = syntax_trees
        .statements
        .insert(StatementNode::Assembly(graph));
    let mut statements = entry_register_inits;
    statements.extend(bindings);
    statements.push(statement);
    Ok((statements, target_requirement))
}

#[derive(Default)]
struct PreparedBlock {
    label: Identifier,
    requires: Vec<ExpressionHandle>,
    ensures: Vec<ExpressionHandle>,
    ranking: Vec<ExpressionHandle>,
    instructions: Vec<StatementHandle>,
    has_no_local_post_state: bool,
    exit: AssemblyExit,
}

fn insert_sorted_unique<T: Ord>(items: &mut Vec<T>, value: T) {
    if let Some(last) = items.last() {
        match last.cmp(&value) {
            std::cmp::Ordering::Less => {
                items.push(value);
                return;
            }
            std::cmp::Ordering::Equal => return,
            std::cmp::Ordering::Greater => {}
        }
    } else {
        items.push(value);
        return;
    }
    if let Err(index) = items.binary_search(&value) {
        items.insert(index, value);
    }
}

fn sorted_unique_names<'a>(names: impl IntoIterator<Item = &'a str>) -> Vec<&'a str> {
    let mut out: Vec<&'a str> = names.into_iter().collect();
    if out.len() > 1 && !out.windows(2).all(|pair| pair[0] < pair[1]) {
        out.sort_unstable();
        out.dedup();
    }
    out
}

fn validate_asm_clobber_contract(
    declared: &[&str],
    realized: &[&'static str],
    span: SourceSpan,
) -> Result<(), Diagnostic> {
    if declared == realized {
        return Ok(());
    }
    let mut missing = Vec::new();
    let mut extra = Vec::new();
    let (mut d_idx, mut r_idx) = (0usize, 0usize);
    while d_idx < declared.len() && r_idx < realized.len() {
        match declared[d_idx].cmp(realized[r_idx]) {
            std::cmp::Ordering::Equal => {
                d_idx += 1;
                r_idx += 1;
            }
            std::cmp::Ordering::Less => {
                extra.push(declared[d_idx]);
                d_idx += 1;
            }
            std::cmp::Ordering::Greater => {
                missing.push(realized[r_idx]);
                r_idx += 1;
            }
        }
    }
    extra.extend_from_slice(&declared[d_idx..]);
    missing.extend_from_slice(&realized[r_idx..]);

    let mut details = Vec::new();
    if !missing.is_empty() {
        details.push(format!("missing {}", format_asm_registers(&missing)));
    }
    if !extra.is_empty() {
        details.push(format!("not clobbered {}", format_asm_registers(&extra)));
    }
    Err(error(
        span,
        ResolutionRefusalKind::InvalidAssemblyClobber,
        format!(
            "asm `clobbers` must exactly match the realized instruction contract: {}",
            details.join("; ")
        ),
    ))
}

fn format_asm_registers(registers: &[&str]) -> String {
    registers
        .iter()
        .map(|register| format!("`{register}`"))
        .collect::<Vec<_>>()
        .join(", ")
}
