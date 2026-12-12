/* Resolve one assembly scope without flattening its instruction paths. */

use super::statement_nodes::{lower_statement_expression, lower_statement_node};
use crate::lowering::lowerer::Lowerer;
use crate::source_resolved::statement::{AssemblyBlock, AssemblyControlFlow, AssemblyExit};
use arena::{Handle, HandleSpan};
use diagnostics::Diagnostic;
use syntax_trees::{SyntaxTrees, statement as syntax};

fn lower_assembly_expressions(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    source: HandleSpan<syntax_trees::expression::ExpressionHandle>,
) -> Result<HandleSpan<crate::source_resolved::expression::ExpressionHandle>, Diagnostic> {
    let expressions = syntax_trees.statements.assembly_expressions(source);
    if expressions.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let mut lowered = Vec::with_capacity(expressions.len());
    for expression in expressions {
        lowered.push(lower_statement_expression(
            lowerer,
            syntax_trees,
            *expression,
        )?);
    }
    Ok(lowerer
        .symbol_resolved_trees
        .tables
        .declarations
        .assembly_expressions
        .insert_many(lowered))
}

pub(super) fn lower(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    handle: Handle<syntax::AssemblyControlFlow>,
    statement_index: usize,
) -> Result<Handle<AssemblyControlFlow>, Diagnostic> {
    let graph = syntax_trees.statements.assembly(handle);
    let source_blocks = syntax_trees.statements.assembly_blocks(graph.blocks);
    let mut blocks = Vec::with_capacity(source_blocks.len());
    for block in source_blocks {
        let source_instructions = syntax_trees
            .statements
            .assembly_instructions(block.instructions);
        let mut instructions = Vec::with_capacity(source_instructions.len());
        for handle in source_instructions {
            instructions.extend(lower_statement_node(
                lowerer,
                syntax_trees,
                syntax_trees.statements.statement(*handle),
                statement_index + instructions.len(),
                false,
            )?);
        }
        let requires = lower_assembly_expressions(lowerer, syntax_trees, block.requires)?;
        let ensures = lower_assembly_expressions(lowerer, syntax_trees, block.ensures)?;
        let ranking = lower_assembly_expressions(lowerer, syntax_trees, block.ranking)?;
        let declarations = &mut lowerer.symbol_resolved_trees.tables.declarations;
        let instructions = if instructions.is_empty() {
            HandleSpan::empty()
        } else {
            declarations.state_statements.insert_many(instructions)
        };
        blocks.push(AssemblyBlock {
            label: crate::lowering::name::lower_name(syntax_trees, &block.label),
            requires,
            ensures,
            ranking,
            instructions,
            statement_nodes: HandleSpan::empty(),
            exit: match block.exit {
                syntax::AssemblyExit::Fallthrough => AssemblyExit::Fallthrough,
                syntax::AssemblyExit::Adjacent => AssemblyExit::Adjacent,
                syntax::AssemblyExit::Return => AssemblyExit::Return,
                syntax::AssemblyExit::PrivilegeExit => AssemblyExit::PrivilegeExit,
                syntax::AssemblyExit::EnclosingTransition => AssemblyExit::EnclosingTransition,
                syntax::AssemblyExit::Jump(_) => AssemblyExit::Jump(Handle::invalid()),
                syntax::AssemblyExit::ZeroFlag(_, when_set) => {
                    AssemblyExit::ZeroFlag(Handle::invalid(), when_set)
                }
            },
        });
    }
    let primitives = lower_assembly_expressions(lowerer, syntax_trees, graph.primitives)?;
    let mut scratch = [crate::source_resolved::expression::ExpressionHandle::invalid();
        language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT];
    for (target, source) in scratch.iter_mut().zip(graph.scratch) {
        if source.is_valid() {
            *target = lower_statement_expression(lowerer, syntax_trees, source)?;
        }
    }
    let declarations = &mut lowerer.symbol_resolved_trees.tables.declarations;
    let blocks = if blocks.is_empty() {
        HandleSpan::empty()
    } else {
        declarations.assembly_blocks.insert_many(blocks)
    };
    for (handle, source_block) in blocks.handles().zip(source_blocks) {
        if let syntax::AssemblyExit::Jump(label) | syntax::AssemblyExit::ZeroFlag(label, _) =
            &source_block.exit
        {
            let target_label = label.as_str(syntax_trees);
            let Some(index) = source_blocks
                .iter()
                .position(|block| block.label.as_str(syntax_trees) == target_label)
            else {
                return Err(Diagnostic::error(format!(
                    "assembly jump has no local label `{target_label}`",
                ))
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidAssemblyControlFlow,
                ));
            };
            let target =
                blocks.handle_at(u32::try_from(index).expect("assembly block count exceeds u32"));
            declarations.assembly_blocks.get_mut(handle).exit =
                if let syntax::AssemblyExit::ZeroFlag(_, when_set) = source_block.exit {
                    AssemblyExit::ZeroFlag(target, when_set)
                } else {
                    AssemblyExit::Jump(target)
                };
        }
    }
    Ok(declarations.assembly_graphs.insert(AssemblyControlFlow {
        is_machine_body: graph.is_machine_body,
        target_requirement: graph.target_requirement,
        blocks,
        scratch,
        primitives,
    }))
}
