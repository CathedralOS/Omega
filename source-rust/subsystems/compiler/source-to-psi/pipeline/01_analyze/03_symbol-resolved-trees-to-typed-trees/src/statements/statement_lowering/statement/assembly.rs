use super::lower_statement_node;
use crate::contracts::proof_facts::lower_statement_fact;
use crate::lowerer::Lowerer;
use crate::source_resolved as resolved;
use crate::source_state::statement::{
    AssemblyBlock, AssemblyControlFlow, AssemblyControlPoint, AssemblyExit, AssemblyFactKind,
    StatementNode, TableAssemblyFact,
};
use crate::tables::resolved_statements;
use arena::Handle;
use diagnostics::{Diagnostic, TypingRefusalKind};

pub(crate) fn lower_into(
    lowerer: &mut Lowerer,
    handle: Handle<resolved::statement::AssemblyControlFlow>,
    out: &mut Vec<StatementNode>,
) -> Result<(), Diagnostic> {
    let declarations = &lowerer.source_trees.tables.declarations;
    let graph = declarations.assembly_graphs.get(handle);
    let source_block_slice = declarations.assembly_blocks.span_or_empty(graph.blocks);
    let mut blocks = Vec::with_capacity(source_block_slice.len());
    let entry_position = out.len();
    out.push(StatementNode::Assembly(AssemblyControlPoint::Entry(
        Handle::invalid(),
    )));
    let body_origin = out.len();
    for block in source_block_slice {
        let start = out.len() - body_origin;
        let requires_slice = declarations
            .assembly_expressions
            .span_or_empty(block.requires);
        let ranking_slice = declarations
            .assembly_expressions
            .span_or_empty(block.ranking);
        let ensures_slice = declarations
            .assembly_expressions
            .span_or_empty(block.ensures);
        out.push(StatementNode::Assembly(AssemblyControlPoint::Label(
            Handle::invalid(),
        )));
        for expression in requires_slice {
            let fact = lower_statement_fact(lowerer, *expression)?;
            out.push(StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Requires,
                fact,
            }));
        }
        for expression in ranking_slice {
            let fact = lower_statement_fact(lowerer, *expression)?;
            out.push(StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Ranks,
                fact,
            }));
        }
        let mut transfer = None;
        let instruction_slice =
            resolved_statements(lowerer.source_trees).statements(block.statement_nodes);
        let has_transfer = matches!(
            block.exit,
            resolved::statement::AssemblyExit::EnclosingTransition
        );
        for (instruction_index, instruction) in instruction_slice.iter().enumerate() {
            let instruction = lower_statement_node(lowerer, instruction, true)?;
            lowerer.local_types.record(&instruction)?;
            if has_transfer && instruction_index + 1 == instruction_slice.len() {
                transfer = Some(instruction);
            } else {
                out.push(instruction);
            }
        }
        for expression in ensures_slice {
            let fact = lower_statement_fact(lowerer, *expression)?;
            out.push(StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Ensures,
                fact,
            }));
        }
        if let Some(instruction) = transfer {
            out.push(instruction);
        }
        let body_len = out.len() - body_origin;
        blocks.push(AssemblyBlock {
            label: crate::lowerer::name::lower_name(&block.label),
            start: u32::try_from(start).map_err(|_| {
                Diagnostic::error("assembly statement range exceeds u32 limit")
                    .with_refusal_kind(TypingRefusalKind::AssemblyLoweringInvalid)
            })?,
            count: u32::try_from(body_len - start).map_err(|_| {
                Diagnostic::error("assembly block exceeds u32")
                    .with_refusal_kind(TypingRefusalKind::AssemblyLoweringInvalid)
            })?,
            exit: match block.exit {
                resolved::statement::AssemblyExit::Fallthrough => AssemblyExit::Fallthrough,
                resolved::statement::AssemblyExit::Adjacent => AssemblyExit::Adjacent,
                resolved::statement::AssemblyExit::Return => AssemblyExit::Return,
                resolved::statement::AssemblyExit::PrivilegeExit => AssemblyExit::PrivilegeExit,
                resolved::statement::AssemblyExit::Jump(_) => AssemblyExit::Jump(Handle::invalid()),
                resolved::statement::AssemblyExit::ZeroFlag(_, when_set) => {
                    AssemblyExit::ZeroFlag(Handle::invalid(), when_set)
                }
                resolved::statement::AssemblyExit::EnclosingTransition => {
                    AssemblyExit::EnclosingTransition
                }
            },
        });
    }
    let is_machine_body = graph.is_machine_body;
    let target_requirement = graph.target_requirement;
    let source_primitives_span = graph.primitives;
    let source_scratch = graph.scratch;
    let source_blocks = graph.blocks;
    let mut scratch = [crate::source_state::expression::ExpressionHandle::invalid();
        language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT];
    for (target, source) in scratch.iter_mut().zip(source_scratch) {
        if source.is_valid() {
            *target = super::arguments::lower_statement_expression(lowerer, source)?;
        }
    }
    let primitives = if source_primitives_span.is_empty() {
        arena::HandleSpan::empty()
    } else {
        let primitive_count = source_primitives_span.len();
        let mut lowered_primitives = Vec::with_capacity(primitive_count);
        for primitive_index in 0..primitive_count {
            let expression = lowerer
                .source_trees
                .tables
                .declarations
                .assembly_expressions
                .span_or_empty(source_primitives_span)[primitive_index];
            lowered_primitives.push(super::arguments::lower_statement_expression(
                lowerer, expression,
            )?);
        }
        lowerer
            .typed_trees
            .statement_table
            .insert_expression_handles(lowered_primitives)
    };
    let declarations = &lowerer.source_trees.tables.declarations;
    let table = &mut lowerer.typed_trees.statement_table;
    let blocks = table.insert_assembly_blocks(blocks);
    for (source_handle, target_handle) in source_blocks.handles().zip(blocks.handles()) {
        out[body_origin + table.assembly_block(target_handle).start as usize] =
            StatementNode::Assembly(AssemblyControlPoint::Label(target_handle));
        if let resolved::statement::AssemblyExit::Jump(target)
        | resolved::statement::AssemblyExit::ZeroFlag(target, _) =
            declarations.assembly_blocks.get(source_handle).exit
        {
            let Some(index) = source_blocks.handles().position(|handle| handle == target) else {
                return Err(
                    Diagnostic::error("assembly jump escaped its declaring graph")
                        .with_refusal_kind(TypingRefusalKind::AssemblyLoweringInvalid),
                );
            };
            table.assembly_block_mut(target_handle).exit =
                if let resolved::statement::AssemblyExit::ZeroFlag(_, when_set) =
                    declarations.assembly_blocks.get(source_handle).exit
                {
                    AssemblyExit::ZeroFlag(blocks.handle_at(index as u32), when_set)
                } else {
                    AssemblyExit::Jump(blocks.handle_at(index as u32))
                };
        }
    }
    let statement_count = u32::try_from(out.len() - body_origin).map_err(|_| {
        Diagnostic::error("assembly statement range exceeds u32 limit")
            .with_refusal_kind(TypingRefusalKind::AssemblyLoweringInvalid)
    })?;
    let graph = table.insert_assembly(AssemblyControlFlow {
        is_machine_body,
        target_requirement,
        blocks,
        statement_count,
        scratch,
        primitives,
    });
    out[entry_position] = StatementNode::Assembly(AssemblyControlPoint::Entry(graph));
    Ok(())
}
