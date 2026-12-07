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

pub(crate) fn lower(
    lowerer: &mut Lowerer,
    handle: Handle<resolved::statement::AssemblyControlFlow>,
) -> Result<Vec<StatementNode>, Diagnostic> {
    let declarations = &lowerer.source_trees.tables.declarations;
    let graph = declarations.assembly_graphs.get(handle);
    let mut blocks = Vec::new();
    let mut body = Vec::new();
    for block in declarations.assembly_blocks.span_or_empty(graph.blocks) {
        let start = body.len();
        let requires = declarations
            .assembly_expressions
            .span_or_empty(block.requires)
            .iter()
            .map(|expression| lower_statement_fact(lowerer, *expression))
            .collect::<Result<Vec<_>, _>>()?;
        let ranking = declarations
            .assembly_expressions
            .span_or_empty(block.ranking)
            .iter()
            .map(|expression| lower_statement_fact(lowerer, *expression))
            .collect::<Result<Vec<_>, _>>()?;
        let ensures = declarations
            .assembly_expressions
            .span_or_empty(block.ensures)
            .iter()
            .map(|expression| lower_statement_fact(lowerer, *expression))
            .collect::<Result<Vec<_>, _>>()?;
        body.push(StatementNode::Assembly(AssemblyControlPoint::Label(
            Handle::invalid(),
        )));
        body.extend(requires.into_iter().map(|fact| {
            StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Requires,
                fact,
            })
        }));
        body.extend(ranking.into_iter().map(|fact| {
            StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Ranks,
                fact,
            })
        }));
        let mut instructions = Vec::new();
        for instruction in
            resolved_statements(lowerer.source_trees).statements(block.statement_nodes)
        {
            let instruction = lower_statement_node(lowerer, instruction, true)?;
            lowerer.local_types.record(&instruction)?;
            instructions.push(instruction);
        }
        let transfer = if matches!(
            block.exit,
            resolved::statement::AssemblyExit::EnclosingTransition
        ) {
            instructions.pop()
        } else {
            None
        };
        body.extend(instructions);
        body.extend(ensures.into_iter().map(|fact| {
            StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Ensures,
                fact,
            })
        }));
        body.extend(transfer);
        blocks.push(AssemblyBlock {
            label: crate::lowerer::name::lower_name(&block.label),
            start: u32::try_from(start).map_err(|_| {
                Diagnostic::error("assembly statement range exceeds u32 limit")
                    .with_refusal_kind(TypingRefusalKind::AssemblyLoweringInvalid)
            })?,
            count: u32::try_from(body.len() - start).map_err(|_| {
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
    let source_primitives = declarations
        .assembly_expressions
        .span_or_empty(graph.primitives)
        .to_vec();
    let source_scratch = graph.scratch;
    let source_blocks = graph.blocks;
    let mut scratch = [crate::source_state::expression::ExpressionHandle::invalid();
        language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT];
    for (target, source) in scratch.iter_mut().zip(source_scratch) {
        if source.is_valid() {
            *target = super::arguments::lower_statement_expression(lowerer, source)?;
        }
    }
    let primitives = source_primitives
        .into_iter()
        .map(|expression| super::arguments::lower_statement_expression(lowerer, expression))
        .collect::<Result<Vec<_>, _>>()?;
    let declarations = &lowerer.source_trees.tables.declarations;
    let table = &mut lowerer.typed_trees.statement_table;
    let primitives = table.insert_expression_handles(primitives);
    let blocks = table.insert_assembly_blocks(blocks);
    for (source_handle, target_handle) in source_blocks.handles().zip(blocks.handles()) {
        body[table.assembly_block(target_handle).start as usize] =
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
    let statement_count = u32::try_from(body.len()).map_err(|_| {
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
    let mut statements = Vec::with_capacity(body.len() + 1);
    statements.push(StatementNode::Assembly(AssemblyControlPoint::Entry(graph)));
    statements.extend(body);
    Ok(statements)
}
