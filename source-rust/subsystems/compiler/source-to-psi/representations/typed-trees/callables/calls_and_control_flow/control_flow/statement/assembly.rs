use super::StatementTable;
use crate::source_state::name::Identifier;
use arena::{Handle, HandleSpan};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AssemblyControlFlow {
    pub is_machine_body: bool,
    pub target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub primitives: HandleSpan<crate::source_state::expression::ExpressionHandle>,
    pub scratch: [crate::source_state::expression::ExpressionHandle;
        language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT],
    pub blocks: HandleSpan<AssemblyBlock>,
    pub statement_count: u32,
}
impl Default for AssemblyControlFlow {
    fn default() -> Self {
        Self {
            is_machine_body: false,
            target_requirement: Default::default(),
            primitives: Default::default(),
            scratch: [crate::source_state::expression::ExpressionHandle::invalid();
                language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT],
            blocks: Default::default(),
            statement_count: 0,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AssemblyControlPoint {
    Entry(Handle<AssemblyControlFlow>),
    Label(Handle<AssemblyBlock>),
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct AssemblyBlock {
    pub label: Identifier,
    pub start: u32,
    pub count: u32,
    pub exit: AssemblyExit,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum AssemblyExit {
    #[default]
    Fallthrough,
    Adjacent,
    Return,
    PrivilegeExit,
    Jump(Handle<AssemblyBlock>),
    ZeroFlag(Handle<AssemblyBlock>, bool),
    EnclosingTransition,
}

impl StatementTable {
    pub fn insert_assembly(&mut self, graph: AssemblyControlFlow) -> Handle<AssemblyControlFlow> {
        self.assembly_graphs.insert(graph)
    }
    pub fn assembly_mut(
        &mut self,
        handle: Handle<AssemblyControlFlow>,
    ) -> &mut AssemblyControlFlow {
        self.assembly_graphs.get_mut(handle)
    }
    pub fn assembly(&self, handle: Handle<AssemblyControlFlow>) -> &AssemblyControlFlow {
        self.assembly_graphs.get(handle)
    }
    pub fn insert_assembly_blocks(
        &mut self,
        blocks: impl IntoIterator<Item = AssemblyBlock>,
    ) -> HandleSpan<AssemblyBlock> {
        self.assembly_blocks.insert_many(blocks)
    }
    pub fn assembly_blocks(&self, span: HandleSpan<AssemblyBlock>) -> &[AssemblyBlock] {
        self.assembly_blocks.span_or_empty(span)
    }
    pub fn assembly_block_mut(&mut self, handle: Handle<AssemblyBlock>) -> &mut AssemblyBlock {
        self.assembly_blocks.get_mut(handle)
    }
    pub fn assembly_block(&self, handle: Handle<AssemblyBlock>) -> &AssemblyBlock {
        self.assembly_blocks.get(handle)
    }
    pub(crate) fn copy_assembly_from(
        &mut self,
        source: &Self,
        handle: Handle<AssemblyControlFlow>,
    ) -> Handle<AssemblyControlFlow> {
        let graph = source.assembly(handle);
        let blocks =
            self.insert_assembly_blocks(source.assembly_blocks(graph.blocks).iter().cloned());
        for handle in blocks.handles() {
            if let AssemblyExit::Jump(target) | AssemblyExit::ZeroFlag(target, _) =
                self.assembly_blocks.get(handle).exit
            {
                let index = graph
                    .blocks
                    .handles()
                    .position(|handle| handle == target)
                    .expect("assembly copy retains only graph-local edges");
                self.assembly_blocks.get_mut(handle).exit =
                    if let AssemblyExit::ZeroFlag(_, when_set) =
                        self.assembly_blocks.get(handle).exit
                    {
                        AssemblyExit::ZeroFlag(blocks.handle_at(index as u32), when_set)
                    } else {
                        AssemblyExit::Jump(blocks.handle_at(index as u32))
                    };
            }
        }
        self.insert_assembly(AssemblyControlFlow {
            is_machine_body: graph.is_machine_body,
            target_requirement: graph.target_requirement,
            blocks,
            statement_count: graph.statement_count,
            scratch: graph.scratch,
            primitives: graph.primitives,
        })
    }
}
