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
        let blocks = if graph.blocks.is_empty() {
            HandleSpan::empty()
        } else {
            let source_blocks = graph.blocks;
            let source_start = source_blocks.start().arena_index();
            let source_len = source_blocks.len() as u32;
            let blocks =
                self.insert_assembly_blocks(source.assembly_blocks(source_blocks).iter().cloned());
            for block_handle in blocks.handles() {
                let exit = &mut self.assembly_blocks.get_mut(block_handle).exit;
                match exit {
                    AssemblyExit::Jump(target) => {
                        let index = target
                            .arena_index()
                            .checked_sub(source_start)
                            .filter(|&index| {
                                index < source_len && source_blocks.handle_at(index) == *target
                            })
                            .expect("assembly copy retains only graph-local edges");
                        *target = blocks.handle_at(index);
                    }
                    AssemblyExit::ZeroFlag(target, _) => {
                        let index = target
                            .arena_index()
                            .checked_sub(source_start)
                            .filter(|&index| {
                                index < source_len && source_blocks.handle_at(index) == *target
                            })
                            .expect("assembly copy retains only graph-local edges");
                        *target = blocks.handle_at(index);
                    }
                    _ => {}
                }
            }
            blocks
        };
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
