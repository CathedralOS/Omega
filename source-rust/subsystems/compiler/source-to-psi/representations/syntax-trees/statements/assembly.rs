// Support module defining authored and lowered inline-assembly syntax records and `AssemblyTable`.

use crate::expression::ExpressionHandle;
use crate::identifier::Identifier;
use crate::paged_roster::paged_roster;
use crate::statement::StatementHandle;
use arena::{Handle, HandleSpan};

// The parser preserves instruction spelling, operand expressions and labeled blocks.
#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct AuthoredAssembly {
    pub source_span: source_text::SourceSpan,
    pub requires: Box<[ExpressionHandle]>, // Entry contract expressions on the outer `asm` block.
    pub ensures: Box<[ExpressionHandle]>,  // Exit contract expressions on the outer `asm` block.
    pub registers: Box<[(Identifier, ExpressionHandle)]>, // Authored `(register_name, operand)` entry bindings.
    pub blocks: Box<[AuthoredAssemblyBlock]>, // Labeled/nested blocks in lexical preorder.
}

impl AuthoredAssembly {
    pub fn visit_operands(
        &self,
        trees: &crate::SyntaxTrees,
        mut visit: impl FnMut(ExpressionHandle),
    ) {
        for &operand in self
            .requires
            .iter()
            .chain(&self.ensures)
            .chain(self.registers.iter().map(|(_, value)| value))
        {
            visit(operand);
        }
        for block in &self.blocks {
            for &operand in block
                .requires
                .iter()
                .chain(&block.ensures)
                .chain(&block.ranking)
            {
                visit(operand);
            }
            for instruction in &block.instructions {
                match &instruction.operands {
                    AssemblyOperands::Expressions(values) => {
                        for &operand in values {
                            visit(operand);
                        }
                    }
                    AssemblyOperands::Transition(target) => {
                        if let Some(value) =
                            trees.statements.transition_target(*target).expression()
                        {
                            visit(value);
                        }
                    }
                }
            }
        }
    }
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct AuthoredAssemblyBlock {
    /// The enclosing block's index in lexical preorder. The root has no parent.
    pub parent: Option<u32>,
    pub adjacent: Option<Identifier>,
    pub label: Option<Identifier>,
    pub requires: Box<[ExpressionHandle]>,
    pub ensures: Box<[ExpressionHandle]>,
    /// The register a cyclic `asm machine` block ranks its loop by
    /// (`terminates by eax -> |nat|::Nat::Descending`).
    pub ranking: Option<ExpressionHandle>,
    pub instructions: Box<[AssemblyInstruction]>,
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct AssemblyInstruction {
    pub mnemonic: Identifier,
    pub operands: AssemblyOperands,
    pub source_span: source_text::SourceSpan,
}

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum AssemblyOperands {
    Expressions(Box<[ExpressionHandle]>),
    Transition(crate::statement::TransitionTargetHandle),
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct AssemblyControlFlow {
    /// Sorted register writes inferred from entry bindings and the instruction catalog.
    pub realized_clobbers: Box<[String]>,
    pub target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub primitives: HandleSpan<ExpressionHandle>, // Lowered primitive operand expressions referenced by block instructions.
    pub scratch: [ExpressionHandle; language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT], // Unused slots hold `ExpressionHandle::invalid()`.
    pub blocks: HandleSpan<AssemblyBlock>, // Basic blocks of the lowered inline-assembly CFG.
}
impl Default for AssemblyControlFlow {
    fn default() -> Self {
        Self {
            realized_clobbers: Box::default(),
            target_requirement: Default::default(),
            primitives: Default::default(),
            scratch: [ExpressionHandle::invalid();
                language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT],
            blocks: Default::default(),
        }
    }
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct AssemblyBlock {
    pub label: Identifier,
    pub requires: HandleSpan<ExpressionHandle>,
    pub ensures: HandleSpan<ExpressionHandle>,
    /// Empty, or the one register `terminates by` ranks this block's loop by.
    pub ranking: HandleSpan<ExpressionHandle>,
    pub instructions: HandleSpan<StatementHandle>, // Lowered instruction statements in execution order.
    pub exit: AssemblyExit, // Terminator transferring control out of this block.
}

#[derive(
    Debug,
    Clone,
    Default,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub enum AssemblyExit {
    #[default]
    Fallthrough,
    Adjacent,
    Return,
    PrivilegeExit,
    Jump(Identifier),
    ZeroFlag(Identifier, bool),
    EnclosingTransition,
}

paged_roster! {
    pub(crate) struct AssemblyTable => pub(crate) AssemblyTableAppendCheckpoint {
        arena authored: AuthoredAssembly,
        arena graphs: AssemblyControlFlow,
        arena blocks: AssemblyBlock,
        arena instructions: StatementHandle,
        arena expressions: ExpressionHandle,
    }
}

impl AssemblyTable {
    pub(crate) fn insert_authored(&mut self, value: AuthoredAssembly) -> Handle<AuthoredAssembly> {
        self.authored.insert(value)
    }
    pub(crate) fn authored(&self, handle: Handle<AuthoredAssembly>) -> &AuthoredAssembly {
        self.authored.get(handle)
    }
    pub(crate) fn has_authored(&self) -> bool {
        !self.authored.is_empty()
    }

    pub(crate) fn insert_graph(
        &mut self,
        graph: AssemblyControlFlow,
    ) -> Handle<AssemblyControlFlow> {
        self.graphs.insert(graph)
    }

    pub(crate) fn graph(&self, handle: Handle<AssemblyControlFlow>) -> &AssemblyControlFlow {
        self.graphs.get(handle)
    }

    pub(crate) fn insert_blocks(
        &mut self,
        blocks: impl IntoIterator<Item = AssemblyBlock>,
    ) -> HandleSpan<AssemblyBlock> {
        self.blocks.insert_many(blocks)
    }

    pub(crate) fn blocks(&self, span: HandleSpan<AssemblyBlock>) -> &[AssemblyBlock] {
        self.blocks.span_or_empty(span)
    }

    pub(crate) fn insert_instructions(
        &mut self,
        instructions: impl IntoIterator<Item = StatementHandle>,
    ) -> HandleSpan<StatementHandle> {
        self.instructions.insert_many(instructions)
    }

    pub(crate) fn instructions(&self, span: HandleSpan<StatementHandle>) -> &[StatementHandle] {
        self.instructions.span_or_empty(span)
    }

    pub(crate) fn insert_expressions(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.expressions.insert_many(expressions)
    }

    pub(crate) fn expressions(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        self.expressions.span_or_empty(span)
    }
}
