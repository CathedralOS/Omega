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
    pub verbatim: bool,
    pub requires: std::sync::Arc<[ExpressionHandle]>, // Entry contract expressions on the outer `asm` block.
    pub ensures: std::sync::Arc<[ExpressionHandle]>, // Exit contract expressions on the outer `asm` block.
    pub registers: std::sync::Arc<[(Identifier, ExpressionHandle)]>, // Authored `(register_name, operand)` entry bindings.
    pub blocks: std::sync::Arc<[AuthoredAssemblyBlock]>, // Labeled/nested blocks in lexical preorder.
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
            .chain(self.ensures.iter())
            .chain(self.registers.iter().map(|(_, value)| value))
        {
            visit(operand);
        }
        for block in self.blocks.iter() {
            for &operand in block
                .requires
                .iter()
                .chain(block.ensures.iter())
                .chain(&block.ranking)
            {
                visit(operand);
            }
            for instruction in block.instructions.iter() {
                match &instruction.operands {
                    AssemblyOperands::Expressions(values) => {
                        for &operand in values.iter() {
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
    pub requires: std::sync::Arc<[ExpressionHandle]>,
    pub ensures: std::sync::Arc<[ExpressionHandle]>,
    /// The register a cyclic `asm machine` block ranks its loop by
    /// (`terminates by eax -> |nat|::Nat::Descending`).
    pub ranking: Option<ExpressionHandle>,
    pub instructions: std::sync::Arc<[AssemblyInstruction]>,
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
    Expressions(std::sync::Arc<[ExpressionHandle]>),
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
    pub realized_clobbers: std::sync::Arc<[std::sync::Arc<str>]>,
    pub target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub primitives: HandleSpan<ExpressionHandle>, // Lowered primitive operand expressions referenced by block instructions.
    pub scratch: [ExpressionHandle; language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT], // Unused slots hold `ExpressionHandle::invalid()`.
    pub blocks: HandleSpan<AssemblyBlock>, // Basic blocks of the lowered inline-assembly CFG.
}
impl Default for AssemblyControlFlow {
    fn default() -> Self {
        Self {
            realized_clobbers: std::sync::Arc::from([]),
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
    struct AssemblyTableArenas => AssemblyTableArenasAppendCheckpoint {
        arena authored: AuthoredAssembly,
        arena graphs: AssemblyControlFlow,
        arena blocks: AssemblyBlock,
        arena instructions: StatementHandle,
        arena expressions: ExpressionHandle,
    }
}

impl AssemblyTableArenas {
    fn is_empty(&self) -> bool {
        self.authored.is_empty()
            && self.graphs.is_empty()
            && self.blocks.is_empty()
            && self.instructions.is_empty()
            && self.expressions.is_empty()
    }
}

/// Lazily allocated inline-assembly arenas so ordinary Omega files with no
/// `asm` blocks pay 16 bytes and zero arena initialization/checkpoint work.
#[derive(Debug, Clone)]
pub(crate) struct AssemblyTable {
    first_generation: u32,
    current_generation: u32,
    arenas: Option<std::sync::Arc<AssemblyTableArenas>>,
}

pub(crate) struct AssemblyTableAppendCheckpoint(Option<AssemblyTableArenasAppendCheckpoint>);

impl crate::SyntaxEquivalent for AssemblyTable {
    fn same_syntax(
        &self,
        other: &Self,
        left_text: &crate::SyntaxTextOwner,
        right_text: &crate::SyntaxTextOwner,
    ) -> bool {
        if self.first_generation != other.first_generation
            || self.current_generation != other.current_generation
        {
            return false;
        }
        match (&self.arenas, &other.arenas) {
            (None, None) => true,
            (Some(left), Some(right)) => left.same_syntax(right, left_text, right_text),
            (Some(arenas), None) | (None, Some(arenas)) => arenas.is_empty(),
        }
    }
}

impl record_storage::Record for AssemblyTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.first_generation.write(output)?;
            self.current_generation.write(output)?;
            self.arenas.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let first_generation = u32::read(input)?;
            let current_generation = u32::read(input)?;
            if first_generation == 0 || current_generation < first_generation {
                return Err(input.error("assembly table has invalid page generations"));
            }
            let arenas = Option::<std::sync::Arc<AssemblyTableArenas>>::read(input)?;
            Ok(Self {
                first_generation,
                current_generation,
                arenas,
            })
        })
    }
}

impl AssemblyTable {
    #[inline]
    pub(crate) fn new_with_generation(generation: u32) -> Self {
        assert!(generation != 0, "assembly table generation must be nonzero");
        Self {
            first_generation: generation,
            current_generation: generation,
            arenas: None,
        }
    }

    #[cold]
    #[inline(never)]
    fn materialize_arenas(&mut self) -> &mut AssemblyTableArenas {
        let first = self.first_generation;
        let current = self.current_generation;
        let arc = self.arenas.get_or_insert_with(|| {
            let mut arenas = AssemblyTableArenas::new_with_generation(first);
            if current > first {
                arenas.begin_page(current);
            }
            std::sync::Arc::new(arenas)
        });
        std::sync::Arc::make_mut(arc)
    }

    #[inline]
    fn arenas_mut(&mut self) -> &mut AssemblyTableArenas {
        if self.arenas.is_none() {
            return self.materialize_arenas();
        }
        std::sync::Arc::make_mut(self.arenas.as_mut().expect("materialized assembly arenas"))
    }

    #[inline]
    pub(crate) fn append_checkpoint(&self) -> AssemblyTableAppendCheckpoint {
        AssemblyTableAppendCheckpoint(
            self.arenas
                .as_deref()
                .map(AssemblyTableArenas::append_checkpoint),
        )
    }

    #[inline]
    pub(crate) fn rewind_appended(&mut self, checkpoint: AssemblyTableAppendCheckpoint) {
        match checkpoint.0 {
            Some(cp) => {
                std::sync::Arc::make_mut(
                    self.arenas
                        .as_mut()
                        .expect("assembly checkpoint requires materialized arenas"),
                )
                .rewind_appended(cp);
            }
            None => {
                if let Some(arenas) = self.arenas.as_mut().map(std::sync::Arc::make_mut) {
                    let empty = AssemblyTableArenas::new_with_generation(self.first_generation);
                    if self.current_generation == self.first_generation {
                        arenas.reset_retain_capacity_with_generation(self.first_generation);
                    } else {
                        let mut fresh = empty;
                        fresh.begin_page(self.current_generation);
                        *arenas = fresh;
                    }
                }
            }
        }
    }

    pub(crate) fn share_pages(&mut self) {
        if let Some(arenas) = self.arenas.as_mut().map(std::sync::Arc::make_mut) {
            arenas.share_pages();
        }
    }

    pub(crate) fn shrink_to_fit_exact(&mut self) {
        if let Some(arenas) = self.arenas.as_mut().and_then(std::sync::Arc::get_mut) {
            arenas.shrink_to_fit_exact();
        }
    }

    pub(crate) fn adopt(&mut self, other: Self) {
        let other_current = other.current_generation;
        let other_first = other.first_generation;
        match (&mut self.arenas, other.arenas) {
            (None, None) => {}
            (Some(left), Some(right)) => {
                std::sync::Arc::make_mut(left).adopt(std::sync::Arc::unwrap_or_clone(right));
            }
            (None, Some(right)) => {
                self.materialize_arenas()
                    .adopt(std::sync::Arc::unwrap_or_clone(right));
            }
            (Some(left), None) => {
                std::sync::Arc::make_mut(left)
                    .adopt(AssemblyTableArenas::new_with_generation(other_first));
            }
        }
        self.current_generation = self.current_generation.max(other_current);
    }

    pub(crate) fn begin_page(&mut self, generation: u32) {
        assert!(generation != 0, "assembly table generation must be nonzero");
        assert!(
            generation > self.first_generation,
            "assembly table extension must exceed first generation"
        );
        if let Some(arenas) = self.arenas.as_mut().map(std::sync::Arc::make_mut) {
            arenas.begin_page(generation);
        }
        self.current_generation = generation;
    }

    pub(crate) fn relocate_page(
        &mut self,
        relocation: &crate::PageRelocation,
    ) -> Result<(), &'static str> {
        if let Some(arenas) = self.arenas.as_mut().map(std::sync::Arc::make_mut) {
            arenas.relocate_page(relocation)?;
        } else if self.current_generation != self.first_generation {
            return Err("only a single-page arena set can move generation");
        }
        self.first_generation = relocation.generation;
        self.current_generation = relocation.generation;
        Ok(())
    }

    pub(crate) fn reset_retain_capacity_with_generation(&mut self, generation: u32) {
        assert!(generation != 0, "assembly table generation must be nonzero");
        self.first_generation = generation;
        self.current_generation = generation;
        if let Some(arenas) = self.arenas.as_mut().map(std::sync::Arc::make_mut) {
            arenas.reset_retain_capacity_with_generation(generation);
        }
    }

    pub(crate) fn insert_authored(&mut self, value: AuthoredAssembly) -> Handle<AuthoredAssembly> {
        self.arenas_mut().authored.insert(value)
    }

    pub(crate) fn authored(&self, handle: Handle<AuthoredAssembly>) -> &AuthoredAssembly {
        match self.arenas.as_deref() {
            Some(arenas) => arenas.authored.get(handle),
            None => {
                static DEFAULT_AUTHORED: std::sync::OnceLock<AuthoredAssembly> =
                    std::sync::OnceLock::new();
                if !handle.is_valid() {
                    return DEFAULT_AUTHORED.get_or_init(AuthoredAssembly::default);
                }
                panic!(
                    "assembly authored handle ({}, {}) unresolved in empty assembly table",
                    handle.arena_index(),
                    handle.generation()
                );
            }
        }
    }

    #[inline]
    pub(crate) fn has_authored(&self) -> bool {
        self.arenas
            .as_deref()
            .is_some_and(|arenas| !arenas.authored.is_empty())
    }

    pub(crate) fn insert_graph(
        &mut self,
        graph: AssemblyControlFlow,
    ) -> Handle<AssemblyControlFlow> {
        self.arenas_mut().graphs.insert(graph)
    }

    pub(crate) fn graph(&self, handle: Handle<AssemblyControlFlow>) -> &AssemblyControlFlow {
        match self.arenas.as_deref() {
            Some(arenas) => arenas.graphs.get(handle),
            None => {
                static DEFAULT_GRAPH: std::sync::OnceLock<AssemblyControlFlow> =
                    std::sync::OnceLock::new();
                if !handle.is_valid() {
                    return DEFAULT_GRAPH.get_or_init(AssemblyControlFlow::default);
                }
                panic!(
                    "assembly graph handle ({}, {}) unresolved in empty assembly table",
                    handle.arena_index(),
                    handle.generation()
                );
            }
        }
    }

    pub(crate) fn insert_blocks(
        &mut self,
        blocks: impl IntoIterator<Item = AssemblyBlock>,
    ) -> HandleSpan<AssemblyBlock> {
        self.arenas_mut().blocks.insert_many(blocks)
    }

    pub(crate) fn blocks(&self, span: HandleSpan<AssemblyBlock>) -> &[AssemblyBlock] {
        match self.arenas.as_deref() {
            Some(arenas) => arenas.blocks.span_or_empty(span),
            None if span.is_empty() => &[],
            None => panic!("assembly blocks span unresolved in empty assembly table"),
        }
    }

    pub(crate) fn insert_instructions(
        &mut self,
        instructions: impl IntoIterator<Item = StatementHandle>,
    ) -> HandleSpan<StatementHandle> {
        self.arenas_mut().instructions.insert_many(instructions)
    }

    pub(crate) fn instructions(&self, span: HandleSpan<StatementHandle>) -> &[StatementHandle] {
        match self.arenas.as_deref() {
            Some(arenas) => arenas.instructions.span_or_empty(span),
            None if span.is_empty() => &[],
            None => panic!("assembly instructions span unresolved in empty assembly table"),
        }
    }

    pub(crate) fn insert_expressions(
        &mut self,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) -> HandleSpan<ExpressionHandle> {
        self.arenas_mut().expressions.insert_many(expressions)
    }

    pub(crate) fn expressions(&self, span: HandleSpan<ExpressionHandle>) -> &[ExpressionHandle] {
        match self.arenas.as_deref() {
            Some(arenas) => arenas.expressions.span_or_empty(span),
            None if span.is_empty() => &[],
            None => panic!("assembly expressions span unresolved in empty assembly table"),
        }
    }
}
