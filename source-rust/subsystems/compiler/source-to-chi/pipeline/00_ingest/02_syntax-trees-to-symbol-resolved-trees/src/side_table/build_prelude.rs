//! Keep the resolver's lookup state alongside the frozen toolchain bindings.
//! The driver admits only free machines and their imports in new modules.
//! A suffix cannot add members to a prefix type.
use super::*;
use crate::source_inputs::SourceMap;
use crate::source_symbols::SourceScopedTopLevelBinding;
use syntax_trees::SyntaxTrees;

pub struct BuildPreludeSymbols(SideTableSymbolIndex);

impl BuildPreludeSymbols {
    pub fn resolve(
        syntax: SyntaxTrees,
        sources: &SourceMap,
        bindings: &[SourceScopedTopLevelBinding],
    ) -> Option<(Self, ResolvedSyntaxProgram)> {
        let mut program = ResolvedSyntaxProgram::from_syntax_trees(syntax);
        let mut symbols =
            SideTableSymbolIndex::with_table_counts(program.dense_index.table_counts());
        let mut sink = ResolveSink {
            parallel_overlay: None,
            dense_index: &program.dense_index,
            side_table: &mut program.side_table,
            pending_expressions: Vec::new(),
            member_types: None,
            deferred_wakes: None,
            recursion_depth: 0,
            current_item: None,
        };
        let ast = &program.ast;
        declarations::index_scoped_aliases(
            ast,
            &mut sink,
            &mut symbols,
            Some(sources),
            bindings,
            true,
            |_| true,
        );
        declarations::index_all_declarations(ast, &mut sink, &mut symbols, Some(sources));
        sink.side_table
            .rebuild_symbol_root_items(ast, sink.dense_index);
        bodies::resolve_all_bodies(ast, &mut sink, &mut symbols, &[]);
        symbols.publish_intrinsics(sink.side_table);
        symbols.freeze_declarations();
        program.is_ok().then_some((Self(symbols), program))
    }

    pub fn append_entry(
        &self,
        mut side_table: ResolvedSideTable,
        mut ast: SyntaxTrees,
        roots: usize,
        sources: &SourceMap,
        bindings: &[SourceScopedTopLevelBinding],
    ) -> Option<ResolvedSyntaxProgram> {
        let first_symbol = self.0.declaration_count();
        let mut symbols = self.0.clone();
        let dense_index = ast.dense_index();
        let counts = dense_index.table_counts();
        side_table.expr_syms.resize(counts.expression_count);
        side_table.type_syms.resize(counts.type_reference_count);
        side_table.item_syms.resize(counts.item_count);
        side_table.local_syms.resize(counts.statement_count);
        let mut sink = ResolveSink {
            parallel_overlay: None,
            dense_index: &dense_index,
            side_table: &mut side_table,
            pending_expressions: Vec::new(),
            member_types: None,
            deferred_wakes: None,
            recursion_depth: 0,
            current_item: None,
        };
        // Restrict only the roots visited by declaration indexing. All handles
        // keep their dense slots and can still reference the frozen pages.
        let suffix = ast.roots.items.split_off(roots);
        let mut previous = std::mem::take(&mut ast.roots);
        ast.roots.items = suffix;
        declarations::index_scoped_aliases(
            &ast,
            &mut sink,
            &mut symbols,
            Some(sources),
            bindings,
            true,
            |file| file.origin != source_admission::SourceOrigin::Toolchain,
        );
        declarations::index_all_declarations(&ast, &mut sink, &mut symbols, Some(sources));
        previous.items.append(&mut ast.roots.items);
        ast.roots = previous;
        sink.side_table
            .append_symbol_root_items(&ast, sink.dense_index, roots);
        for &handle in &ast.roots.items[roots..] {
            let source = declarations::item_source_id(&ast, ast.root_item(handle));
            let module = symbols.ensure_source_module(source);
            symbols.begin_body_scope();
            bodies::resolve_item_body(&ast, &mut sink, &mut symbols, module, handle);
            symbols.reset_body_scope(&mut sink.pending_expressions);
        }
        symbols.publish_intrinsics_from(sink.side_table, first_symbol);
        side_table.is_ok().then_some(ResolvedSyntaxProgram {
            ast,
            dense_index,
            side_table,
        })
    }
}
