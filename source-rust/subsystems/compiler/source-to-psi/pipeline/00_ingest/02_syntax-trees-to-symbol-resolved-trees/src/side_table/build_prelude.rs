//! Keep the resolver's lookup state alongside the frozen toolchain bindings.
//! The driver admits only free machines and their imports in new modules.
//! A suffix cannot add members to a prefix type.
use super::*;
use crate::source_inputs::SourceMap;
use crate::source_symbols::SourceScopedTopLevelBinding;
use syntax_trees::{DenseSentinelTable, SyntaxTrees};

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
            dense_index: &program.dense_index,
            side_table: &mut program.side_table,
            pending_expressions: Vec::new(),
            member_types: None,
            parallel_overlay: None,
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
            |source| sources.source_is_selected(source),
        );
        declarations::index_all_declarations(ast, &mut sink, &mut symbols, Some(sources));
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
        let extend = |table: &mut DenseSentinelTable, size| {
            if table.len() == size {
                return;
            }
            let mut extended = DenseSentinelTable::new(size);
            let retained = size.min(table.len());
            extended.as_mut_slice()[..retained].copy_from_slice(&table.as_slice()[..retained]);
            *table = extended;
        };
        extend(&mut side_table.expr_syms, counts.expression_count);
        extend(&mut side_table.type_syms, counts.type_reference_count);
        extend(&mut side_table.item_syms, counts.item_count);
        extend(&mut side_table.local_syms, counts.statement_count);
        let mut sink = ResolveSink {
            dense_index: &dense_index,
            side_table: &mut side_table,
            pending_expressions: Vec::new(),
            member_types: None,
            parallel_overlay: None,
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
            |id| {
                sources.source_is_selected(id)
                    && sources.get(id).is_some_and(|file| {
                        file.origin != source_admission::SourceOrigin::Toolchain
                    })
            },
        );
        declarations::index_all_declarations(&ast, &mut sink, &mut symbols, Some(sources));
        previous.items.append(&mut ast.roots.items);
        ast.roots = previous;
        for &handle in &ast.roots.items[roots..] {
            let source = declarations::item_source_id(&ast, ast.root_item(handle));
            let module = symbols.ensure_source_module(source);
            symbols.begin_body_scope();
            bodies::resolve_item_body(&ast, &mut sink, &mut symbols, module, handle);
            symbols.reset_body_scope();
        }
        symbols.publish_intrinsics_from(sink.side_table, first_symbol);
        side_table.is_ok().then_some(ResolvedSyntaxProgram {
            ast,
            dense_index,
            side_table,
        })
    }
}
