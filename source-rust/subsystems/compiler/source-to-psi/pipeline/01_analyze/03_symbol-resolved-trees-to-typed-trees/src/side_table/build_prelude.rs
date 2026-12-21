use super::*;

impl TypedSyntaxProgram {
    /// The prefix owns the types of every installed body. Rebuild the
    /// declaration lookups which borrow names from syntax, then extend the
    /// frozen type pool with the script's signature and body.
    pub fn append_build_entry(&self, program: ResolvedSyntaxProgram) -> Option<Self> {
        let ResolvedSyntaxProgram {
            ast,
            dense_index,
            side_table: resolved,
        } = program;
        let suffix = &ast.roots.items[self.ast.roots.items.len()..];
        let mut typer = new_typer(&self.ast, &dense_index, &resolved);
        typer.type_declarations();
        if !typer.typed.is_ok() || !typer.inferred_constants.is_empty() {
            return None;
        }
        typer.ast = &ast;
        let counts = compute_side_table_counts(&dense_index, &resolved);
        let mut typed = self.typed.clone();
        typed
            .expr_types
            .ensure_slot_capacity(counts.expression_count);
        typed
            .local_types
            .ensure_slot_capacity(counts.statement_count);
        typed
            .type_ref_types
            .ensure_slot_capacity(counts.type_reference_count);
        typed.item_types.ensure_slot_capacity(counts.item_count);
        typed.symbol_types.ensure_slot_capacity(counts.symbol_count);
        typed.sym_storage_usage.resize(counts.symbol_count, 0);
        typed.expr_meaning_kinds.resize(counts.expression_count, 0);
        typed.expr_result_routes.resize(counts.expression_count, 0);
        typer.typed = typed;
        typer.register_declaration_types(Some(suffix));
        for &handle in suffix {
            if let Item::Machine(machine) = ast.root_item(handle) {
                let symbol = resolved.item_symbol(&dense_index, handle)?;
                let slot = symbol.zero_based_index();
                if slot >= typer.root_by_symbol.len() {
                    typer.root_by_symbol.resize(slot + 1, ItemHandle::invalid());
                }
                typer.root_by_symbol[slot] = handle;
                typer.type_machine_declaration(
                    machine,
                    Some(symbol),
                    dense_index.item_slot(handle),
                );
            }
        }
        for &handle in suffix {
            if let Item::Machine(machine) = ast.root_item(handle) {
                typer.type_machine_body(machine, resolved.item_symbol(&dense_index, handle));
            }
        }
        if !typer.typed.is_ok()
            || !typer.pending_selection_checks.is_empty()
            || !typer.pending_operational_refinement_checks.is_empty()
        {
            return None;
        }
        Some(Self {
            typed: typer.typed,
            refusal_messages: typer.refusal_messages,
            ast,
            dense_index,
            resolved,
        })
    }
}
