use super::*;

/// The declaration index and specializations are produced together. The
/// index contains handles into the same frozen prefix as the prepared rows.
pub struct PreparedBuildPrelude {
    prepared: PreparedSideTable,
    expressions: [Vec<u32>; 4],
    spare: std::sync::Mutex<Vec<[Vec<u32>; 4]>>,
    declarations: std::sync::Arc<DeclarationIndex>,
    roots: usize,
    counts: syntax_trees::SyntaxTableCounts,
    types: usize,
    default_calls: usize,
    inherited_defaults: usize,
    coercions_len: usize,
    call_routes_len: usize,
}

impl PreparedBuildPrelude {
    pub fn prepare(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &TypedSideTable,
    ) -> Self {
        let (mut prepared, declarations) = prepare_indexed(
            syntax,
            dense_index,
            resolved,
            TypeRows::Frozen(typed),
            PreparationOptions::default(),
        );
        Self {
            expressions: Self::take_expressions(&mut prepared),
            spare: std::sync::Mutex::default(),
            prepared,
            declarations: std::sync::Arc::new(declarations),
            roots: syntax.roots.items.len(),
            counts: dense_index.table_counts(),
            types: typed.type_pool.rows.len(),
            default_calls: typed.trait_default_calls.len(),
            inherited_defaults: typed.inherited_conformance_defaults.len(),
            coercions_len: typed.coercions.len(),
            call_routes_len: resolved.call_routes.len(),
        }
    }

    pub fn is_ok(&self) -> bool {
        self.prepared.is_ok()
    }

    pub fn body_count(&self) -> usize {
        self.prepared.specs.len()
    }

    fn take_expressions(table: &mut PreparedSideTable) -> [Vec<u32>; 4] {
        use std::mem::take;
        [
            take(&mut table.spec_expr_types),
            take(&mut table.spec_expr_symbols),
            take(&mut table.spec_expr_coercions),
            take(&mut table.spec_expr_consts),
        ]
    }

    pub fn recycle(&self, mut table: PreparedSideTable) {
        let mut expressions = Self::take_expressions(&mut table);
        for (column, installed) in expressions.iter_mut().zip(&self.expressions) {
            if !column.starts_with(installed) {
                return;
            }
            column.truncate(installed.len());
        }
        if let Ok(mut pool) = self.spare.lock()
            && pool.len() < 32
        {
            pool.push(expressions);
        }
    }

    fn checkout(&self) -> PreparedSideTable {
        let mut table = self.prepared.clone();
        let spare = self.spare.lock().ok().and_then(|mut pool| pool.pop());
        [
            table.spec_expr_types,
            table.spec_expr_symbols,
            table.spec_expr_coercions,
            table.spec_expr_consts,
        ] = spare.unwrap_or_else(|| self.expressions.clone());
        table
    }
}

/// An isolated free entry cannot introduce constants, conformances, or
/// domain declarations. Seed its new bodies and close their calls against
/// the installed specializations. New layout demands need full preparation.
pub fn prepare_appended_build_entry(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prefix: &PreparedBuildPrelude,
) -> Option<PreparedSideTable> {
    // A new default call can synthesize templates on an installed trait.
    // Only the complete index builder may introduce those templates.
    if typed.coercions.len() < prefix.coercions_len
        || resolved.call_routes.len() < prefix.call_routes_len
        || typed.trait_default_calls.len() != prefix.default_calls
        || typed.inherited_conformance_defaults.len() != prefix.inherited_defaults
    {
        return None;
    }
    let counts = prefix.counts;
    let first_type = prefix.types;
    let first_expression = counts.expression_count;
    // LayoutStorage applications can seed FixedLayout providers without a
    // direct call. The complete pass owns those implicit roots.
    if !resolved.layout_storage_symbols.is_empty()
        && typed.type_pool.rows[first_type..].iter().any(|row| {
            row.kind == TypeKind::GenericInstance
                && resolved
                    .layout_storage_symbols
                    .iter()
                    .any(|symbol| symbol.raw() == row.data_first)
        })
    {
        return None;
    }
    let inputs = PreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
    };
    let mut index = DeclarationIndex::append_machines(
        &prefix.declarations,
        inputs,
        prefix.roots,
        counts.type_reference_count,
    )?;
    if index.fixed_array_extent_calls.iter().any(|&expression| {
        !matches!(dense_index.expression_slot(expression), Some(slot) if (slot as usize) < first_expression)
    }) || resolved.call_routes[prefix.call_routes_len..].iter().any(|entry| {
        entry.expression_slot as usize >= first_expression && matches!(entry.route.kind, CallRouteKind::DataLayout(_))
    }) {
        return None;
    }
    let mut prepared = prefix.checkout();
    let mut worklist = SpecializationWorklist::with_capacity(index.machines.len().max(1));
    for record in &mut index.machines {
        if (record.declaration_index as usize) < counts.item_count
            || record.generic_param_count != 0
            || record.enclosing_generic_param_count != 0
            || record.is_bodyless
        {
            return None;
        }
        let spec_id = prepared.register_monomorphic_specialization(
            record.symbol_id,
            record.declaration_index,
            record.is_nested,
            0,
            0,
        )?;
        record.monomorphic_spec_id = Some(spec_id);
        worklist.push(spec_id);
    }
    close_specializations(
        syntax,
        dense_index,
        resolved,
        &mut TypeRows::Frozen(typed),
        &mut index,
        &mut prepared,
        &mut worklist,
    );
    prepared.is_ok().then_some(prepared)
}
