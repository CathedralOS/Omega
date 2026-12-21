use super::*;

/// An isolated free entry cannot introduce constants, conformances, or
/// domain declarations. Seed its new bodies and close their calls against
/// the installed specializations. New layout demands need full preparation.
pub fn prepare_appended_build_entry(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prefix: &PreparedSideTable,
    counts: syntax_trees::SyntaxTableCounts,
    first_type: usize,
) -> Option<PreparedSideTable> {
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
    let mut index = DeclarationIndex::build(syntax, dense_index, resolved, typed);
    if index.fixed_array_extent_calls.iter().any(|&expression| {
        !matches!(dense_index.expression_slot(expression), Some(slot) if (slot as usize) < first_expression)
    }) || resolved.call_routes.iter().any(|entry| {
        entry.expression_slot as usize >= first_expression && matches!(entry.route.kind, CallRouteKind::DataLayout(_))
    }) {
        return None;
    }
    let mut prepared = prefix.clone();
    let mut worklist = SpecializationWorklist::with_capacity(1);
    for record in &index.machines {
        if (record.declaration_index as usize) < counts.item_count {
            continue;
        }
        if record.generic_param_count != 0
            || record.enclosing_generic_param_count != 0
            || record.is_bodyless
        {
            return None;
        }
        worklist.push(prepared.register_monomorphic_specialization(
            record.symbol_id,
            record.declaration_index,
            record.is_nested,
            0,
            0,
        )?);
    }
    let mut non_const_exprs = vec![0u64; dense_index.table_counts().expression_count.div_ceil(64)];
    close_specializations(
        PreparationInputs {
            syntax,
            dense_index,
            resolved,
            typed,
        },
        &mut index,
        &mut prepared,
        &mut worklist,
        &mut non_const_exprs,
    );
    prepared.is_ok().then_some(prepared)
}
