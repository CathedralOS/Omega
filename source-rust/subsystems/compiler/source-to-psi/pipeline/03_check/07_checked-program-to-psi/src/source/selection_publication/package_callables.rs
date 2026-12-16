use super::SymbolRows;
use super::declarations::CallableScope;
use crate::source_state::TypedTrees;
use crate::source_state::expression::ExpressionNode;
use crate::source_state::references::type_reference_inputs;
use crate::source_state::types::TypeReferenceNode;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

#[inline]
const fn symbol_sort_key(handle: SymbolHandle) -> (u32, u32) {
    (handle.arena_index(), handle.generation())
}

#[inline]
pub(super) const fn package_binding_sort_key(
    binding: (SymbolHandle, SymbolHandle),
) -> ((u32, u32), (u32, u32)) {
    (symbol_sort_key(binding.0), symbol_sort_key(binding.1))
}

/// Record pre-collected `(callable, state, witness)` package bindings into
/// `contracts` without touching `FrozenTypedTrees`.
pub(super) fn retain_bindings_from_summary(
    bindings: &[(SymbolHandle, SymbolHandle, SymbolHandle)],
    contracts: &mut SymbolRows<CallableScope>,
) -> Result<(), Diagnostic> {
    for &(callable, state, witness) in bindings {
        let row = contracts.get_or_insert_with(callable, CallableScope::default)?;
        let binding = (state, witness);
        let binding_key = package_binding_sort_key(binding);
        if let Err(insert_pos) = row
            .package_bindings
            .binary_search_by_key(&binding_key, |&existing| package_binding_sort_key(existing))
        {
            row.package_bindings.insert(insert_pos, binding);
        }
    }
    Ok(())
}

/// Extract `(callable, state, witness)` package bindings from `TypedTrees` so
/// selection publication can consume them through [`retain_bindings_from_summary`].
pub(super) fn collect_typed_trees_bindings(
    typed: &TypedTrees,
) -> Result<Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>, Diagnostic> {
    if typed.package_openings.is_empty() {
        return Ok(Vec::new());
    }
    let mut states = SymbolRows::<Vec<SymbolHandle>>::new(typed.symbols.symbols().nodes().len());
    let mut has_witness_owners = false;
    for (_, opening) in typed.package_openings.iter() {
        for &(_, witness) in &opening.witnesses {
            let TypeReferenceNode::Named { symbol, .. } =
                typed.type_reference_table.type_reference(witness)
            else {
                continue;
            };
            let owners = states.get_or_insert_with(*symbol, Vec::new)?;
            let state_key = symbol_sort_key(opening.state);
            if let Err(insert_pos) =
                owners.binary_search_by_key(&state_key, |&existing| symbol_sort_key(existing))
            {
                owners.insert(insert_pos, opening.state);
                has_witness_owners = true;
            }
        }
    }
    if !has_witness_owners {
        return Ok(Vec::new());
    }
    let mut collected = Vec::new();
    for field in &typed.package_projections {
        let TypeReferenceNode::Callable { contract } =
            typed.type_reference_table.type_reference(field.result_type)
        else {
            continue;
        };
        let callable = typed.runtime_callable_contract(*contract).signature.symbol;
        let opening = typed.package_opening(field.opening);
        for &(_, witness) in &opening.witnesses {
            if let TypeReferenceNode::Named { symbol, .. } =
                typed.type_reference_table.type_reference(witness)
                && typed.type_reference_mentions_any(field.result_type, &[*symbol])
            {
                collected.push((callable, opening.state, *symbol));
            }
        }
    }
    // A repack applies a fresh receiving signature, distinct from the projected
    // source signature. Its own checked substitutions identify the captured types.
    let mut callable_fields = Vec::new();
    for (_, expression) in typed.expression_table.expression_entries() {
        let ExpressionNode::StructLiteral(literal) = expression else {
            continue;
        };
        let Some(package) = &literal.package else {
            continue;
        };
        callable_fields.clear();
        for field in &package.fields {
            if let TypeReferenceNode::Callable { contract } =
                typed.type_reference_table.type_reference(field.ty)
            {
                let callable = typed.runtime_callable_contract(*contract).signature.symbol;
                callable_fields.push((field.ty, callable));
            }
        }
        if callable_fields.is_empty() {
            continue;
        }
        for &substitution in &package.witnesses {
            for symbol in type_reference_inputs(typed, substitution).symbols {
                if let Some(owners) = states.get(&symbol) {
                    for &(field_type, callable) in &callable_fields {
                        if typed.type_reference_mentions_any(field_type, &[symbol]) {
                            for &state in owners {
                                collected.push((callable, state, symbol));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(collected)
}
