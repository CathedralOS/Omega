//! Settle closed builtin integer-family applications (`i<W>`, `u<W>`) into
//! their builtin carrier types during typed preparation.

use crate::source_state::TypedTrees;
use crate::source_state::types::TypeReferenceNode;

/// At preparation, an evaluated width names the same builtin carrier as its
/// literal spelling. Replace the family at its existing occurrence so fields,
/// operands and contracts all observe the same type.
pub(crate) fn prepare(program: &mut TypedTrees) -> Result<(), &'static str> {
    prepare_from(program, 0)
}

pub(crate) fn prepare_from(program: &mut TypedTrees, start: usize) -> Result<(), &'static str> {
    let table = &program.type_reference_table;
    if start >= table.type_reference_count() {
        return Ok(());
    }
    let mut families = Vec::new();
    for (site, node) in table.type_reference_rows_from(start) {
        if let TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            lifetime_arguments,
            ..
        } = node
            && let Some(sign) = program.symbols.integer_family(*base_symbol)
            && lifetime_arguments.is_empty()
            && let [argument] = table.type_reference_handles(*arguments)
        {
            families.push((site, *base_symbol, sign, *argument));
        }
    }
    for (site, family, sign, argument) in families {
        let width = program.static_operand_from_type_reference(argument)?;
        if let Some(carrier) = program.closed_integer_family_reference(sign, &width)? {
            program
                .type_reference_table
                .substitute_from(site, carrier)?;
            program
                .type_reference_table
                .retain_integer_family_argument(site, family, argument)?;
        }
    }
    Ok(())
}
