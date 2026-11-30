/*
    Per-node translation of syntax into the symbol-resolved carrier.

    `declarations` lowers root items into their carrier areas; `machines` lowers
    machine headers, supply contracts, and states; `bodies` translates
    statements, expressions, and operand lifetime owners; `types` lowers type
    references, type inputs, and diagnostic names. Each translator borrows the
    `Lowerer`, appends to its trees, and records the selections a later phase
    settles. Nothing here assigns a symbol.
*/

pub(crate) mod bodies;
pub(crate) mod declarations;
pub(crate) mod lowerer;
pub(crate) mod machines;
pub(crate) mod types;

pub(crate) use bodies::{expression, operand_owners, statement};
pub(crate) use declarations::{
    data, domain, item, mathematical, measure, operator, proposition, trait_definition,
    type_aliases, wire,
};
pub(crate) use machines::{machine, machine_supply, state};
pub(crate) use types::{name, type_inputs, type_reference};

use crate::resolution::lowering::lowerer::Lowerer;
use diagnostics::Diagnostic;
use syntax_trees::SyntaxTrees;

/* Translate every root item into the lowerer's trees, in source order. */
pub(crate) fn lower_items(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
) -> Result<(), Vec<Diagnostic>> {
    for &item in syntax.root_item_handles() {
        item::lower_item(lowerer, syntax, item).map_err(|diagnostic| vec![diagnostic])?;
    }
    Ok(())
}
