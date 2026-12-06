//! Stateless binder-order lookup helpers over resolved declaration slices.
use crate::source_resolved::{signature, statement};
use symbols::SymbolHandle;

// The resolver also passes temporary and growing slices here. Their address
// identifies neither the scope nor its current declaration order.
pub fn local_statement_position(
    statements: &[statement::Statement],
    symbol: SymbolHandle,
) -> Option<u32> {
    let position = statements.iter().position(
        |row| matches!(row, statement::Statement::LocalData(local) if local.symbol == symbol),
    )?;
    u32::try_from(position).ok()
}

pub fn parameter_position(
    parameters: &[signature::StateParameter],
    symbol: SymbolHandle,
) -> Option<u32> {
    let position = parameters
        .iter()
        .position(|parameter| parameter.symbol == symbol)?;
    u32::try_from(position).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lookups_follow_the_current_binder_order() {
        let symbols = [1, 2, 3, 4, 5].map(SymbolHandle::from_arena_index);
        let mut parameters = symbols.map(|symbol| signature::StateParameter {
            symbol,
            ..Default::default()
        });
        let mut locals = symbols.map(|symbol| {
            statement::Statement::LocalData(statement::LocalData {
                symbol,
                name: Default::default(),
                storage: Default::default(),
            })
        });
        assert_eq!(parameter_position(&parameters, symbols[1]), Some(1));
        assert_eq!(local_statement_position(&locals, symbols[1]), Some(1));
        parameters.swap(1, 3);
        locals.swap(1, 3);
        assert_eq!(
            (
                parameter_position(&parameters, symbols[1]),
                local_statement_position(&locals, symbols[1])
            ),
            (Some(3), Some(3))
        );
    }
}
