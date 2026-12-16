pub(crate) mod context {
    use crate::source_state::TypedTrees;
    use source_provenance::DependencyScope;
    use symbols::SymbolHandle;

    #[derive(Copy, Clone)]
    pub struct ProviderPlanningContext<'p> {
        pub typed: &'p TypedTrees,
        pub scope: DependencyScope,
    }

    impl<'p> ProviderPlanningContext<'p> {
        pub const fn new(typed: &'p TypedTrees, scope: DependencyScope) -> Self {
            Self { typed, scope }
        }

        pub fn contains(self, symbol: SymbolHandle) -> bool {
            self.typed
                .symbols
                .symbol_is_in_dependency_scope(symbol, self.scope)
        }
    }
}
pub use context::ProviderPlanningContext;

pub fn satisfaction_provider_declaration(
    typed: &crate::source_state::TypedTrees,
    machine: &crate::source_state::machine::Machine,
) -> Option<symbols::SymbolHandle> {
    let owner = typed.symbols.get(machine.symbol).declaration_owner;
    if owner.is_valid() && typed.symbols.get(owner).kind == symbols::SymbolKind::Conformance {
        return typed
            .owned_conformance_realization(machine.symbol)
            .map(|(implementation, _)| implementation.symbol);
    }
    let attached = machine.attached_data.as_ref()?;
    let owner = typed.data_definition_by_symbol(machine.attached_data_symbol)?;
    (owner.name == *attached).then_some(owner.symbol)
}
