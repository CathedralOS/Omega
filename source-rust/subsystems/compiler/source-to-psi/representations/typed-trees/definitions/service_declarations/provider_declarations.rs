pub use super::inventory_records::{
    AcceptedContractDeclaration, AcceptedMachineDeclaration, AcceptedTemplateDeclaration,
    SelectedTargetMachineOrigin, TrustDeclarationCardinality, TrustDeclarations,
};
use diagnostics::{Diagnostic, TypingRefusalKind};
use std::sync::{Arc, OnceLock};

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

/// Declaration catalogs share the exact immutable source owner. Preparing
/// them grants no checking or admission authority: the product factory must
/// separately retain the route's acceptance of that same source.
pub struct PreparedProviderInventory<
    Owner: AsRef<crate::source_state::TypedTrees> = crate::source_state::FrozenTypedTrees,
> {
    owner: Arc<Owner>,
    origins: OnceLock<Vec<SelectedTargetMachineOrigin>>,
    trust: OnceLock<Result<TrustDeclarations, Diagnostic>>,
    services: Arc<super::PreparedServiceCatalog>,
}

impl<Owner: AsRef<crate::source_state::TypedTrees>> PreparedProviderInventory<Owner> {
    pub fn new(
        owner: Arc<Owner>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Self {
        let services = super::PreparedServiceCatalog::prepare(
            ProviderPlanningContext::new(
                owner.as_ref().as_ref(),
                source_provenance::DependencyScope::Product,
            ),
            exact_toolchain_sources,
        );
        Self {
            owner,
            origins: OnceLock::new(),
            trust: OnceLock::new(),
            services: Arc::new(services),
        }
    }

    pub fn program(&self) -> &Arc<Owner> {
        &self.owner
    }

    pub fn retained_service_catalog(&self) -> Arc<super::PreparedServiceCatalog> {
        Arc::clone(&self.services)
    }

    pub fn service_declarations(
        &self,
    ) -> impl Iterator<Item = super::PreparedServiceDeclaration<'_>> {
        self.services.declared_traits()
    }

    pub fn services_for(&self, owner: &Owner) -> Result<super::ServiceCatalog<'_>, Diagnostic> {
        self.require_owner(owner)?;
        self.services.bind(ProviderPlanningContext::new(
            self.owner.as_ref().as_ref(),
            source_provenance::DependencyScope::Product,
        ))
    }

    pub fn origins_for(&self, owner: &Owner) -> Result<&[SelectedTargetMachineOrigin], Diagnostic> {
        self.require_owner(owner)?;
        Ok(self.origins())
    }

    pub fn origins(&self) -> &[SelectedTargetMachineOrigin] {
        self.origins.get_or_init(|| {
            provider_target_declarations(
                self.owner.as_ref().as_ref(),
                source_provenance::DependencyScope::Product,
            )
        })
    }

    fn require_owner(&self, owner: &Owner) -> Result<(), Diagnostic> {
        if !std::ptr::eq(self.owner.as_ref(), owner) {
            return Err(Diagnostic::error(
                "provider declarations belong to another source program",
            )
            .with_refusal_kind(TypingRefusalKind::ServiceCatalogOwnerMismatch));
        }
        Ok(())
    }

    /// Read the source census captured for this invocation before provider selection.
    pub fn published_trust_declarations(&self) -> Result<&TrustDeclarations, Diagnostic> {
        self.trust
            .get()
            .ok_or_else(|| {
                Diagnostic::error("root grants have no published source declarations")
                    .with_refusal_kind(TypingRefusalKind::ServiceCatalogInvalid)
            })?
            .as_ref()
            .map_err(Clone::clone)
    }

    /// Retain every authored claim, including claims the program never uses.
    /// Missing checked receipts remain explicit; only a requested claim
    /// asks trust settlement to consume its template or contract evidence.
    pub fn trust_declarations(&self) -> Result<&TrustDeclarations, Diagnostic> {
        self.trust
            .get_or_init(|| {
                let typed = self.owner.as_ref().as_ref();
                let machines = typed
                    .machines()
                    .iter()
                    .filter(|machine| {
                        machine.supply_mode
                            == source_declarations::MachineSupplyMode::AdmissionClaim
                    })
                    .map(|machine| {
                        let declaration_identity = typed
                            .normalized_hermetic_symbol_identity(machine.symbol)
                            .map_err(|reason| {
                                Diagnostic::error(format!(
                                    "admitted machine `{}` has no exact declaration identity: {reason}",
                                    machine.name,
                                ))
                                .with_refusal_kind(
                                    TypingRefusalKind::ServiceDeclarationIdentityInvalid,
                                )
                            })?;
                        Ok(AcceptedMachineDeclaration {
                            machine: machine.symbol,
                            declaration_identity,
                            package_identity: typed.symbols.symbol_package_identity(machine.symbol),
                            name: machine.name.as_str().to_owned(),
                            template: Err(TrustDeclarationCardinality::Missing),
                            contract: Err(TrustDeclarationCardinality::Missing),
                        })
                    })
                    .collect::<Result<Vec<_>, Diagnostic>>()?;
                Ok(TrustDeclarations {
                    machines: machines.into_boxed_slice(),
                })
            })
            .as_ref()
            .map_err(Clone::clone)
    }
}

pub fn provider_target_declarations(
    _typed: &crate::source_state::TypedTrees,
    _scope: source_provenance::DependencyScope,
) -> Vec<SelectedTargetMachineOrigin> {
    Vec::new()
}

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

#[cfg(test)]
mod inventory_tests {
    use super::PreparedProviderInventory;
    use crate::source_state::{FrozenTypedTrees, TypedTrees};
    use std::sync::Arc;

    #[test]
    fn catalogs_require_the_exact_immutable_owner_even_for_equal_source() {
        let owner = Arc::new(FrozenTypedTrees::from(TypedTrees::default()));
        let other = Arc::new(owner.as_ref().clone());
        let issued = [(source_text::SourceId(7), [0x31; 32])];
        let mut registry = issued.to_vec();
        let inventory = PreparedProviderInventory::new(Arc::clone(&owner), &registry);
        registry[0] = (source_text::SourceId(22), [0xb7; 32]);
        drop(registry);
        assert!(Arc::ptr_eq(inventory.program(), &owner));
        assert!(inventory.services_for(&owner).is_ok());
        assert!(inventory.origins_for(&owner).is_ok());
        assert_eq!(
            inventory.services_for(&other).err().unwrap().refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::ServiceCatalogOwnerMismatch
            ))
        );
        assert_eq!(
            inventory.origins_for(&other).err().unwrap().refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::ServiceCatalogOwnerMismatch
            ))
        );
        assert_eq!(
            inventory
                .services_for(&owner)
                .unwrap()
                .exact_toolchain_sources(),
            &issued,
        );
        let catalog = inventory.retained_service_catalog();
        assert_eq!(
            catalog
                .bind(super::ProviderPlanningContext::new(
                    owner.as_ref().as_ref(),
                    source_provenance::DependencyScope::Build,
                ))
                .err()
                .unwrap()
                .refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::ServiceCatalogOwnerMismatch
            ))
        );
    }

    #[test]
    fn retained_catalogs_and_empty_trust_are_shared_for_one_owner() {
        let owner = Arc::new(FrozenTypedTrees::from(TypedTrees::default()));
        let inventory = PreparedProviderInventory::new(Arc::clone(&owner), &[]);
        assert!(Arc::ptr_eq(
            &inventory.retained_service_catalog(),
            &inventory.retained_service_catalog()
        ));
        assert_eq!(
            inventory
                .published_trust_declarations()
                .unwrap_err()
                .refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::ServiceCatalogInvalid
            ))
        );
        let trust = inventory.trust_declarations().unwrap();
        assert!(std::ptr::eq(
            trust,
            inventory.published_trust_declarations().unwrap()
        ));
        assert!(trust.machines.is_empty());
        assert!(std::ptr::eq(trust, inventory.trust_declarations().unwrap()));
    }

    #[test]
    fn malformed_claims_cannot_invent_a_declaration_identity() {
        let mut symbols = crate::source_symbols::SymbolTableBuilder::new();
        let first = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("First"),
        );
        let second = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("Second"),
        );
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        for (symbol, name) in [(first, "First"), (second, "Second")] {
            typed.push_machine(crate::source_state::machine::Machine {
                symbol,
                name: name.into(),
                supply_mode: source_declarations::MachineSupplyMode::AdmissionClaim,
                ..Default::default()
            });
        }
        let inventory =
            PreparedProviderInventory::new(Arc::new(FrozenTypedTrees::from(typed)), &[]);
        let error = inventory.trust_declarations().unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::ServiceDeclarationIdentityInvalid
            ))
        );
        assert!(error.message.contains("First"));
    }
}
