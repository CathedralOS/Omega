//! A carried type depends on its supplier's checked Product. The review binds
//! the exact nominal to that occurrence's source commitment. Public exposure
//! subsumes package-private use in this coarse compatibility dependency.
use super::super::declarations::unavailable;
use super::super::input::PolicySource;
use diagnostics::Diagnostic;
use review_evidence::record::{
    PackagePolicySemanticDependency, PackageReviewNominalIdentity, PackageReviewNominalOwner,
    PackageReviewSemanticDependencyExposure as Exposure,
};
use semantic_vocabulary::PackageKeyIdentity;
use source_provenance::PackageSourceConsumptionCommitment;
use std::cell::RefCell;

pub(in crate::planning::package_review) struct CarriedTypes {
    suppliers: Vec<(PackageKeyIdentity, PackageSourceConsumptionCommitment)>,
    // Only the emitted review reads this inventory. Checking and name resolution
    // use the accepted source's own declaration scope.
    uses: RefCell<
        Vec<(
            PackageReviewNominalIdentity,
            PackageSourceConsumptionCommitment,
            Exposure,
        )>,
    >,
}

impl CarriedTypes {
    pub(in crate::planning::package_review) fn new(
        inputs: &package_compilation::PackageCompilationInputs,
        target: target::TargetProfile,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut suppliers: Vec<(PackageKeyIdentity, PackageSourceConsumptionCommitment)> =
            Vec::new();
        for (scope, handoff) in inputs.dependency_build_handoff_instances() {
            if scope != package_compilation::build_declarations::DependencyPurpose::Product {
                continue;
            }
            if handoff.target() != target {
                return Err(unavailable(
                    "a unique checked supplier source occurrence on this target",
                ));
            }
            let package = handoff.package();
            match suppliers.binary_search_by_key(&package, |&(key, _)| key) {
                Ok(_) => {
                    return Err(unavailable(
                        "a unique checked supplier source occurrence on this target",
                    ));
                }
                Err(slot) => {
                    suppliers.insert(slot, (package, handoff.source_consumption_commitment()));
                }
            }
        }
        Ok(Self {
            suppliers,
            uses: RefCell::default(),
        })
    }

    pub(in crate::planning::package_review) fn retain(
        &self,
        dependency: PackageReviewNominalIdentity,
        exposure: Exposure,
    ) -> Result<(), Vec<Diagnostic>> {
        let PackageReviewNominalOwner::Package(owner) = dependency.owner() else {
            return Err(unavailable("the package owner of a carried type"));
        };
        let commitment = self
            .suppliers
            .binary_search_by_key(&owner, |&(key, _)| key)
            .map(|slot| self.suppliers[slot].1)
            .map_err(|_| {
                unavailable("the checked Product source commitment of a carried type's supplier")
            })?;
        let mut uses = self.uses.borrow_mut();
        match uses.binary_search_by(|entry| entry.0.cmp(&dependency)) {
            Ok(slot) => {
                if exposure == Exposure::PublicInterface {
                    uses[slot].2 = exposure;
                }
            }
            Err(slot) => uses.insert(slot, (dependency, commitment, exposure)),
        }
        Ok(())
    }
}

impl PolicySource<'_> {
    pub(in crate::planning::package_review) fn carried_dependencies(
        &self,
        package: PackageKeyIdentity,
    ) -> Result<Vec<PackagePolicySemanticDependency>, Vec<Diagnostic>> {
        use source_compiler::representations::source_state::references::{
            DeclarationSelection, collect_program_declarations,
            collect_selected_program_type_occurrences, collect_type_symbol_dependencies,
        };
        let source = self.typed();
        let symbols = &source.symbols;
        let owners = DeclarationSelection::from_symbols(
            collect_program_declarations(source)
                .into_iter()
                .filter(|&owner| {
                    symbols.symbol_package_identity(owner) == Some(package)
                        && symbols.symbol_is_in_dependency_scope(
                            owner,
                            source_provenance::DependencyScope::Product,
                        )
                }),
        );
        let mut visited: Vec<(u32, u32)> = Vec::new();
        for occurrence in collect_selected_program_type_occurrences(source, &owners) {
            let key = (
                occurrence.reference.arena_index(),
                occurrence.reference.generation(),
            );
            match visited.binary_search(&key) {
                Ok(_) => continue,
                Err(slot) => visited.insert(slot, key),
            }
            for symbol in collect_type_symbol_dependencies(source, occurrence.reference) {
                if !symbols.symbols().nodes().is_valid(symbol) {
                    return Err(unavailable("a stale declaration in a carried type"));
                }
                if let Some(owner) = symbols.symbol_package_identity(symbol)
                    && owner != package
                    && matches!(
                        symbols.get(symbol).kind,
                        symbols::SymbolKind::Data
                            | symbols::SymbolKind::TypeAlias
                            | symbols::SymbolKind::Domain
                    )
                {
                    self.carried_types
                        .retain(self.nominal(symbol)?, Exposure::PrivateImplementation)?;
                }
            }
        }
        Ok(self
            .carried_types
            .uses
            .borrow()
            .iter()
            .map(|(dependency, supplier_sources, exposure)| {
                PackagePolicySemanticDependency::CarriedType {
                    dependency: dependency.clone(),
                    supplier_sources: *supplier_sources,
                    exposure: *exposure,
                }
            })
            .collect())
    }
}
