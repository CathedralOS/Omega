//! Identify numeric declarations a checked package exposes through its entry
//! or its selected provider bodies. Without an exact indirect-call closure,
//! review must cover every declared numeric operation in that package.

use semantic_vocabulary::{BoundaryMachineId, MachineId, TargetMachineCallable};
use std::sync::Mutex;

type NumericRequirements = Result<Vec<BoundaryMachineId>, &'static str>;

/// One immutable answer per entry and selected provider-body set of this
/// judgment. Deployments selecting the same bodies share the same source fact.
#[derive(Debug, Default)]
pub(crate) struct NumericReviewInventory {
    by_roots: Mutex<Vec<(Vec<MachineId>, NumericRequirements)>>,
}

impl crate::AcceptedTerminalSource {
    fn package_review_roots(
        &self,
        provider_bodies: impl IntoIterator<Item = MachineId>,
    ) -> Vec<MachineId> {
        let mut roots: Vec<_> = self.entry().into_iter().chain(provider_bodies).collect();
        if roots.len() > 1 && !roots.windows(2).all(|pair| pair[0] < pair[1]) {
            roots.sort_unstable();
            roots.dedup();
        }
        roots
    }

    pub(crate) fn publish_package_review_numeric_requirements(
        &self,
        provider_bodies: impl IntoIterator<Item = MachineId>,
    ) -> Result<Vec<BoundaryMachineId>, &'static str> {
        let roots = self.package_review_roots(provider_bodies);
        let mut published = self
            .package_review_numeric
            .by_roots
            .lock()
            .map_err(|_| "the package's checked numeric review inventory")?;
        match published.binary_search_by(|(existing, _)| existing.cmp(&roots)) {
            Ok(index) => published[index].1.clone(),
            Err(index) => {
                let requirements = self.compute_numeric_requirements(&roots);
                published.insert(index, (roots, requirements.clone()));
                requirements
            }
        }
    }

    /// Return the source fact issued during provider publication. Package
    /// inspection can verify the target rows without running closure analysis.
    pub fn retained_package_review_numeric_requirements(
        &self,
        provider_bodies: impl IntoIterator<Item = MachineId>,
    ) -> Result<Vec<BoundaryMachineId>, &'static str> {
        let roots = self.package_review_roots(provider_bodies);
        if roots.is_empty() {
            return Ok(Vec::new());
        }
        let published = self
            .package_review_numeric
            .by_roots
            .lock()
            .map_err(|_| "the package's checked numeric review inventory")?;
        let index = published
            .binary_search_by(|(existing, _)| existing.cmp(&roots))
            .map_err(|_| "the package's checked numeric review inventory")?;
        published[index].1.clone()
    }

    fn compute_numeric_requirements(&self, roots: &[MachineId]) -> NumericRequirements {
        if roots.is_empty() {
            return Ok(Vec::new());
        }
        let mut numeric_boundaries = arena::IdSet::new();
        let mut numeric = Vec::new();
        for boundary in &self.module().interfaces.boundary_machines {
            if boundary.declaration.as_ref().is_some_and(|declaration| {
                declaration.execution == terminal_psi::CheckedBoundaryExecution::NumericPrimitive
            }) {
                numeric_boundaries.insert(boundary.id);
                numeric.push(boundary.id);
            }
        }
        if numeric.is_empty() {
            return Ok(Vec::new());
        }
        let elaboration = &self.closure().elaboration();
        let Some(machines) = elaboration.call_closure(roots.iter().copied()) else {
            if numeric.len() > 1 && !numeric.is_sorted() {
                numeric.sort_unstable();
            }
            return Ok(numeric);
        };
        let mut demanded_set = arena::IdSet::new();
        let mut demanded = Vec::new();
        for machine in machines {
            let tables = elaboration
                .tables
                .machines
                .get(machine)
                .ok_or("the reached machine's checked call inventory")?;
            for call in tables.invocations.values() {
                if let terminal_check_tables::edges::Callee::Declared(
                    TargetMachineCallable::Boundary(boundary),
                ) = call.callee
                    && numeric_boundaries.contains(boundary)
                    && demanded_set.insert(boundary)
                {
                    demanded.push(boundary);
                }
            }
        }
        if demanded.len() > 1 && !demanded.is_sorted() {
            demanded.sort_unstable();
        }
        Ok(demanded)
    }
}
