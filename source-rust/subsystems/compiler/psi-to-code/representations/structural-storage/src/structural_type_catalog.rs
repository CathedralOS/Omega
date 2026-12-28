// Role: copy-on-write `StructuralTypeCatalog` container and its `StorageLayoutInputs` projection over shared `Arc` tables.

use std::ops::Deref;
use std::sync::{Arc, OnceLock};

use psi_declaration_encoding::CodecError;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    StructuralReferentIdentity, StructuralTypeDeclaration, TerminalAccessViewInput,
    TerminalAccessViewPlan, TerminalQuotientCatalog,
};

#[derive(Clone, Debug, Eq)]
pub struct StructuralTypeCatalog(
    Arc<Vec<StructuralTypeDeclaration>>, // Retained structural type declarations in catalog order.
    Arc<Vec<StructuralReferentIdentity>>, // Referent identities paired with the declarations.
    Arc<Vec<TerminalAccessViewPlan>>, // Placed access view plans keyed by carrier `StructuralTypeId`.
    Arc<Vec<TerminalAccessViewInput>>, // Per-machine runtime parameter inputs demanding an access view.
    Option<Arc<RetainedQuotients>>, // Absent when the quotient catalog is empty; carries canonical bytes for identity checks.
    Option<Arc<RetainedAccessLifecycles>>, // Absent when no access lifecycles exist; carries canonical bytes for identity checks.
    Arc<LayoutFacts>,                      // Extra native layout facts beyond declared type shapes.
);

fn empty_declarations() -> Arc<Vec<StructuralTypeDeclaration>> {
    static EMPTY: OnceLock<Arc<Vec<StructuralTypeDeclaration>>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
}

fn empty_referents() -> Arc<Vec<StructuralReferentIdentity>> {
    static EMPTY: OnceLock<Arc<Vec<StructuralReferentIdentity>>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
}

fn empty_access_views() -> Arc<Vec<TerminalAccessViewPlan>> {
    static EMPTY: OnceLock<Arc<Vec<TerminalAccessViewPlan>>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
}

fn empty_access_view_inputs() -> Arc<Vec<TerminalAccessViewInput>> {
    static EMPTY: OnceLock<Arc<Vec<TerminalAccessViewInput>>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
}

fn empty_layout_facts() -> Arc<LayoutFacts> {
    static EMPTY: OnceLock<Arc<LayoutFacts>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(LayoutFacts::default())))
}

impl Default for StructuralTypeCatalog {
    fn default() -> Self {
        Self(
            empty_declarations(),
            empty_referents(),
            empty_access_views(),
            empty_access_view_inputs(),
            None,
            None,
            empty_layout_facts(),
        )
    }
}

impl PartialEq for StructuralTypeCatalog {
    fn eq(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.0, &other.0) || self.0 == other.0)
            && (Arc::ptr_eq(&self.1, &other.1) || self.1 == other.1)
            && (Arc::ptr_eq(&self.2, &other.2) || self.2 == other.2)
            && (Arc::ptr_eq(&self.3, &other.3) || self.3 == other.3)
            && (Arc::ptr_eq(&self.6, &other.6) || self.6 == other.6)
            && match (&self.4, &other.4) {
                (None, None) => true,
                (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
                _ => false,
            }
            && match (&self.5, &other.5) {
                (None, None) => true,
                (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
                _ => false,
            }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LayoutFacts {
    owned_sequences: Vec<(StructuralTypeId, u64)>, // Closed-roster byte capacities for owned sequence carriers.
    package_witnesses: Vec<StructuralTypeId>, // Sorted so `StorageLayoutInputs::is_package_witness` can binary-search.
    execution_owners: Vec<runtime_abi::ExecutionOwnerHome>, // Execution-owner home metadata bound to native storage.
    disable_x86_64_internal_vector128: bool, // Suppresses x86_64 128-bit internal vector layout when true.
}

impl LayoutFacts {
    fn is_empty(&self) -> bool {
        self.owned_sequences.is_empty()
            && self.package_witnesses.is_empty()
            && self.execution_owners.is_empty()
            && !self.disable_x86_64_internal_vector128
    }
}

/// Facts that affect native storage beyond a type's declared shape.
#[derive(Clone, Copy, Debug, Default)]
pub struct StorageLayoutInputs<'a> {
    pub owned_sequences: &'a [(StructuralTypeId, u64)], // Closed-roster capacities for owned sequence carriers.
    pub package_witnesses: &'a [StructuralTypeId], // Must remain sorted; `is_package_witness` binary-searches this slice.
    pub execution_owners: &'a [runtime_abi::ExecutionOwnerHome], // Execution-owner homes affecting native storage layout.
    pub disable_x86_64_internal_vector128: bool, // Opts out of x86_64 128-bit internal vector layout.
}

impl StorageLayoutInputs<'_> {
    pub fn is_package_witness(self, id: StructuralTypeId) -> bool {
        self.package_witnesses.binary_search(&id).is_ok()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RetainedAccessLifecycles {
    plans: Vec<terminal_psi::TerminalAccessLifecyclePlan>,
    canonical: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RetainedQuotients {
    catalog: TerminalQuotientCatalog,
    canonical: Vec<u8>,
}

static EMPTY_QUOTIENTS: TerminalQuotientCatalog = TerminalQuotientCatalog {
    representations: Vec::new(),
    operations: Vec::new(),
    adaptations: Vec::new(),
};

impl StructuralTypeCatalog {
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
            && Arc::ptr_eq(&self.1, &other.1)
            && Arc::ptr_eq(&self.2, &other.2)
            && Arc::ptr_eq(&self.3, &other.3)
            && Arc::ptr_eq(&self.6, &other.6)
            && match (&self.4, &other.4) {
                (None, None) => true,
                (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                _ => false,
            }
            && match (&self.5, &other.5) {
                (None, None) => true,
                (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                _ => false,
            }
    }

    pub fn with_access_lifecycles(
        mut self,
        plans: Vec<terminal_psi::TerminalAccessLifecyclePlan>,
    ) -> Result<Self, CodecError> {
        self.5 = if plans.is_empty() {
            None
        } else {
            let canonical = psi_declaration_encoding::encode_access_lifecycle_catalog(&plans)?;
            Some(Arc::new(RetainedAccessLifecycles { plans, canonical }))
        };
        Ok(self)
    }

    pub fn access_lifecycles(&self) -> &[terminal_psi::TerminalAccessLifecyclePlan] {
        self.5
            .as_ref()
            .map_or(&[], |catalog| catalog.plans.as_slice())
    }

    pub fn access_lifecycle_identity_bytes(&self) -> &[u8] {
        self.5
            .as_ref()
            .map_or(&[], |catalog| catalog.canonical.as_slice())
    }

    pub fn with_quotients(mut self, catalog: TerminalQuotientCatalog) -> Result<Self, CodecError> {
        self.4 = if catalog == EMPTY_QUOTIENTS {
            None
        } else {
            let canonical = psi_declaration_encoding::encode_quotient_catalog(&catalog)?;
            Some(Arc::new(RetainedQuotients { catalog, canonical }))
        };
        Ok(self)
    }

    pub fn quotients(&self) -> &TerminalQuotientCatalog {
        self.4.as_ref().map_or(&EMPTY_QUOTIENTS, |row| &row.catalog)
    }

    pub fn quotient_identity_bytes(&self) -> &[u8] {
        self.4.as_ref().map_or(&[], |row| row.canonical.as_slice())
    }

    pub fn new(
        declarations: Vec<StructuralTypeDeclaration>,
        referents: Vec<StructuralReferentIdentity>,
    ) -> Self {
        Self(
            if declarations.is_empty() {
                empty_declarations()
            } else {
                Arc::new(declarations)
            },
            if referents.is_empty() {
                empty_referents()
            } else {
                Arc::new(referents)
            },
            empty_access_views(),
            empty_access_view_inputs(),
            None,
            None,
            empty_layout_facts(),
        )
    }

    /// Native owned sequences keep their elements inside the transferred value.
    /// A closed construction roster bounds each carrier without allocation or a
    /// pointer into an expired producer frame. This bound is a storage choice;
    /// every value still carries its own live length. No constructor means no
    /// bound, rather than permission to invent one for an external input.
    pub fn with_owned_sequence_bounds(mut self, bounds: Vec<(StructuralTypeId, u64)>) -> Self {
        if bounds.is_empty() && self.6.owned_sequences.is_empty() {
            return self;
        }
        Arc::make_mut(&mut self.6).owned_sequences = bounds;
        self
    }

    pub fn owned_sequence_bounds(&self) -> &[(StructuralTypeId, u64)] {
        &self.6.owned_sequences
    }

    pub fn with_package_witnesses(
        mut self,
        packages: &terminal_psi::TerminalPackageCatalog,
    ) -> Self {
        let witnesses = packages.abstract_witnesses();
        if witnesses.is_empty() && self.6.package_witnesses.is_empty() {
            return self;
        }
        Arc::make_mut(&mut self.6).package_witnesses = witnesses;
        self
    }

    pub fn with_execution_owners(mut self, owners: Vec<runtime_abi::ExecutionOwnerHome>) -> Self {
        if owners.is_empty() && self.6.execution_owners.is_empty() {
            return self;
        }
        Arc::make_mut(&mut self.6).execution_owners = owners;
        self
    }

    pub fn with_disable_x86_64_internal_vector128(mut self, disable: bool) -> Self {
        if self.6.disable_x86_64_internal_vector128 == disable {
            return self;
        }
        Arc::make_mut(&mut self.6).disable_x86_64_internal_vector128 = disable;
        self
    }

    pub fn storage_inputs(&self) -> StorageLayoutInputs<'_> {
        StorageLayoutInputs {
            owned_sequences: &self.6.owned_sequences,
            package_witnesses: &self.6.package_witnesses,
            execution_owners: &self.6.execution_owners,
            disable_x86_64_internal_vector128: self.6.disable_x86_64_internal_vector128,
        }
    }

    pub fn with_access_views(mut self, plans: Vec<TerminalAccessViewPlan>) -> Self {
        self.2 = if plans.is_empty() {
            empty_access_views()
        } else {
            Arc::new(plans)
        };
        self
    }

    pub fn access_views(&self) -> &[TerminalAccessViewPlan] {
        self.2.as_slice()
    }

    pub fn with_access_view_inputs(mut self, inputs: Vec<TerminalAccessViewInput>) -> Self {
        self.3 = if inputs.is_empty() {
            empty_access_view_inputs()
        } else {
            Arc::new(inputs)
        };
        self
    }

    pub fn access_view_inputs(&self) -> &[TerminalAccessViewInput] {
        self.3.as_slice()
    }

    // We require a unique match at every lookup (input, carrier, plan) so duplicate
    // catalog entries fail closed instead of silently picking the first match.
    pub fn access_parameter_demand(
        &self,
        machine: semantic_vocabulary::MachineId,
        runtime_position: usize,
        parameter: &terminal_psi::StructuralParameterDeclaration,
    ) -> Option<(&TerminalAccessViewInput, &TerminalAccessViewPlan)> {
        if parameter.access == terminal_psi::StructuralAccess::Owned
            || self.access_view_inputs().is_empty()
            || self.access_views().is_empty()
        {
            return None;
        }
        let mut inputs = self.access_view_inputs().iter().filter(|input| {
            input.machine == machine
                && usize::try_from(input.runtime_position).ok() == Some(runtime_position)
        });
        let (Some(input), None) = (inputs.next(), inputs.next()) else {
            return None;
        };
        let mut carriers = self
            .iter()
            .filter(|carrier| carrier.id == parameter.structural_type);
        let (Some(carrier), None) = (carriers.next(), carriers.next()) else {
            return None;
        };
        if carrier.identity != input.carrier_identity || parameter.access != input.access {
            return None;
        }
        let mut plans = self
            .access_views()
            .iter()
            .filter(|plan| plan.carrier == carrier.id);
        let (Some(plan), None) = (plans.next(), plans.next()) else {
            return None;
        };
        if plan.view_identity != input.view_identity
            || plan.policy_identity != input.policy_identity
            || plan.policy_plan_machine_identity != input.policy_plan_machine_identity
            || plan.schema_identity != input.schema_identity
            || plan.placement.content_interpretation().commitment() != input.placement_commitment
        {
            return None;
        }
        Some((input, plan))
    }

    pub fn referents(&self) -> &[StructuralReferentIdentity] {
        self.1.as_slice()
    }

    pub fn as_slice(&self) -> &[StructuralTypeDeclaration] {
        self.0.as_slice()
    }

    pub fn make_mut(&mut self) -> &mut Vec<StructuralTypeDeclaration> {
        Arc::make_mut(&mut self.0)
    }
}

impl From<Vec<StructuralTypeDeclaration>> for StructuralTypeCatalog {
    fn from(declarations: Vec<StructuralTypeDeclaration>) -> Self {
        Self::new(declarations, Vec::new())
    }
}

impl FromIterator<StructuralTypeDeclaration> for StructuralTypeCatalog {
    fn from_iter<T: IntoIterator<Item = StructuralTypeDeclaration>>(declarations: T) -> Self {
        Self::from(declarations.into_iter().collect::<Vec<_>>())
    }
}

impl Deref for StructuralTypeCatalog {
    type Target = [StructuralTypeDeclaration];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl<'a> IntoIterator for &'a StructuralTypeCatalog {
    type Item = &'a StructuralTypeDeclaration;
    type IntoIter = std::slice::Iter<'a, StructuralTypeDeclaration>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl PartialEq<Vec<StructuralTypeDeclaration>> for StructuralTypeCatalog {
    fn eq(&self, other: &Vec<StructuralTypeDeclaration>) -> bool {
        self.4.is_none()
            && self.5.is_none()
            && self.6.is_empty()
            && self.referents().is_empty()
            && self.access_views().is_empty()
            && self.access_view_inputs().is_empty()
            && self.as_slice() == other.as_slice()
    }
}

impl PartialEq<StructuralTypeCatalog> for Vec<StructuralTypeDeclaration> {
    fn eq(&self, other: &StructuralTypeCatalog) -> bool {
        other.4.is_none()
            && other.5.is_none()
            && other.6.is_empty()
            && other.referents().is_empty()
            && other.access_views().is_empty()
            && other.access_view_inputs().is_empty()
            && self.as_slice() == other.as_slice()
    }
}

pub fn unique_structural_type<'a>(
    types: impl Iterator<Item = &'a StructuralTypeDeclaration>,
    identity: StructuralTypeId,
) -> Option<&'a StructuralTypeDeclaration> {
    let mut declarations = types.filter(|declaration| declaration.id == identity);
    match (declarations.next(), declarations.next()) {
        (Some(declaration), None) => Some(declaration),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_catalogs_share_empty_backing_arcs_and_skip_noop_clones() {
        let default_catalog = StructuralTypeCatalog::default();
        let empty_catalog = StructuralTypeCatalog::new(Vec::new(), Vec::new());
        assert!(default_catalog.ptr_eq(&empty_catalog));
        assert_eq!(default_catalog, empty_catalog);
        let configured_catalog = empty_catalog
            .clone()
            .with_owned_sequence_bounds(Vec::new())
            .with_execution_owners(Vec::new())
            .with_access_views(Vec::new())
            .with_access_view_inputs(Vec::new())
            .with_disable_x86_64_internal_vector128(false);
        assert!(default_catalog.ptr_eq(&configured_catalog));
        assert_eq!(configured_catalog, Vec::new());
        let vector_disabled_catalog = configured_catalog
            .clone()
            .with_disable_x86_64_internal_vector128(true);
        assert!(
            vector_disabled_catalog
                .storage_inputs()
                .disable_x86_64_internal_vector128
        );
        assert!(
            vector_disabled_catalog.ptr_eq(
                &vector_disabled_catalog
                    .clone()
                    .with_disable_x86_64_internal_vector128(true)
            )
        );
        let vector_restored_catalog =
            vector_disabled_catalog.with_disable_x86_64_internal_vector128(false);
        assert!(
            !vector_restored_catalog
                .storage_inputs()
                .disable_x86_64_internal_vector128
        );
    }

    #[test]
    fn storage_layout_inputs_checks_sorted_package_witnesses() {
        let first_type_id = StructuralTypeId::new(10).unwrap();
        let second_type_id = StructuralTypeId::new(20).unwrap();
        let third_type_id = StructuralTypeId::new(30).unwrap();
        let miss = StructuralTypeId::new(15).unwrap();
        let witnesses = [first_type_id, second_type_id, third_type_id];
        let inputs = StorageLayoutInputs {
            owned_sequences: &[],
            package_witnesses: &witnesses,
            execution_owners: &[],
            disable_x86_64_internal_vector128: false,
        };
        assert!(inputs.is_package_witness(first_type_id));
        assert!(inputs.is_package_witness(second_type_id));
        assert!(inputs.is_package_witness(third_type_id));
        assert!(!inputs.is_package_witness(miss));
    }
}
