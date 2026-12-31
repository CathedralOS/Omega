// Immutable admitted program wrapper (`TerminalProgram` / `AdmittedTerminalProgram`)
// and lazy per-context declaration caches for Terminal Psi embedding.
//
// We share a canonical module (`ProgramStorage::Borrowed` or `Retained`) across
// independent `TerminalInstance` activations via `Arc<AdmittedTerminalProgram>`.
// Declaration lookups (`machines`, `structural_types`, `boundary_machines`)
// return zero-copy single-slice `ProgramDeclarations` views. When admitted
// `target_layouts` or `scalar_geometry` override base structural types,
// `AdmittedTerminalProgram` merges them once at construction into ONE frozen
// sorted slice so every read performs a single lookup with zero runtime overlay
// shadowing. Derived tables (`memberships`, `package_sites`, `primitive_stores`,
// `claim_roster`, `compiled` VM bytecode, and `callable_values`) initialize
// lazily inside `OnceLock`s so invocations that never touch a feature pay
// nothing for it; `with_context` shares `catalogs` and module-level
// `callable_values` while resetting the layout- and geometry-dependent caches.
// In tests, `ProgramStorage::Fixture` mutates its module in place and therefore
// bypasses those `OnceLock` caches.
//
// This module owns immutable program representation, declaration indexing, and
// context caching. Admission entry points, runtime supply validation, and
// execution setup live in `execution.rs`; mutable per-invocation state and
// adapter bindings live in `crate::embedding::instance::TerminalInstance`.
//
// Unit tests live in `program/tests.rs`.

pub(crate) mod body_view;
pub(crate) mod declarations;
mod execution;
#[cfg(test)]
mod tests;

pub(crate) use body_view::{MachineBodyView, machine_body_in_module};

use crate::boundary::effects::{AdmittedBoundarySupply, TerminalRuntimeSupplies};
use crate::boundary::errors::{TerminalArtifactInterpretError, TerminalInterpretError, malformed};
use build_model::accounting::EvaluationInvocationAccount;

pub(crate) use declarations::ProgramDeclarations;

use crate::boundary::structural_inputs::TerminalStructuralInputs;
use crate::boundary::values::TerminalScalarValue;
use crate::embedding::instance::TerminalInstance;
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, StructuralTypeId};
use terminal_psi::{
    BoundaryMachineDeclaration, StructuralTypeDeclaration, TerminalModule, TerminalPsiIdentity,
};

pub(crate) struct AdmittedTerminalProgram<'artifact> {
    // Immutable module identity, backing storage, and layout/geometry overlays
    pub(crate) identity: terminal_codec::TerminalExecutionIdentity,
    pub(crate) catalogs: std::sync::Arc<ProgramStorage<'artifact>>,
    pub(crate) target_layouts: Option<std::sync::Arc<psi_target_layouts::AdmittedTargetLayouts>>,
    /// Single frozen merged structural-type table for this execution context.
    structural_types_overlay: StructuralTypeOverlay,

    // Lazily derived per-context caches (bypassed for mutable `ProgramStorage::Fixture`)
    /// Prepared from this exact declaration view, including any layout
    /// or scalar-geometry replacements, the first time execution asks,
    /// and kept unchanged for the life of this program.
    memberships: std::sync::OnceLock<terminal_semantics::IntrinsicMemberships>,
    package_sites: std::sync::Arc<
        std::sync::OnceLock<
            Result<terminal_semantics::packages::CheckedPackageSites, &'static str>,
        >,
    >,
    /// The declaration-dependent part of every primitive store, prepared
    /// for the whole program the first time one runs.
    primitive_stores: std::sync::OnceLock<Vec<PreparedPrimitiveStore>>,
    pub(crate) park_sites: crate::activation::ParkSites,
    /// Which declared types hold claims, prepared for this exact view the
    /// first time an owned value's claims are checked.
    claim_roster:
        std::sync::OnceLock<Result<terminal_semantics::owned_structure::ClaimRoster, &'static str>>,
    // The projection borrows its program. Keep the owned result of the
    // complete capability walk instead, scoped to this immutable context.
    checked_requirements: std::sync::OnceLock<(
        Option<TerminalRuntimeSupplies>,
        crate::engine::capabilities::TerminalExecutionRequirements,
    )>,
    /// Pre-compiled flat VM representation of this program, built lazily once.
    compiled: std::sync::OnceLock<crate::instructions::vm::CompiledProgram>,
    /// Module-level callable-value rows prepared on first capability check or
    /// instantiation so repeated checks against the same program skip
    /// re-adapting every machine. Shared across execution contexts of the same
    /// immutable module; bypassed for mutable test fixtures.
    callable_values: std::sync::Arc<
        std::sync::OnceLock<
            Result<
                terminal_semantics::callable_values::CallableValueRows,
                terminal_semantics::callable_values::CallableValuePreparationError,
            >,
        >,
    >,
    /// Precomputed static reserved structural place identities across all
    /// machines in this immutable module; bypassed for mutable test fixtures.
    reserved_structural_identities: std::sync::Arc<
        std::sync::OnceLock<
            crate::memory::primitives::structural_identities::ReservedStructuralIdentities,
        >,
    >,
    /// Whether any declared structural type in this execution context carries a
    /// `FixedArray` with an `ArrayExtent::Application` length.
    has_application_array_extents: std::sync::OnceLock<bool>,
}

/// Context-specific frozen structural-type table materialized once at program
/// admission or context binding. All declaration lookups read one sorted slice
/// with zero runtime overlay shadowing.
enum StructuralTypeOverlay {
    Base,
    TargetLayouts(Option<std::sync::Arc<[StructuralTypeDeclaration]>>),
    ScalarGeometry {
        source: std::sync::Arc<[StructuralTypeDeclaration]>,
        merged: Option<std::sync::Arc<[StructuralTypeDeclaration]>>,
    },
}

impl StructuralTypeOverlay {
    fn materialize(
        base: &[StructuralTypeDeclaration],
        target_layouts: Option<&psi_target_layouts::AdmittedTargetLayouts>,
        scalar_geometry: Option<std::sync::Arc<[StructuralTypeDeclaration]>>,
    ) -> Self {
        if let Some(source) = scalar_geometry {
            let merged = declarations::merge_declarations(base, &source);
            Self::ScalarGeometry { source, merged }
        } else if let Some(layouts) = target_layouts {
            let merged = declarations::merge_declarations(base, layouts.resolved_records());
            Self::TargetLayouts(merged)
        } else {
            Self::Base
        }
    }

    #[inline]
    fn merged_slice(&self) -> Option<&[StructuralTypeDeclaration]> {
        match self {
            Self::Base => None,
            Self::TargetLayouts(merged) | Self::ScalarGeometry { merged, .. } => merged.as_deref(),
        }
    }

    fn matches_scalar_geometry(
        &self,
        requested: Option<&std::sync::Arc<[StructuralTypeDeclaration]>>,
    ) -> bool {
        match (self, requested) {
            (Self::ScalarGeometry { source, .. }, Some(requested)) => {
                std::sync::Arc::ptr_eq(source, requested) || source == requested
            }
            (Self::Base | Self::TargetLayouts(_), None) => true,
            (Self::ScalarGeometry { .. }, None)
            | (Self::Base | Self::TargetLayouts(_), Some(_)) => false,
        }
    }
}

/// One `WriteOnlyPrimitiveStore` of this program, by machine and
/// operation, with the exact destination and path its plan answers for.
struct PreparedPrimitiveStore {
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
    destination: semantic_vocabulary::PlaceId,
    path: Vec<terminal_psi::StructuralPathSegment>,
    plan: Option<crate::storage::primitive_storage::PrimitiveStorePlan>,
}

fn lookup_prepared_primitive_store(
    stores: &[PreparedPrimitiveStore],
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
) -> Option<&PreparedPrimitiveStore> {
    let key = (machine, operation);
    let first = stores.first()?;
    let first_key = (first.machine, first.operation);
    if key < first_key {
        return None;
    }
    if key == first_key {
        return Some(first);
    }
    let last_index = stores.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &stores[last_index];
    let last_key = (last.machine, last.operation);
    if key > last_key {
        return None;
    }
    if key == last_key {
        return Some(last);
    }
    if last_index <= 1 {
        return None;
    }
    stores[1..last_index]
        .binary_search_by_key(&key, |store| (store.machine, store.operation))
        .ok()
        .map(|offset| &stores[offset + 1])
}

pub(crate) enum ProgramStorage<'artifact> {
    Borrowed(terminal_codec::TerminalExecutionView<'artifact>),
    // Existing engine fixtures intentionally edit unsealed rows. They
    // cannot borrow or mutate a production closed-code owner.
    #[cfg(test)]
    Fixture(TerminalModule),
    Retained(terminal_codec::RetainedTerminalCode),
}

impl std::ops::Deref for ProgramStorage<'_> {
    type Target = TerminalModule;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Borrowed(code) => code.module(),
            Self::Retained(code) => code.view().module(),
            #[cfg(test)]
            Self::Fixture(module) => module,
        }
    }
}

impl ProgramStorage<'_> {
    pub(crate) fn closed_types(
        &self,
    ) -> Result<&terminal_codec::ClosedTypeCatalog, TerminalInterpretError> {
        match self {
            Self::Borrowed(code) => Ok(code.closed_types()),
            Self::Retained(code) => Ok(code.view().closed_types()),
            #[cfg(test)]
            Self::Fixture(_) => Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "mutable engine fixture has no sealed type catalogue",
            )),
        }
    }

    pub(crate) fn closed_module(
        &self,
    ) -> Result<&terminal_codec::ClosedTerminalModule, TerminalInterpretError> {
        Ok(self.execution_view()?.closed_module())
    }

    pub(crate) fn execution_view(
        &self,
    ) -> Result<terminal_codec::TerminalExecutionView<'_>, TerminalInterpretError> {
        match self {
            Self::Borrowed(code) => Ok(*code),
            Self::Retained(code) => Ok(code.view()),
            #[cfg(test)]
            Self::Fixture(_) => Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "mutable engine fixture has no closed publication owner",
            )),
        }
    }
}

impl AsRef<TerminalModule> for ProgramStorage<'_> {
    fn as_ref(&self) -> &TerminalModule {
        self
    }
}

impl<'artifact> AdmittedTerminalProgram<'artifact> {
    pub(crate) fn new(
        identity: terminal_codec::TerminalExecutionIdentity,
        catalogs: std::sync::Arc<ProgramStorage<'artifact>>,
        target_layouts: Option<std::sync::Arc<psi_target_layouts::AdmittedTargetLayouts>>,
        scalar_geometry: Option<std::sync::Arc<[StructuralTypeDeclaration]>>,
    ) -> Self {
        let structural_types_overlay = StructuralTypeOverlay::materialize(
            &catalogs.types.structural_types,
            target_layouts.as_deref(),
            scalar_geometry,
        );
        Self {
            identity,
            catalogs,
            target_layouts,
            structural_types_overlay,
            memberships: std::sync::OnceLock::new(),
            package_sites: std::sync::Arc::new(std::sync::OnceLock::new()),
            primitive_stores: std::sync::OnceLock::new(),
            park_sites: Default::default(),
            claim_roster: std::sync::OnceLock::new(),
            checked_requirements: std::sync::OnceLock::new(),
            compiled: std::sync::OnceLock::new(),
            callable_values: std::sync::Arc::new(std::sync::OnceLock::new()),
            reserved_structural_identities: std::sync::Arc::new(std::sync::OnceLock::new()),
            has_application_array_extents: std::sync::OnceLock::new(),
        }
    }

    pub(crate) fn with_context(
        &self,
        target_layouts: Option<std::sync::Arc<psi_target_layouts::AdmittedTargetLayouts>>,
        scalar_geometry: Option<std::sync::Arc<[StructuralTypeDeclaration]>>,
    ) -> Self {
        let structural_types_overlay = StructuralTypeOverlay::materialize(
            &self.catalogs.types.structural_types,
            target_layouts.as_deref(),
            scalar_geometry,
        );
        Self {
            identity: self.identity.clone(),
            catalogs: std::sync::Arc::clone(&self.catalogs),
            target_layouts,
            structural_types_overlay,
            memberships: std::sync::OnceLock::new(),
            package_sites: std::sync::Arc::clone(&self.package_sites),
            primitive_stores: std::sync::OnceLock::new(),
            park_sites: Default::default(),
            claim_roster: std::sync::OnceLock::new(),
            checked_requirements: std::sync::OnceLock::new(),
            compiled: std::sync::OnceLock::new(),
            callable_values: std::sync::Arc::clone(&self.callable_values),
            reserved_structural_identities: std::sync::Arc::clone(
                &self.reserved_structural_identities,
            ),
            has_application_array_extents: std::sync::OnceLock::new(),
        }
    }

    #[inline]
    pub(crate) fn is_fixture(&self) -> bool {
        #[cfg(test)]
        {
            matches!(*self.catalogs, ProgramStorage::Fixture(_))
        }
        #[cfg(not(test))]
        {
            false
        }
    }

    pub(crate) fn callable_values_rows(
        &self,
    ) -> Result<
        &terminal_semantics::callable_values::CallableValueRows,
        &terminal_semantics::callable_values::CallableValuePreparationError,
    > {
        self.callable_values
            .get_or_init(|| {
                terminal_semantics::callable_values::prepare_callable_value_rows(&self.catalogs)
            })
            .as_ref()
    }

    pub(crate) fn matches_scalar_geometry(
        &self,
        requested: Option<&std::sync::Arc<[StructuralTypeDeclaration]>>,
    ) -> bool {
        self.structural_types_overlay
            .matches_scalar_geometry(requested)
    }

    pub(crate) fn reserved_structural_identities(
        &self,
    ) -> Option<&crate::memory::primitives::structural_identities::ReservedStructuralIdentities>
    {
        if self.is_fixture() {
            return None;
        }
        Some(self.reserved_structural_identities.get_or_init(|| {
            crate::memory::primitives::structural_identities::ReservedStructuralIdentities::from_places(
                self.machines()
                    .values()
                    .flat_map(|machine| machine.structural_places.iter()),
            )
        }))
    }

    pub(crate) fn has_application_array_extents(&self) -> bool {
        if self.is_fixture() {
            return true;
        }
        *self.has_application_array_extents.get_or_init(|| {
            self.structural_types().values().any(|declaration| {
                matches!(
                    declaration.shape,
                    terminal_psi::StructuralTypeShape::FixedArray {
                        length: terminal_psi::ArrayExtent::Application(_),
                        ..
                    }
                )
            })
        })
    }

    pub(crate) fn compiled(&self) -> Option<&crate::instructions::vm::CompiledProgram> {
        if self.is_fixture() {
            return None;
        }
        Some(
            self.compiled
                .get_or_init(|| crate::instructions::vm::CompiledProgram::compile(self)),
        )
    }

    #[inline]
    pub(crate) fn boundary_requires_checked_non_observation(
        &self,
        declaration: &BoundaryMachineDeclaration,
    ) -> bool {
        if let Some(compiled) = self.compiled() {
            return compiled.boundary_requires_checked_non_observation(self, declaration);
        }
        declaration.requires_checked_non_observation(|id| self.structural_types().get(&id))
    }

    #[inline]
    pub(crate) fn boundary_requires_checked_result(
        &self,
        declaration: &BoundaryMachineDeclaration,
    ) -> bool {
        if let Some(compiled) = self.compiled() {
            return compiled.boundary_requires_checked_result(self, declaration);
        }
        declaration.requires_checked_result(
            &self.catalogs.types.structural_domains,
            &self.catalogs.types.scalar_qualifications.domains,
        )
    }

    #[inline]
    pub(crate) fn boundary_has_owned_non_unrestricted_param(
        &self,
        declaration: &BoundaryMachineDeclaration,
    ) -> bool {
        if let Some(compiled) = self.compiled() {
            return compiled.boundary_has_owned_non_unrestricted_param(self, declaration);
        }
        declaration.structural_parameters.iter().any(|parameter| {
            parameter.access == terminal_psi::StructuralAccess::Owned
                && parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
        })
    }

    #[inline]
    pub(crate) fn structural_type_is_claim_free(&self, structural_type: StructuralTypeId) -> bool {
        if let Some(compiled) = self.compiled() {
            return compiled.structural_type_is_claim_free(self, structural_type);
        }
        let Ok(claim_roster) = self.claim_roster() else {
            return false;
        };
        let types = self.structural_types();
        let claim_lookup = |identity| types.get(&identity);
        let prepared = terminal_semantics::owned_structure::ClaimTypes::prepared(
            &claim_lookup,
            claim_roster.as_ref(),
        );
        crate::instructions::vm::structural_type_is_claim_free(Some(&prepared), structural_type)
    }

    pub(crate) fn package_sites(
        &self,
    ) -> Result<&terminal_semantics::packages::CheckedPackageSites, TerminalInterpretError> {
        self.package_sites
            .get_or_init(|| terminal_semantics::packages::check_package_sites(&self.catalogs))
            .as_ref()
            .map_err(|_| malformed())
    }

    fn prepare_memberships(&self) -> terminal_semantics::IntrinsicMemberships {
        terminal_semantics::IntrinsicMemberships::prepare(
            self.structural_types().values(),
            self.catalogs.types.structural_domains.iter(),
        )
    }

    /// Which declared restrictions confer which whole-scalar domains,
    /// prepared once for this program. Programs that never ask, such as
    /// most compile-time invocations, never pay for it. An engine
    /// fixture edits its module after construction, so it prepares on
    /// each request.
    pub(crate) fn intrinsic_memberships(
        &self,
    ) -> std::borrow::Cow<'_, terminal_semantics::IntrinsicMemberships> {
        if self.is_fixture() {
            return std::borrow::Cow::Owned(self.prepare_memberships());
        }
        std::borrow::Cow::Borrowed(self.memberships.get_or_init(|| self.prepare_memberships()))
    }

    /// The claim roster of this program's declaration view, or why the
    /// view has none. An engine fixture prepares on each request.
    pub(crate) fn claim_roster(
        &self,
    ) -> Result<std::borrow::Cow<'_, terminal_semantics::owned_structure::ClaimRoster>, &'static str>
    {
        let prepare = || {
            terminal_semantics::owned_structure::ClaimRoster::prepare(
                self.structural_types().values(),
            )
        };
        if self.is_fixture() {
            return prepare().map(std::borrow::Cow::Owned);
        }
        self.claim_roster
            .get_or_init(prepare)
            .as_ref()
            .map(std::borrow::Cow::Borrowed)
            .map_err(|reason| *reason)
    }

    fn prepare_primitive_stores(&self) -> Vec<PreparedPrimitiveStore> {
        let mut stores = Vec::new();
        for (slot, machine) in self.catalogs.machines.iter().enumerate() {
            let Some(body) = self.machine_body_by_slot(slot) else {
                continue;
            };
            let mut push_store = |operation: &terminal_psi::Operation| {
                let terminal_psi::OperationKind::WriteOnlyPrimitiveStore {
                    destination,
                    ref path,
                    ..
                } = operation.kind
                else {
                    return;
                };
                stores.push(PreparedPrimitiveStore {
                    machine: machine.id,
                    operation: operation.id,
                    destination,
                    path: path.clone(),
                    plan: crate::storage::primitive_storage::primitive_store_plan(
                        self,
                        machine,
                        destination,
                        path,
                    ),
                });
            };
            match body {
                MachineBodyView::Blocks(blocks) => {
                    for block in blocks {
                        for operation in &block.operations {
                            push_store(operation);
                        }
                    }
                }
                MachineBodyView::Slab { slab, span } => {
                    for row in slab.ops(span) {
                        if row.op_tag()
                            == Some(
                                terminal_psi::machines::body_slab::OpTag::WriteOnlyPrimitiveStore,
                            )
                        {
                            let operation = row.decode_operation(slab);
                            push_store(&operation);
                        }
                    }
                }
            }
        }
        if !stores.is_sorted_by_key(|store| (store.machine, store.operation)) {
            stores.sort_unstable_by_key(|store| (store.machine, store.operation));
        }
        stores
    }

    /// The prepared plan for this store. A store the program does not
    /// declare in `machine`, such as an engine fixture's, is planned
    /// here instead, with the same answer.
    pub(crate) fn primitive_store_plan(
        &self,
        machine: MachineId,
        operation: &terminal_psi::Operation,
        destination: semantic_vocabulary::PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<
        std::borrow::Cow<'_, crate::storage::primitive_storage::PrimitiveStorePlan>,
        TerminalInterpretError,
    > {
        if !self.is_fixture() {
            let stores = self
                .primitive_stores
                .get_or_init(|| self.prepare_primitive_stores());
            if let Some(store) = lookup_prepared_primitive_store(stores, machine, operation.id)
                && store.destination == destination
                && store.path == path
            {
                return store
                    .plan
                    .as_ref()
                    .map(std::borrow::Cow::Borrowed)
                    .ok_or(malformed());
            }
        }
        let machine_decl = self.machine(machine)?;
        crate::storage::primitive_storage::primitive_store_plan(
            self,
            machine_decl,
            destination,
            path,
        )
        .map(std::borrow::Cow::Owned)
        .ok_or(malformed())
    }
}

impl AdmittedTerminalProgram<'_> {
    #[cfg(test)]
    pub(crate) fn fixture_module_mut(&mut self) -> &mut TerminalModule {
        self.structural_types_overlay = StructuralTypeOverlay::Base;
        self.package_sites = std::sync::Arc::new(std::sync::OnceLock::new());
        self.callable_values = std::sync::Arc::new(std::sync::OnceLock::new());
        let storage = std::sync::Arc::get_mut(&mut self.catalogs)
            .expect("fixture construction requires unshared storage");
        let ProgramStorage::Fixture(module) = storage else {
            panic!("fixture construction requires its own module");
        };
        module
    }

    pub(crate) fn resolve_entry(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
    ) -> Result<MachineId, TerminalInterpretError> {
        if installation.is_some_and(|installation| installation.code_identity != self.identity) {
            return Err(TerminalInterpretError::ProviderInstallationIdentityMismatch);
        }
        if let Some(target) = self.catalogs.scalars.folded_constants.target.as_deref() {
            let supplies = installation
                .filter(|supplies| supplies.folded_constant_target.as_deref() == Some(target))
                .ok_or(TerminalInterpretError::FoldedConstantClosure(
                    "missing or incompatible realization closure",
                ))?;
            if supplies
                .target_machines
                .as_ref()
                .map(|selected| selected.target())
                != Some(target)
            {
                return Err(TerminalInterpretError::FoldedConstantClosure(
                    "execution target differs from folded constant closure",
                ));
            }
        }
        let root = installation
            .and_then(|supplies| supplies.entry)
            .or(self.catalogs.entry)
            .ok_or(TerminalInterpretError::VerifiedEntryMachineMissing)?;
        let selected = installation.and_then(|installation| installation.target_machines.as_ref());
        let machine = psi_target_layouts::TerminalTargetContext::resolve_entry(
            selected,
            self.identity.semantic(),
            &self.catalogs,
            root,
        )
        .map_err(|error| match error {
            psi_target_layouts::TerminalEntryError::MissingMachine(_) => {
                TerminalInterpretError::VerifiedEntryMachineMissing
            }
            other @ psi_target_layouts::TerminalEntryError::TerminalIdentityMismatch
            | other @ psi_target_layouts::TerminalEntryError::NonExecutableEntry(_) => {
                TerminalInterpretError::TerminalEntry(other)
            }
        })?;
        self.machines()
            .get(&machine)
            .ok_or(TerminalInterpretError::VerifiedEntryMachineMissing)?;
        Ok(machine)
    }

    fn validate_layout_selection(
        &self,
        installation: Option<&crate::boundary::effects::TerminalRuntimeSupplies>,
    ) -> Result<(), TerminalInterpretError> {
        let layouts = installation.and_then(|supplies| supplies.target_layouts.as_ref());
        if let Some(layouts) = layouts {
            let machines = installation.and_then(|supplies| supplies.target_machines.as_ref());
            if layouts.terminal_psi() != self.identity.semantic()
                || !machines.is_some_and(|machines| {
                    machines.terminal_psi() == self.identity.semantic()
                        && machines.target() == layouts.target()
                })
            {
                return Err(TerminalInterpretError::TargetLayoutSelectionIdentityMismatch);
            }
        } else if let Some(application) = self.catalogs.layouts.target_layout_applications.first() {
            return Err(TerminalInterpretError::TargetLayoutSelectionMissing(
                application.id,
            ));
        } else if self
            .catalogs
            .access
            .access_lifecycle_plans
            .iter()
            .any(|plan| plan.target.is_some())
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "whole-value lifecycle requires admitted target geometry",
            ));
        }
        Ok(())
    }

    pub(crate) fn machines(&self) -> ProgramDeclarations<'_, terminal_psi::TerminalMachine> {
        ProgramDeclarations::new(&self.catalogs.machines)
    }

    pub(crate) fn machine(
        &self,
        machine_id: MachineId,
    ) -> Result<&terminal_psi::TerminalMachine, TerminalInterpretError> {
        self.machines().get(&machine_id).ok_or(malformed())
    }

    pub(crate) fn machine_slot(&self, machine_id: MachineId) -> Option<usize> {
        let machines = &self.catalogs.machines;
        if let Ok(slot) = usize::try_from(machine_id.get() - 1)
            && machines
                .get(slot)
                .is_some_and(|machine| machine.id == machine_id)
        {
            return Some(slot);
        }
        machines
            .binary_search_by_key(&machine_id, |machine| machine.id)
            .ok()
            .or_else(|| machines.iter().position(|machine| machine.id == machine_id))
    }

    #[inline]
    pub(crate) fn machine_body_by_slot(&self, slot: usize) -> Option<MachineBodyView<'_>> {
        machine_body_in_module(&self.catalogs, slot)
    }

    #[inline]
    pub(crate) fn machine_body(&self, machine_id: MachineId) -> Option<MachineBodyView<'_>> {
        let slot = self.machine_slot(machine_id)?;
        self.machine_body_by_slot(slot)
    }

    #[inline]
    pub(crate) fn machine_with_body(
        &self,
        machine_id: MachineId,
    ) -> Option<(&terminal_psi::TerminalMachine, MachineBodyView<'_>)> {
        let slot = self.machine_slot(machine_id)?;
        let machine = self.catalogs.machines.get(slot)?;
        let body = self.machine_body_by_slot(slot)?;
        Some((machine, body))
    }

    #[inline]
    pub(crate) fn verified_machine_with_body(
        &self,
        machine: MachineId,
    ) -> Result<(&terminal_psi::TerminalMachine, MachineBodyView<'_>), TerminalInterpretError> {
        let slot = self
            .machine_slot(machine)
            .ok_or(TerminalInterpretError::VerifiedCallTargetMissing(machine))?;
        let decl = self
            .catalogs
            .machines
            .get(slot)
            .ok_or(TerminalInterpretError::VerifiedCallTargetMissing(machine))?;
        let body = self
            .machine_body_by_slot(slot)
            .ok_or(TerminalInterpretError::VerifiedCallTargetMissing(machine))?;
        Ok((decl, body))
    }

    pub(crate) fn verified_machine(
        &self,
        machine: MachineId,
    ) -> Result<&terminal_psi::TerminalMachine, TerminalInterpretError> {
        self.machines()
            .get(&machine)
            .ok_or(TerminalInterpretError::VerifiedCallTargetMissing(machine))
    }

    pub(crate) fn verified_block_fields(
        &self,
        machine: MachineId,
        block: BlockId,
    ) -> Result<terminal_psi::machines::body_slab::BlockFields<'_>, TerminalInterpretError> {
        let (_, body) = self.verified_machine_with_body(machine)?;
        body.block_fields_by_id(block)
            .ok_or(TerminalInterpretError::VerifiedBlockMissing)
    }

    pub(crate) fn verified_boundary_machine(
        &self,
        boundary: &BoundaryMachineId,
    ) -> Result<&BoundaryMachineDeclaration, TerminalInterpretError> {
        self.boundary_machines().get(boundary).ok_or(
            TerminalInterpretError::VerifiedBoundaryMachineMissing(*boundary),
        )
    }

    #[inline]
    pub(crate) fn structural_types(&self) -> ProgramDeclarations<'_, StructuralTypeDeclaration> {
        ProgramDeclarations::new(
            self.structural_types_overlay
                .merged_slice()
                .unwrap_or(&self.catalogs.types.structural_types),
        )
    }

    pub(crate) fn access_lifecycle_plans(&self) -> &[terminal_psi::TerminalAccessLifecyclePlan] {
        self.target_layouts.as_ref().map_or(
            self.catalogs.access.access_lifecycle_plans.as_slice(),
            |layouts| layouts.resolved_lifecycles(),
        )
    }

    pub(crate) fn structural_declaration(
        &self,
        structural_type: StructuralTypeId,
    ) -> Result<&StructuralTypeDeclaration, TerminalInterpretError> {
        self.structural_types().declaration(&structural_type)
    }

    pub(crate) fn boundary_machines(&self) -> ProgramDeclarations<'_, BoundaryMachineDeclaration> {
        ProgramDeclarations::new(&self.catalogs.interfaces.boundary_machines)
    }

    pub(crate) fn has_provider(&self, boundary: &BoundaryMachineId) -> bool {
        let candidates = &self.catalogs.interfaces.provider_candidates;
        let Some(first) = candidates.first() else {
            return false;
        };
        if *boundary < first.boundary {
            return false;
        }
        if *boundary == first.boundary {
            return true;
        }
        let last_index = candidates.len() - 1;
        if last_index == 0 {
            return false;
        }
        let last = &candidates[last_index];
        if *boundary > last.boundary {
            return false;
        }
        if *boundary == last.boundary {
            return true;
        }
        if last_index <= 1 {
            return false;
        }
        if let Ok(offset) = usize::try_from(boundary.get() - first.boundary.get())
            && let Some(candidate) = candidates.get(offset)
            && candidate.boundary == *boundary
        {
            return true;
        }
        candidates[1..last_index]
            .binary_search_by_key(boundary, |candidate| candidate.boundary)
            .is_ok()
    }

    pub(crate) fn import_declaration(
        &self,
        slot: BoundaryMachineId,
    ) -> Option<&BoundaryMachineDeclaration> {
        if self.has_provider(&slot) {
            return None;
        }
        self.boundary_machines().get(&slot).filter(|declaration| {
            declaration.role == terminal_psi::BoundaryDeclarationRole::Callable
                && !interpreter_owns_boundary_execution(declaration)
        })
    }
}

#[derive(Clone)]
pub struct TerminalProgram<'artifact> {
    pub(crate) program: std::sync::Arc<AdmittedTerminalProgram<'artifact>>,
}

impl std::fmt::Debug for TerminalProgram<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TerminalProgram")
            .field("identity", &self.program.identity)
            .finish()
    }
}

pub struct TerminalProgramEntry<'program> {
    pub machine: MachineId,
    pub scalar_parameters: &'program [terminal_psi::ValueDeclaration],
    pub structural_parameters: &'program [terminal_psi::StructuralParameterDeclaration],
    access_view_inputs: &'program [terminal_psi::TerminalAccessViewInput],
    pub result: &'program terminal_psi::TerminalMachineResult,
    requires: &'program [semantic_vocabulary::Proposition],
    membership_requires: &'program [terminal_psi::RuntimeDomainMembership],
}

impl TerminalProgramEntry<'_> {
    /// Whether the entry's published `requires` clauses hold with nothing
    /// known about its arguments. A host that invokes an entry is its
    /// caller and owes every clause; a host that establishes no facts
    /// about what it passes can owe only clauses that are closed and
    /// true. `Some(true)` when every clause is, `Some(false)` when one is
    /// closed and false, and `None` when one depends on an argument.
    pub fn unconditional_precondition(&self) -> Result<Option<bool>, String> {
        self.precondition_with(&[])
    }

    /// The caller has already established these exact propositions on the
    /// supplied arguments. Other requirements still owe their normal check.
    fn precondition_with(
        &self,
        established: &[semantic_vocabulary::Proposition],
    ) -> Result<Option<bool>, String> {
        let mut integers = closed_predicates::ClosedIntegerEvaluator::default();
        let mut undecided = !self.membership_requires.is_empty();
        for clause in self.requires {
            if established.contains(clause) {
                continue;
            }
            match closed_predicates::closed_guard(clause, &mut integers)
                .map_err(|error| format!("entry precondition evaluation: {error:?}"))?
            {
                Some(true) => {}
                Some(false) => return Ok(Some(false)),
                None => undecided = true,
            }
        }
        Ok((!undecided).then_some(true))
    }

    pub fn access_view_inputs(
        &self,
    ) -> impl Iterator<Item = &terminal_psi::TerminalAccessViewInput> {
        self.access_view_inputs
            .iter()
            .filter(move |row| row.machine == self.machine)
    }
}

#[derive(Default)]
pub struct TerminalInstantiation<'input> {
    pub float_evaluation: crate::float_result_policy::FloatEvaluation,
    pub scalar_arguments: &'input [TerminalScalarValue],
    pub structural_inputs: TerminalStructuralInputs<'input>,
    pub installation: Option<&'input crate::boundary::effects::TerminalRuntimeSupplies>,
    pub account: Option<&'input EvaluationInvocationAccount>,
    pub entry_results: Option<crate::TerminalEntryResultRequest<'input>>,
    pub scalar_application: Option<TerminalScalarApplicationRequest<'input>>,
    pub scalar_admission: Option<&'input psi_scalar_applications::AdmittedScalarApplications>,
}

#[derive(Clone, Copy)]
pub struct TerminalScalarApplicationRequest<'input> {
    pub admission: &'input psi_scalar_applications::AdmittedScalarEntry<'input, 'input>,
}

pub(crate) fn interpreter_owns_boundary_execution(
    declaration: &BoundaryMachineDeclaration,
) -> bool {
    declaration.declaration.as_ref().is_some_and(|callable| {
        !matches!(
            callable.execution,
            terminal_psi::CheckedBoundaryExecution::Provider
                | terminal_psi::CheckedBoundaryExecution::NumericPrimitive
        )
    })
}
