// Stage 05 additive side-table translation cliff: lowers frozen `SyntaxTrees`
// alongside Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables (`DenseSyntaxIndex`, `ResolvedSideTable`,
// `TypedSideTable`, `PreparedSideTable`) directly into canonical Terminal Psi
// (`Elaboration`) without cloning AST trees or allocating `TypedTrees`.
//
// `lower_from_side_tables_internal` drives the cliff in order:
// 1. Validate that Stages 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 recorded no refusals (fail closed).
// 2. Plan declarations, signatures, trait-bound contracts, and theorem parameters
//    (`declarations`, `contracts`).
// 3. Lower machine bodies (`bodies`), plus a synthetic caller body when checking a
//    standalone `Item::Const` initializer.
// 4. Emit canonical Terminal Psi via `elaboration::lower_side_table_program`, then run
//    post-emission publication passes: activation metadata, disambiguated boundary
//    specializations, layout observations, opaque representation cloning (allocating
//    fresh field/case IDs), finite callable family storage, target layout realizations,
//    fixed-point termination / service-reach / synchronous-invocation propagation,
//    service declarations, numeric and hosted primitives, prepared provider contracts
//    and calling policies, and closed-reach callback applications.
// 5. Drop all frontend side-tables when `Elaboration` is returned.

// Scope boundary: this module never re-resolves names, re-typechecks source, or
// proves obligations. It translates Stage 04's closed specializations and folded
// constants into canonical Terminal Psi and leaves all semantic verification to
// Stage 06 (`06_lowered-program-to-checked-program`).

// Provenance: mirrors `source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower/lower_syntax.omg`
// and `wiki/drafts/designs/compiler_pipeline_architecture.md`. Unit tests live in the
// sibling `tests` submodule.

pub(crate) mod access;
#[path = "environment/activation.rs"]
mod activation;
#[path = "platform/authored_assembly.rs"]
mod authored_assembly;
#[path = "bodies/bodies.rs"]
mod bodies;
#[path = "environment/build_ops.rs"]
mod build_ops;
#[path = "context/context.rs"]
mod context;
#[path = "contracts/contracts.rs"]
mod contracts;
pub mod declaration_identities;
#[path = "declarations/declarations.rs"]
mod declarations;
#[path = "platform/native_services.rs"]
mod native_services;
#[path = "environment/prelude_declarations.rs"]
mod prelude_declarations;
pub use prelude_declarations::BuildPreludeDeclarations;
#[path = "platform/wasm_providers.rs"]
mod wasm_providers;
pub use native_services::complete_receiver;
pub use native_services::{
    BoundaryRequirement, BoundaryServiceFact, ClosedNativeSpecialization, DeclaredBoundaryMethod,
    LoweredRequirement, NativeServiceInput, SideTableCallingPolicySpec, attach_native_services,
    calling_policy_spec_for_trait, native_calling_policy,
};
#[path = "indexed/indexed.rs"]
mod indexed;
#[path = "structural_laws/structural_laws.rs"]
mod structural_laws;
#[path = "platform/target.rs"]
mod target;
#[path = "views/views.rs"]
mod views;
pub use target::{SideTableOpaqueRepresentationInput, SideTableTarget};
use terminal_check_tables::mathematics::MathematicalSignature;

mod orchestration;
pub(crate) use orchestration::declaration_forms::publish_machine_declarations;
pub use orchestration::declaration_forms::{
    lower_side_table_declaration_forms, lower_side_table_declaration_forms_for_sources,
};
pub use orchestration::entry_contracts::{
    attach_side_table_program_entry_contracts, build_side_table_entry_arrival_witnesses,
    populate_side_table_proof_scope,
};
pub use orchestration::provider_selections::attach_side_table_provider_selections;
#[cfg(test)]
use orchestration::{
    arrival_integer, attach_provider_contracts, attach_provider_policies, boundary_method_operands,
    core_marker_revision,
};
use orchestration::{
    boundary_boolean_identity, ensure_side_table_structural_scalar,
    lower_from_side_tables_internal, provider_contract, scalar_identity, storage_location_operand,
};

#[cfg(test)]
mod tests;

use prepared_source::side_table::{PreparedSideTable, SpecId};
use semantic_vocabulary::{IntegerType, MachineId};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypedSideTable;

use crate::{Unserved, refuse};

pub use self::bodies::{SideTableCallSite, SideTableScratchStats};
use self::context::SideTableContext;
use self::declarations::lower_declarations_and_signatures;

/// Borrowed read-only inputs for Stage 05 additive side-table lowering.
///
/// All frontend tables are dropped at the translation cliff once [`lower_from_side_tables`]
/// returns canonical Terminal Psi (`Elaboration`).
pub struct SideTableLoweringInput<'a> {
    pub syntax: &'a SyntaxTrees, // Frozen Stage 01 syntax trees; never mutated or cloned.
    pub dense_index: &'a DenseSyntaxIndex, // Dense handle-to-slot lookup shared by Stages 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“05.
    pub resolved: &'a ResolvedSideTable, // Stage 02 name, symbol, and call-route resolutions; must be refusal-free.
    pub typed: &'a TypedSideTable, // Stage 03 type pool and expression types; must be refusal-free.
    pub prepared: &'a PreparedSideTable, // Stage 04 folded constants, specializations, and fixed layouts; must be refusal-free.
    /// Optional entry specialization override; defaults to the first lowered machine (`MachineId(1)`).
    pub entry_specialization: Option<SpecId>,
}

/// Physical calling-ABI storage derived from a boundary declaration's Stage 03
/// type when no provider-synthesized `BoundaryMachineDeclaration` supplies a
/// full structural signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhysicalArrivalStorage {
    /// Direct integer/address primitive (`address`, `i32`, `i64`, `u32`, `u64`).
    Scalar(typed_trees::side_table::TypeId),
    /// Single-runtime-field transparent wrapper (e.g. `EfiImageHandle { raw: address }`)
    /// carrying a supported integer/address scalar without altering surface formatting.
    TransparentScalar(typed_trees::side_table::TypeId),
    /// Thin pointer reference (`@T` where `T` is not a slice), passed as an address word.
    ThinReference(terminal_psi::StructuralAccess),
    /// Non-scalar physical type that requires a provider-synthesized boundary ABI.
    Unsupported,
}

/// The published type spelling and its physical calling-ABI storage classification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhysicalEntryType {
    pub name: String,
    pub storage: PhysicalArrivalStorage,
}

impl PhysicalEntryType {
    pub fn scalar(name: impl Into<String>, ty: typed_trees::side_table::TypeId) -> Self {
        Self {
            name: name.into(),
            storage: PhysicalArrivalStorage::Scalar(ty),
        }
    }
}

/// Target entry-contract metadata attached to a side-table [`Elaboration`] so
/// `TerminalModule::program_entry_contract`, `TerminalModule::service_schema`,
/// and `CallingPolicyRequest` resolve the bound entry schema and target calling
/// policy without reopening `TypedTrees`.
pub struct SideTableEntryContractInput<'a> {
    pub calling_origin: Option<terminal_check_tables::program::CallingOrigin>,
    pub target_name: &'a str, // Deduplicated target profile name (e.g. `linux_x86_64`).
    pub entry_machine: Option<MachineId>, // Bound entry machine for this target, defaulting to module.entry.
    pub boundary_schema: &'a str, // Non-empty schema trait identity; empty string is rejected.
    pub entry_schema: semantic_vocabulary::ProgramEntrySchema,
    pub semantic_arrival_requirement: &'a str, // Qualified requirement name for the semantic program entry.
    pub physical_arrival_requirement: Option<&'a str>, // Optional distinct physical entry requirement when hosted ABI differs.
    pub physical_parameters: &'a [PhysicalEntryType], // Surface type names for `physical_arrival_requirement` parameters.
    pub physical_result: Option<&'a PhysicalEntryType>, // Surface type name for `physical_arrival_requirement` result, or `None` for Unit.
    pub physical_source_digest: [u8; 32], // Must be non-zero; anchors the physical entry declaration.
    pub policy_machine: Option<MachineId>, // Lowered calling-policy machine, when this target binds a custom policy.
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody, // Package or toolchain custody for proof-scope attribution.
}

impl SideTableEntryContractInput<'_> {
    /// Keep the authenticated declaration distinct from its source-facing application.
    pub fn schema_identity(&self) -> String {
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        match self.custody {
            DeclarationCustody::ToolchainContract => {
                format!("toolchain-contract::{}", self.boundary_schema)
            }
            DeclarationCustody::Package(owner) => {
                application_identity::type_identity::package_declaration_identity(
                    owner,
                    self.boundary_schema,
                )
            }
            DeclarationCustody::Toolchain
            | DeclarationCustody::UnownedUser
            | DeclarationCustody::Missing => self.boundary_schema.to_owned(),
        }
    }
}

/// Nominal declarations for Core records and layout-backed storage.
pub(crate) struct RecordDeclarationIdentity {
    pub record_id: semantic_vocabulary::StructuralTypeId, // Lowered structural type ID in `TerminalModule`.
    pub declaration: std::sync::Arc<str>,
    pub field_names: Vec<std::sync::Arc<str>>, // Authored record field names in declaration order.
    pub case_names: Vec<std::sync::Arc<str>>,  // Authored sum-case names in declaration order.
    pub case_field_names: context::CaseFieldNames, // Per-case payload field names aligned with `case_names`.
}

/// Lowered member machine of a conformance item emitted on the side-table path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableLoweredConformanceMember {
    pub conformance_symbol_id: u32, // Stage 02 symbol ID of the owning conformance item.
    pub requirement: Option<BoundaryRequirement>, // Matched boundary trait requirement, if this member fulfills one.
    pub machine_id: MachineId,                    // Entry state's lowered `MachineId`.
    pub boundary_id: Option<semantic_vocabulary::BoundaryMachineId>, // Set when planned for a specific specialized boundary instance.
}

#[derive(Clone)]
pub struct PhysicalEntry {
    pub method: BoundaryRequirement,
    pub owner: std::sync::Arc<str>,
    pub requirement: std::sync::Arc<str>,
}

pub struct PreparedProviderSelection {
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub target_name: std::sync::Arc<str>, // Target profile name when `selected` is true.
    pub schema_name: std::sync::Arc<str>, // Boundary service schema identity.
    pub schema_application: Option<std::sync::Arc<str>>, // Canonical applied service identity when parameterized.
    pub trait_symbol_id: u32, // Stage 02 symbol ID of the boundary trait.
    pub provider_name: std::sync::Arc<str>, // Display identity of the provider conformance.
    pub provider_application: Option<std::sync::Arc<str>>, // Canonical applied provider identity when parameterized.
    pub conformance_symbol_id: u32, // Stage 02 symbol ID of the provider conformance.
    pub subject_type_args: Vec<u32>, // Resolved Stage 03 TypeIds for applied generic boundary trait arguments.
    pub subject_type_arg_domains: Vec<Vec<u32>>, // Sorted domain SymbolIds constraining each subject type argument.
    pub provider_type_args: Vec<u32>, // Resolved Stage 03 TypeIds for applied generic conformance arguments.
    pub provider_type_arg_refs: Vec<syntax_trees::types::TypeReferenceHandle>, // Domain-bearing alias targets for provider type arguments.
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>, // Owning package identity, or `None` for toolchain/local items.
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody, // Custody attached to the published provider selection.
    pub selected: bool, // True for Build-selected providers; false for unselected conformances checked statically.
    pub physical_entry: Option<PhysicalEntry>,
    pub exported: bool, // True when the supplier publishes this closed provider record.
    pub methods: Vec<DeclaredBoundaryMethod>, // Declared trait methods paired against lowered conformance members.
    pub member_overrides: Vec<(std::sync::Arc<str>, u32)>, // Computed provider-constant `(method_name, target_machine_symbol)` bindings.
}

/// One boundary trait method realized by a side-table provider conformance.
pub struct SideTableProviderMethodInput<'a> {
    pub physical_entry: Option<&'a PhysicalEntry>,
    pub method_name: &'a str, // Unqualified method name on the provider conformance.
    pub requirement_owner: &'a str, // Qualified owning boundary trait identity.
    pub requirement_name: &'a str, // Qualified requirement identity (`Owner::method`).
    pub candidate_machine: MachineId, // Lowered implementation machine to verify against the boundary contract.
    pub boundary_id: Option<semantic_vocabulary::BoundaryMachineId>, // `None` when the requirement is unreachable in the current Product.
    pub parameter_types: &'a [&'a str], // Surface parameter type identities for `ServiceSurface`.
    pub result_type: Option<&'a str>,   // Surface result type identity, or `None` for Unit.
}

/// Build-selected provider binding (or unselected user conformance for static
/// contract checking when `selected == false`) attached to a side-table
/// [`Elaboration`] before Stage 06 checking so `static_contracts::publish`
/// verifies every conformance and emits canonical `provider_candidates`
/// alongside `service_schemas`, `provider_selections`, and `calling_policy_requests`.
pub struct SideTableProviderSelectionInput<'a> {
    pub calling_origin: Option<terminal_check_tables::program::CallingOrigin>,
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub target_name: &'a str, // Target profile name; required non-empty when `selected` is true.
    pub schema_name: &'a str, // Boundary schema identity; empty entries are skipped.
    pub schema_application: Option<&'a str>, // Canonical applied schema identity, if parameterized.
    pub trait_symbol_id: u32, // Stage 02 symbol ID of the boundary trait.
    pub provider_name: &'a str, // Provider conformance identity; empty entries are skipped.
    pub provider_application: Option<&'a str>, // Canonical applied provider identity, if parameterized.
    pub conformance_symbol_id: u32,            // Stage 02 symbol ID of the provider conformance.
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>, // Owning package identity, if any.
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody, // Provider declaration custody.
    pub calling_policy: Option<MachineId>, // Specialized calling-policy machine for this schema, when selected.
    pub selected: bool, // When false, only queues static conformance checks without publishing a selection.
    pub exported: bool, // Publish the checked operation record independently of a static slot.
    pub methods: &'a [SideTableProviderMethodInput<'a>], // Lowered method realizations for this conformance.
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CheckedNumericImplementation {
    requirement: u32,
    implementation: u32,
    expected: language_core::float_operations::CheckedFloatMachine,
}

/// A plan and the helper machines it invokes may come from different packages.
/// Keep their declaration origins until the proof scope has been published.
pub struct SideTableLoweredRoots {
    private_helpers: Vec<MachineId>, // Private non-conformance machines transferred to `Elaboration` during package review.
    indexed_helpers: Vec<IndexedHelper>, // Private generic/indexed helpers and conformances tracked for review coverage.
    erased_private_machines: Vec<u32>,   // Private machines erased before body emission.
    specializations: Vec<Option<MachineId>>, // Indexed by `SpecId::zero_based_index()` -> lowered `MachineId`.
    service_aliases: Vec<(
        symbol_resolved_trees::side_table::SymbolId,
        semantic_vocabulary::ServiceId,
    )>, // Duplicate toolchain marker symbols aliased to the canonical `ServiceId`.
    service_owners: Vec<Option<symbol_resolved_trees::side_table::SymbolId>>, // 0-based table aligned with 1-based `ServiceId`s; `None` for intrinsic/unresolved services.
    machines: Vec<(u32, MachineId)>, // `(symbol_id, MachineId)` for explicitly seeded extra root symbols.
    policy_machines: Vec<(
        u32,
        MachineId,
        Option<terminal_check_tables::program::CallingOrigin>,
    )>, // `(owner_trait_symbol, MachineId)` for planned calling-policy conformances.
    machine_sources: arena::IdTable<MachineId, Option<source_text::SourceId>>, // 1:1 with `MachineId`; populated whenever sources, extra roots, or policies exist.
    boundary_sources: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        source_text::SourceId,
    )>, // Source file of each lowered boundary requirement signature.
    specialized_boundary_operands: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        Vec<(semantic_vocabulary::CallingOperandKind, std::sync::Arc<str>)>,
    )>, // Concrete calling-ABI operands for specialized boundary methods.
    native_callbacks: Vec<context::LoweredNativeCallback>, // Direct native callbacks bound at specialized registrar boundary methods.
    specialized_boundary_methods: Vec<context::SpecializedBoundaryMethod>, // Lowered specialized generic boundary method instances.
}

/// A private helper with erased indexed arguments is internal to the checked
/// implementation. Review every closed instance, including those reached only
/// through calls. An unused template has no executable instance.
pub struct IndexedHelper {
    pub symbol: u32, // Stage 02 symbol ID of the helper machine or conformance item.
    pub instances: Vec<MachineId>, // All lowered `MachineId`s instantiated from this item.
    pub member_instances: Vec<(usize, MachineId)>, // `(member_index, MachineId)` for entry states of conformance members; empty for plain machines.
}

fn indexed_helpers(context: &SideTableContext<'_>) -> Vec<IndexedHelper> {
    let mut helpers = Vec::new();
    if context.sources.is_none() {
        return helpers;
    }
    let syntax = context.syntax;
    for &handle in syntax.root_item_handles() {
        match syntax.root_item(handle) {
            syntax_trees::item::Item::Machine(machine) => {
                if machine.is_public || machine.boundary || machine.bodyless {
                    continue;
                }
                let has_erased_indexed_parameter = !context.indexed.records.is_empty()
                    && matches!(
                        syntax.items.state_handles(machine.states),
                        [state] if syntax
                            .items
                            .state_parameters(syntax.items.state(*state).parameters)
                            .iter()
                            .any(|&parameter| {
                                let formal = syntax.items.state_parameter(parameter);
                                formal.relevance == language_core::BindingRelevance::Erased
                                    && indexed::family(context, formal.type_reference).is_some()
                            })
                    );
                if machine.type_parameters.is_empty() && !has_erased_indexed_parameter {
                    continue;
                }
                let Some(symbol) = context.resolved.item_symbol(context.dense_index, handle) else {
                    continue;
                };
                let instances: Vec<_> = context
                    .machine_plans
                    .iter()
                    .filter(|plan| plan.source == context::MachineSource::Item(handle))
                    .map(|plan| plan.machine_id)
                    .collect();
                // Stage 04 can register an open declaration or a compile-time-folded
                // specialization (e.g. a generic helper called only in a `const`
                // initializer) with no lowered runtime body. Only require a body when
                // the declaration is monomorphic or a closed specialization is still
                // demanded by a lowered machine or initializer callback.
                let has_demanded_closed_spec = !machine.type_parameters.is_empty()
                    && context
                        .prepared
                        .specs
                        .iter()
                        .enumerate()
                        .any(|(slot, spec)| {
                            if spec.declaration_symbol_id != symbol.raw()
                                || spec.type_args.is_empty()
                            {
                                return false;
                            }
                            let target_spec =
                                prepared_source::side_table::SpecId::from_zero_based(slot);
                            context.prepared.closed_calls.iter().any(|call| {
                                call.target
                                    == prepared_source::side_table::PreparedCallTarget::Machine {
                                        spec_id: target_spec,
                                    }
                                    && context.machine_for_spec(call.caller_spec).is_some()
                            }) || context.prepared.initializer_callbacks.iter().any(
                                |&(callee, _, callback)| {
                                    callback == target_spec
                                        && context.machine_for_spec(callee).is_some()
                                },
                            )
                        });
                if instances.is_empty()
                    && (machine.type_parameters.is_empty() || has_demanded_closed_spec)
                {
                    continue;
                }
                helpers.push(IndexedHelper {
                    symbol: symbol.raw(),
                    instances,
                    member_instances: Vec::new(),
                });
            }
            syntax_trees::item::Item::Conformance(_) => {
                let Some(symbol) = context.resolved.item_symbol(context.dense_index, handle) else {
                    continue;
                };
                let instances: Vec<_> = context
                    .machine_plans
                    .iter()
                    .filter(|plan| {
                        matches!(
                            plan.source,
                            context::MachineSource::ConformanceMember {
                                conformance_item,
                                ..
                            } | context::MachineSource::TraitDefault {
                                conformance_item,
                                ..
                            } if conformance_item == handle
                        )
                    })
                    .map(|plan| plan.machine_id)
                    .collect();
                let member_instances: Vec<_> = context
                    .machine_plans
                    .iter()
                    .filter_map(|plan| match plan.source {
                        context::MachineSource::ConformanceMember {
                            conformance_item,
                            member_index,
                        } if conformance_item == handle && plan.state_index == 0 => {
                            Some((member_index, plan.machine_id))
                        }
                        _ => None,
                    })
                    .collect();
                helpers.push(IndexedHelper {
                    symbol: symbol.raw(),
                    instances,
                    member_instances,
                });
            }
            _ => {}
        }
    }
    helpers
}

impl SideTableLoweredRoots {
    /// The implicit free machine anchors lowering diagnostics only. Review
    /// checks all declarations without installing an executable entry.
    pub fn prepare_inventory(&mut self, elaboration: &mut Elaboration) {
        elaboration.purpose = terminal_check_tables::program::PublicationPurpose::PackageReview;
        elaboration.clear_program_entry();
        elaboration.private_helpers = std::mem::take(&mut self.private_helpers);
    }

    /// A generic adapter has one entry per concrete test in the same module.
    pub fn machine_for_spec(&self, spec: SpecId) -> Option<MachineId> {
        self.specializations
            .get(spec.zero_based_index())
            .copied()
            .flatten()
    }

    pub fn service_owners(&self) -> &[Option<symbol_resolved_trees::side_table::SymbolId>] {
        &self.service_owners
    }

    pub fn service_for_symbol(
        &self,
        owner: symbol_resolved_trees::side_table::SymbolId,
    ) -> Option<semantic_vocabulary::ServiceId> {
        if let Some((_, id)) = self
            .service_aliases
            .iter()
            .find(|(alias, _)| *alias == owner)
        {
            return Some(*id);
        }
        let index = self
            .service_owners
            .iter()
            .position(|candidate| *candidate == Some(owner))?;
        semantic_vocabulary::ServiceId::new(index as u64 + 1)
    }

    pub(super) fn specialized_boundary_operands(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&[(semantic_vocabulary::CallingOperandKind, std::sync::Arc<str>)]> {
        self.specialized_boundary_operands
            .iter()
            .find_map(|(id, operands)| (*id == boundary).then_some(operands.as_slice()))
    }

    pub(super) fn native_callbacks(&self) -> &[context::LoweredNativeCallback] {
        &self.native_callbacks
    }

    pub(super) fn native_callbacks_for_registrar(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Vec<&context::LoweredNativeCallback> {
        self.native_callbacks
            .iter()
            .filter(|callback| callback.registrar_boundary == boundary)
            .collect()
    }

    pub fn into_review_bindings(
        self,
    ) -> (
        Vec<(u32, MachineId)>,
        Vec<IndexedHelper>,
        Vec<u32>,
        Vec<Option<u32>>,
    ) {
        let service_owners = self
            .service_owners
            .into_iter()
            .map(|owner| owner.map(|symbol| symbol.raw()))
            .collect();
        (
            self.machines,
            self.indexed_helpers,
            self.erased_private_machines,
            service_owners,
        )
    }

    pub fn machine_for_symbol(&self, symbol: u32) -> Option<MachineId> {
        let mut targets = self
            .machines
            .iter()
            .filter_map(|&(candidate, machine)| (candidate == symbol).then_some(machine));
        let selected = targets.next()?;
        targets.all(|other| other == selected).then_some(selected)
    }

    fn application_ordinal(
        &self,
        requirement: BoundaryRequirement,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<usize> {
        let index = self
            .specialized_boundary_methods
            .iter()
            .position(|row| row.boundary_id == boundary)?;
        self.specialized_boundary_methods[..index]
            .iter()
            .any(|row| row.requirement == requirement)
            .then_some(index + 1)
    }

    pub fn policy_machine_for_trait(&self, owner_trait_symbol: u32) -> Option<MachineId> {
        self.policy_machines
            .iter()
            .find_map(|&(owner, machine, _)| (owner == owner_trait_symbol).then_some(machine))
    }

    pub fn boundary_source(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<source_text::SourceId> {
        self.boundary_sources
            .iter()
            .find_map(|&(id, source)| (id == boundary).then_some(source))
    }
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) alongside explicitly seeded extra root
/// symbols and Build-selected provider conformances. Resolve the selected
/// methods before storage planning and retain the lowered requirements for native services.
/// Keep the proof signature with its elaboration until Stage 06 judges the compilation.
pub fn lower_from_side_tables_with_extra_roots_and_conformances(
    input: SideTableLoweringInput<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    target: SideTableTarget<'_>,
) -> Checked<(
    Elaboration,
    MathematicalSignature,
    SideTableLoweredRoots,
    Vec<LoweredRequirement>,
)> {
    let (elaboration, mathematics, extra_roots, requirements, _) =
        lower_from_side_tables_with_extra_roots_conformances_and_calls(
            input,
            sources,
            extra_root_symbols,
            provider_conformance_symbols,
            calling_policy_specs,
            prepared_provider_selections,
            &[],
            target,
        )?;
    Ok((elaboration, mathematics, extra_roots, requirements))
}

pub fn lower_from_side_tables_with_extra_roots_conformances_and_calls(
    input: SideTableLoweringInput<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    closed_native_specializations: &[ClosedNativeSpecialization],
    target: SideTableTarget<'_>,
) -> Checked<(
    Elaboration,
    MathematicalSignature,
    SideTableLoweredRoots,
    Vec<LoweredRequirement>,
    Vec<SideTableCallSite>,
)> {
    let mut mathematics = MathematicalSignature::default();
    let has_user_build_source = sources.files().any(|file| {
        file.origin == source_admission::SourceOrigin::User
            && input.resolved.build_sources.contains(&file.source_id)
    });
    let scope = if !has_user_build_source {
        EntryScope::PrimaryFile
    } else {
        input.entry_scope()
    };
    let (elaboration, calls, _, extra_roots, requirements) = lower_from_side_tables_internal(
        input,
        Some(sources),
        target,
        extra_root_symbols,
        provider_conformance_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        closed_native_specializations,
        terminal_codec::TerminalPublication::Portable,
        Some(&mut mathematics),
        scope,
        BuildPreludeLoweringReuse::default(),
    )?;
    Ok((elaboration, mathematics, extra_roots, requirements, calls))
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]).
pub fn lower_from_side_tables(input: SideTableLoweringInput<'_>) -> Checked<Elaboration> {
    let (elaboration, _) = lower_from_side_tables_with_calls(input)?;
    Ok(elaboration)
}

/// Lowers a single compile-time entry specialization rooted strictly at
/// `input.entry_specialization` without seeding uncalled peer machines in the
/// primary source file.
pub fn lower_from_side_tables_entry_only_with_providers(
    input: SideTableLoweringInput<'_>,
    provider_conformance_symbols: &[(u32, bool)],
    prepared_provider_selections: &[PreparedProviderSelection],
) -> Checked<Elaboration> {
    lower_invocation_with_providers(
        input,
        EntryScope::Specialization,
        &[],
        provider_conformance_symbols,
        prepared_provider_selections,
    )
}

/// Check the initializer as a caller. Entering the helper directly would
/// assume its preconditions instead of proving them for the authored arguments.
pub fn lower_from_side_tables_initializer_with_providers(
    input: SideTableLoweringInput<'_>,
    item: syntax_trees::item::ItemHandle,
    provider_conformance_symbols: &[(u32, bool)],
    prepared_provider_selections: &[PreparedProviderSelection],
) -> Checked<Elaboration> {
    let entry = MachineId::new(1).expect("entry machine id");
    let symbol = input
        .resolved
        .item_symbol(input.dense_index, item)
        .ok_or_else(|| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Machine("missing constant symbol"),
            )
        })?;
    let mut roots = Vec::new();
    for target in input.prepared.initializer_callees(symbol.raw()) {
        let declaration = input.prepared.specialization(target).ok_or_else(|| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Machine("missing initializer specialization"),
            )
        })?;
        roots.push(declaration.declaration_symbol_id);
    }
    // Even a call-free aggregate may have obligations (for example a
    // domain introduction). Root only its declaration, never an unrelated main.
    if roots.is_empty() {
        roots.push(symbol.raw());
    }
    lower_invocation_with_providers(
        input,
        EntryScope::Initializer(item),
        &roots,
        provider_conformance_symbols,
        prepared_provider_selections,
    )
}

enum EntryScope {
    PrimaryFile,
    Specialization,
    Initializer(syntax_trees::item::ItemHandle),
}

fn lower_invocation_with_providers(
    input: SideTableLoweringInput<'_>,
    scope: EntryScope,
    roots: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    prepared_provider_selections: &[PreparedProviderSelection],
) -> Checked<Elaboration> {
    let (elaboration, ..) = lower_from_side_tables_internal(
        input,
        None,
        SideTableTarget::default(),
        roots,
        provider_conformance_symbols,
        &[],
        prepared_provider_selections,
        &[],
        terminal_codec::TerminalPublication::Portable,
        None,
        scope,
        BuildPreludeLoweringReuse::default(),
    )?;
    Ok(elaboration)
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) for an explicit [`terminal_codec::TerminalPublication`]
/// mode (e.g. [`terminal_codec::TerminalPublication::Invocation`] for Build stages).
pub fn lower_from_side_tables_with_publication(
    input: SideTableLoweringInput<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Checked<Elaboration> {
    let (elaboration, _, _) =
        lower_from_side_tables_with_metrics_and_publication(input, publication)?;
    Ok(elaboration)
}

/// Optional Stage 05 Build-prelude reuse handles supplied by activations that
/// share one immutable `BuildPrelude`.
#[derive(Clone, Copy, Default)]
pub struct BuildPreludeLoweringReuse<'a> {
    pub declarations: Option<&'a BuildPreludeDeclarations>,
    pub finished_storage:
        Option<&'a crate::elaboration::prelude_storage::FinishedPreludeStorageLedger>,
}

pub fn lower_from_side_tables_with_providers_publication_calls_and_prelude(
    input: SideTableLoweringInput<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    publication: terminal_codec::TerminalPublication,
    prelude_reuse: BuildPreludeLoweringReuse<'_>,
) -> Checked<(Elaboration, Vec<SideTableCallSite>)> {
    let scope = input.entry_scope();
    let (elaboration, calls, ..) = lower_from_side_tables_internal(
        input,
        Some(sources),
        SideTableTarget::default(),
        &[],
        provider_conformance_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        &[],
        publication,
        None,
        scope,
        prelude_reuse,
    )?;
    Ok((elaboration, calls))
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) alongside extracted source call-site metadata
/// `(machine, path, span)` for downstream Stage 07 dependency reach publication.
pub fn lower_from_side_tables_with_calls(
    input: SideTableLoweringInput<'_>,
) -> Checked<(Elaboration, Vec<SideTableCallSite>)> {
    let (elaboration, calls, _) = lower_from_side_tables_with_metrics(input)?;
    Ok((elaboration, calls))
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]), returning extracted call-site metadata and
/// Stage 05 reset-and-reuse scratch buffer watermarks.
pub fn lower_from_side_tables_with_metrics(
    input: SideTableLoweringInput<'_>,
) -> Checked<(Elaboration, Vec<SideTableCallSite>, SideTableScratchStats)> {
    lower_from_side_tables_with_metrics_and_publication(
        input,
        terminal_codec::TerminalPublication::Portable,
    )
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) with an explicit publication mode, returning
/// extracted call-site metadata and Stage 05 scratch buffer watermarks.
fn lower_from_side_tables_with_metrics_and_publication(
    input: SideTableLoweringInput<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Checked<(Elaboration, Vec<SideTableCallSite>, SideTableScratchStats)> {
    let scope = input.entry_scope();
    let (elaboration, calls, stats, ..) = lower_from_side_tables_internal(
        input,
        None,
        SideTableTarget::default(),
        &[],
        &[],
        &[],
        &[],
        &[],
        publication,
        None,
        scope,
        BuildPreludeLoweringReuse::default(),
    )?;
    Ok((elaboration, calls, stats))
}

/// Lower a compilation with its proof-only declarations. A bare module cannot
/// carry the induction and constructor laws that Stage 06 must judge.
pub fn lower_with_mathematics(
    input: SideTableLoweringInput<'_>,
) -> Checked<(Elaboration, MathematicalSignature)> {
    let scope = input.entry_scope();
    lower_with_scoped_mathematics(input, None, scope)
}

pub fn lower_with_mathematics_and_sources(
    input: SideTableLoweringInput<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
) -> Checked<(Elaboration, MathematicalSignature)> {
    lower_with_scoped_mathematics(input, sources, EntryScope::PrimaryFile)
}

impl SideTableLoweringInput<'_> {
    fn entry_scope(&self) -> EntryScope {
        if self.entry_specialization.is_some() {
            EntryScope::Specialization
        } else {
            EntryScope::PrimaryFile
        }
    }
}

fn lower_with_scoped_mathematics(
    input: SideTableLoweringInput<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    scope: EntryScope,
) -> Checked<(Elaboration, MathematicalSignature)> {
    let mut mathematics = MathematicalSignature::default();
    let (elaboration, ..) = lower_from_side_tables_internal(
        input,
        sources,
        SideTableTarget::default(),
        &[],
        &[],
        &[],
        &[],
        &[],
        terminal_codec::TerminalPublication::Portable,
        Some(&mut mathematics),
        scope,
        BuildPreludeLoweringReuse::default(),
    )?;
    Ok((elaboration, mathematics))
}

/// The storage proof needs the original declaration of each machine before
/// it can authorize decomposition of a record with a selected cleanup.
pub(crate) struct PlannedDeclaration<'source> {
    member_path: Option<std::sync::Arc<str>>,
    machine: MachineId, // Lowered `MachineId` that this declaration row describes.
    pub(crate) origin: Option<crate::SourceOrigin>, // Authored span of the machine name; `None` for synthetic initializer wrappers.
    pub(crate) name: &'source str, // Machine (or constant) name from `SyntaxTrees`.
    state: &'source str,           // Active state name, or `"entry"` / `"initializer"` fallback.
    nominal: Option<declarations::NominalSource>, // Package-qualified nominal path when `SourceMap` is available.
    scalar: Option<crate::declare::BoundaryDeclarationSource>, // Present only for closed, single-state, effect-free scalar bodies.
}

impl PlannedDeclaration<'_> {
    fn declaration_path(&self) -> String {
        self.member_path
            .as_deref()
            .map(str::to_owned)
            .unwrap_or_else(|| format!("side_table::{}#{}", self.name, self.machine.get()))
    }

    pub(crate) fn require_service_envelope(&mut self) {
        self.scalar = None;
    }

    pub(crate) fn machine_id(&self) -> MachineId {
        self.machine
    }

    pub(crate) fn is_core_synchronization(&self) -> bool {
        self.nominal
            .as_ref()
            .is_some_and(declarations::NominalSource::is_core_synchronization)
    }
    /// Grant routes and the published machine must name the same declaration.
    pub(crate) fn identities(
        &self,
        identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    ) -> (
        terminal_psi::TerminalIdentityIndex,
        terminal_psi::TerminalIdentityIndex,
    ) {
        if let Some(source) = &self.scalar {
            return (
                identities.intern(source.semantic_identity()),
                identities.intern(&source.callable),
            );
        }
        let path = self.declaration_path();
        (
            identities.intern(&path),
            identities.intern(&format!("machine {path}")),
        )
    }

    /// Canonical `(owner, entry, semantic, callable)` strings and interned
    /// `(owner_id, callable_id)` for access-policy caller binding.
    pub(crate) fn caller_identities(
        &self,
        identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    ) -> Option<(
        String,
        String,
        String,
        String,
        terminal_psi::TerminalIdentityIndex,
        terminal_psi::TerminalIdentityIndex,
    )> {
        if let Some(source) = &self.scalar {
            let owner_str = source.machine_identity().to_owned();
            let entry_str = source.state.as_ref().to_owned();
            let semantic_str = source.semantic_identity().to_owned();
            let callable_str = source.callable.as_ref().to_owned();
            let owner_id = identities.intern(&owner_str);
            let callable_id = identities.intern(&callable_str);
            return Some((
                owner_str,
                entry_str,
                semantic_str,
                callable_str,
                owner_id,
                callable_id,
            ));
        }
        let nominal = self.nominal.as_ref()?;
        let owner_str = nominal.identity(None);
        let entry_str = nominal.identity(Some(self.state));
        let path = self.declaration_path();
        let callable_str = format!("machine {path}");
        let owner_id = identities.intern(&owner_str);
        let callable_id = identities.intern(&callable_str);
        Some((
            owner_str,
            entry_str,
            path,
            callable_str,
            owner_id,
            callable_id,
        ))
    }
}

// Resolve authored binder ordinals once, before storage inference commits the
// declaration. The selected contracts themselves are available only afterwards.
struct CallbackPlan {
    owner: context::LoweredMachinePlan,
    // One slot per parameter. Type arguments have no selected machine.
    parameters: Vec<Option<MachineId>>,
}
