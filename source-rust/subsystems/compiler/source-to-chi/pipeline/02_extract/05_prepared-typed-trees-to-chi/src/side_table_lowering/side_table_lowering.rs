// Stage 05 (`source-to-chi`) additive side-table extraction: extracts frozen
// `SyntaxTrees` alongside Stage 02–04 additive side-tables (`DenseSyntaxIndex`,
// `ResolvedSideTable`, `TypedSideTable`, `PreparedSideTable`) into frontend-free
// internal Chi handoff structures (`chi_internal::handoff::ExtractedSideTableBodies`
// and `ExtractedDeclarationFormProgram`) consumed by `chi-to-lowered-program`.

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
#[path = "indexed/indexed.rs"]
mod indexed;
#[path = "platform/native_services.rs"]
mod native_services;
#[path = "environment/prelude_declarations.rs"]
mod prelude_declarations;
#[path = "structural_laws/structural_laws.rs"]
mod structural_laws;
#[path = "platform/target.rs"]
mod target;
#[path = "views/views.rs"]
mod views;
#[path = "platform/wasm_providers.rs"]
mod wasm_providers;

mod orchestration;

#[cfg(test)]
mod test_inputs;
#[cfg(test)]
mod tests;

pub use self::bodies::{SideTableCallSite, SideTableScratchStats};
pub use chi_internal::handoff::{
    BoundaryRequirementKey, BoundaryServiceFact, DeclaredBoundaryMethod, ExtractedDeclarationForm,
    ExtractedDeclarationFormProgram, ExtractedProviderSelection, ExtractedSideTableBodies,
    IndexedHelper, LoweredRequirement, NativeServiceAttachInput, NativeServicePolicyAttach,
    PhysicalArrivalScalar, PhysicalArrivalStorage, PhysicalEntry, PhysicalEntryType,
    SideTableEntryContractInput, SideTableLoweredConformanceMember, SideTableLoweredRoots,
    SourceFileMeta, SourceFileOriginKind, SourceOriginMap, complete_receiver,
};
pub(crate) use chi_internal::handoff::{
    CallbackPlan, CheckedNumericImplementation, PlannedDeclaration, RecordDeclarationIdentity,
};
pub use native_services::{
    BoundaryRequirement, ClosedNativeSpecialization, DeclaredBoundaryMethodExt, NativeServiceInput,
    SideTableCallingPolicySpec, boundary_service_fact_from_trait, calling_policy_spec_for_trait,
    native_calling_policy,
};
pub use orchestration::declaration_forms::{
    extract_side_table_declaration_forms, extract_side_table_declaration_forms_for_sources,
};
pub use prelude_declarations::{BuildPreludeDeclarations, PendingTailPlanRecord};
pub use target::{SideTableOpaqueRepresentationInput, SideTableTarget};

use orchestration::{
    boundary_boolean_identity, extract_side_table_bodies_internal, storage_location_operand,
};
use prepared_source::side_table::{PreparedSideTable, SpecId};
use semantic_vocabulary::{IntegerType, MachineId};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::Checked;
use terminal_check_tables::mathematics::MathematicalSignature;
use typed_trees::side_table::TypedSideTable;

use crate::Unserved;

use self::context::SideTableContext;
use self::declarations::{DeclarationLoweringOptions, lower_declarations_and_signatures};

/// Builds a frontend-free [`SourceOriginMap`] from a [`SourceMap`] so
/// `chi-to-lowered-program` never borrows frontend source tables.
pub fn build_source_origin_map(
    sources: &source_symbol_table::source_inputs::SourceMap,
) -> SourceOriginMap {
    let entries = sources.files().map(|file| {
        let origin = match file.origin {
            source_admission::SourceOrigin::ToolchainContract => {
                SourceFileOriginKind::ToolchainContract
            }
            source_admission::SourceOrigin::Toolchain => SourceFileOriginKind::Toolchain,
            source_admission::SourceOrigin::ToolchainLibrary => {
                SourceFileOriginKind::ToolchainLibrary
            }
            source_admission::SourceOrigin::User => SourceFileOriginKind::User,
        };
        let logical_filename = file
            .logical_filename()
            .ok()
            .map(|name| std::sync::Arc::from(name.as_str()));
        let file_name = file
            .path
            .file_name()
            .map(|name| std::sync::Arc::from(name.to_string_lossy().as_ref()));
        (
            file.source_id,
            SourceFileMeta {
                origin,
                package_identity: file.package_identity,
                logical_filename,
                file_name,
            },
        )
    });
    SourceOriginMap::from_entries(entries)
}

/// Borrowed read-only inputs for Stage 05 additive side-table extraction.
#[derive(Clone, Copy)]
pub struct SideTableLoweringInput<'a> {
    pub syntax: &'a SyntaxTrees,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
    pub prepared: &'a PreparedSideTable,
    /// Optional entry specialization override; defaults to the first lowered machine (`MachineId(1)`).
    pub entry_specialization: Option<SpecId>,
}

/// Frontend-bearing provider selection prepared by the driver before Stage 05 extraction.
pub struct PreparedProviderSelection {
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub target_name: std::sync::Arc<str>,
    pub schema_name: std::sync::Arc<str>,
    pub schema_application: Option<std::sync::Arc<str>>,
    pub trait_symbol_id: u32,
    pub provider_name: std::sync::Arc<str>,
    pub provider_application: Option<std::sync::Arc<str>>,
    pub conformance_symbol_id: u32,
    pub subject_type_args: Vec<u32>,
    pub subject_type_arg_domains: Vec<Vec<u32>>,
    pub provider_type_args: Vec<u32>,
    pub provider_type_arg_refs: Vec<syntax_trees::types::TypeReferenceHandle>,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    pub selected: bool,
    pub physical_entry: Option<PhysicalEntry>,
    pub exported: bool,
    pub methods: Vec<DeclaredBoundaryMethod>,
    pub member_overrides: Vec<(std::sync::Arc<str>, u32)>,
}

impl PreparedProviderSelection {
    /// Drops frontend-only syntax handles and produces the frontend-free handoff
    /// record consumed by `chi-to-lowered-program`.
    pub fn to_extracted(&self) -> ExtractedProviderSelection {
        ExtractedProviderSelection {
            composition_mode: self.composition_mode,
            target_name: self.target_name.clone(),
            schema_name: self.schema_name.clone(),
            schema_application: self.schema_application.clone(),
            trait_symbol_id: self.trait_symbol_id,
            provider_name: self.provider_name.clone(),
            provider_application: self.provider_application.clone(),
            conformance_symbol_id: self.conformance_symbol_id,
            subject_type_args: self.subject_type_args.clone(),
            subject_type_arg_domains: self.subject_type_arg_domains.clone(),
            package: self.package,
            custody: self.custody,
            selected: self.selected,
            physical_entry: self.physical_entry.clone(),
            exported: self.exported,
            methods: self.methods.clone(),
        }
    }
}

/// Which root entry scope Stage 05 extracts from.
#[derive(Clone, Copy, Default)]
pub enum SideTableEntryScope {
    #[default]
    Auto,
    PrimaryFile,
    ProductOrPrimaryFile,
    StdlibInventory,
    Specialization,
    Initializer(syntax_trees::item::ItemHandle),
}

/// Optional configuration for [`extract_side_table_bodies`] and
/// [`extract_side_table_bodies_with_tail_plan`].
#[derive(Default)]
pub struct SideTableExtractRequest<'a> {
    pub sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
    pub target: SideTableTarget<'a>,
    pub entry_scope: SideTableEntryScope,
    pub extra_root_symbols: &'a [u32],
    pub provider_conformance_symbols: &'a [(u32, bool)],
    pub calling_policy_specs: &'a [SideTableCallingPolicySpec],
    pub prepared_provider_selections: &'a [PreparedProviderSelection],
    pub closed_native_specializations: &'a [ClosedNativeSpecialization],
    /// Product subject membership by source ID. Standalone checks own their user sources.
    pub mathematical_subject_sources: Option<&'a [bool]>,
    pub selected_mathematical_exports:
        &'a [terminal_check_tables::mathematics::MathematicalExportSelection],
    pub publication: terminal_codec::TerminalPublication,
    pub collect_mathematics: bool,
    pub allow_external_chi_boundaries: bool,
    pub prelude_declarations: Option<&'a BuildPreludeDeclarations>,
}

pub(in crate::side_table_lowering) fn scalar_identity(
    value_type: crate::body::ValueType,
) -> Option<std::sync::Arc<str>> {
    let crate::body::ValueType::Scalar(scalar, _) = value_type else {
        return None;
    };
    terminal_semantics::calls::owned_activation::scalar_identity(scalar).map(std::sync::Arc::from)
}

enum EntryScope {
    StdlibInventory,
    PrimaryFile,
    Specialization,
    Initializer(syntax_trees::item::ItemHandle),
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

/// Stage 05 (`source-to-chi`): extracts machine bodies, signatures, and
/// pre-extracted metadata from frozen syntax and Stages 02–04 side-tables into
/// a frontend-borrow-free [`ExtractedSideTableBodies`] handoff alongside any
/// pending Build-prelude tail plan record.
pub fn extract_side_table_bodies_with_tail_plan(
    input: SideTableLoweringInput<'_>,
    request: &SideTableExtractRequest<'_>,
) -> Checked<(ExtractedSideTableBodies, Option<PendingTailPlanRecord>)> {
    let SideTableExtractRequest {
        sources,
        target,
        entry_scope,
        extra_root_symbols,
        provider_conformance_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        closed_native_specializations,
        mathematical_subject_sources,
        selected_mathematical_exports,
        publication,
        collect_mathematics,
        allow_external_chi_boundaries,
        prelude_declarations,
    } = request;
    let sources = *sources;
    let target = *target;
    let entry_scope = *entry_scope;
    let extra_root_symbols = *extra_root_symbols;
    let provider_conformance_symbols = *provider_conformance_symbols;
    let calling_policy_specs = *calling_policy_specs;
    let prepared_provider_selections = *prepared_provider_selections;
    let closed_native_specializations = *closed_native_specializations;
    let selected_mathematical_exports = *selected_mathematical_exports;
    let publication = *publication;
    let collect_mathematics = *collect_mathematics;
    let prelude_declarations = *prelude_declarations;

    let mut owned_initializer_roots: Vec<u32> = Vec::new();
    let (scope, roots): (EntryScope, &[u32]) = match entry_scope {
        SideTableEntryScope::Auto => (input.entry_scope(), extra_root_symbols),
        SideTableEntryScope::StdlibInventory => (EntryScope::StdlibInventory, extra_root_symbols),
        SideTableEntryScope::PrimaryFile => (EntryScope::PrimaryFile, extra_root_symbols),
        SideTableEntryScope::ProductOrPrimaryFile => {
            let has_user_build_source = sources.is_some_and(|map| {
                map.files().any(|file| {
                    file.origin == source_admission::SourceOrigin::User
                        && input.resolved.build_sources.contains(&file.source_id)
                })
            });
            let resolved_scope = if !has_user_build_source {
                EntryScope::PrimaryFile
            } else {
                input.entry_scope()
            };
            (resolved_scope, extra_root_symbols)
        }
        SideTableEntryScope::Specialization => (EntryScope::Specialization, extra_root_symbols),
        SideTableEntryScope::Initializer(item) => {
            let entry = MachineId::new(1).expect("entry machine id");
            let symbol = input
                .resolved
                .item_symbol(input.dense_index, item)
                .ok_or_else(|| Unserved::Machine("missing constant symbol").at_machine(entry))?;
            owned_initializer_roots.extend_from_slice(extra_root_symbols);
            let mut found_callee = false;
            for target_spec in input.prepared.initializer_callees(symbol.raw()) {
                let declaration = input.prepared.specialization(target_spec).ok_or_else(|| {
                    Unserved::Machine("missing initializer specialization").at_machine(entry)
                })?;
                owned_initializer_roots.push(declaration.declaration_symbol_id);
                found_callee = true;
            }
            if !found_callee {
                owned_initializer_roots.push(symbol.raw());
            }
            (EntryScope::Initializer(item), &owned_initializer_roots)
        }
    };

    extract_side_table_bodies_internal(
        input,
        orchestration::SideTableLoweringContext {
            sources,
            target,
            publication,
            scope,
            allow_external_chi_boundaries: *allow_external_chi_boundaries,
            prelude_declarations,
        },
        orchestration::SideTableRootSelections {
            extra_root_symbols: roots,
            provider_conformance_symbols,
            calling_policy_specs,
            prepared_provider_selections,
            closed_native_specializations,
            mathematical_subject_sources: *mathematical_subject_sources,
            selected_mathematical_exports,
        },
        collect_mathematics,
    )
}

/// Convenience entry point when the caller does not record Build-prelude tail plans.
pub fn extract_side_table_bodies(
    input: SideTableLoweringInput<'_>,
    request: &SideTableExtractRequest<'_>,
) -> Checked<ExtractedSideTableBodies> {
    extract_side_table_bodies_with_tail_plan(input, request).map(|(extracted, _)| extracted)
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
            syntax_trees::item::Item::Const(_)
            | syntax_trees::item::Item::Data(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Package(_)
            | syntax_trees::item::Item::Use(_)
            | syntax_trees::item::Item::Trait(_)
            | syntax_trees::item::Item::TypeAlias(_) => {}
        }
    }
    helpers
}

#[cfg(test)]
use orchestration::{boundary_method_operands, core_marker_revision};
#[cfg(test)]
pub(crate) use test_helpers::*;

#[cfg(test)]
mod test_helpers {
    use super::*;
    pub(crate) use crate::Elaboration;
    pub(crate) use chi_internal::handoff::{
        LoweredSideTableBodies, SideTableLoweredOutput, SideTableProviderMethodInput,
        SideTableProviderSelectionInput,
    };
    pub(crate) use chi_to_lowered_program::{
        FinishedPreludeStorageLedger, SideTableFinishExtractedOptions, SideTableFinishRequest,
        arrival_integer, attach_provider_contracts, attach_provider_policies,
        attach_side_table_program_entry_contracts, attach_side_table_provider_selections,
        finish_lowered_side_table_compilation,
    };

    #[derive(Clone, Copy, Default)]
    pub struct BuildPreludeLoweringReuse<'a> {
        pub declarations: Option<&'a BuildPreludeDeclarations>,
        pub finished_storage: Option<&'a FinishedPreludeStorageLedger>,
    }

    #[derive(Default)]
    pub struct SideTableLoweringRequest<'a> {
        pub sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
        pub target: SideTableTarget<'a>,
        pub entry_scope: SideTableEntryScope,
        pub extra_root_symbols: &'a [u32],
        pub provider_conformance_symbols: &'a [(u32, bool)],
        pub calling_policy_specs: &'a [SideTableCallingPolicySpec],
        pub prepared_provider_selections: &'a [PreparedProviderSelection],
        pub closed_native_specializations: &'a [ClosedNativeSpecialization],
        pub selected_mathematical_exports:
            &'a [terminal_check_tables::mathematics::MathematicalExportSelection],
        pub publication: terminal_codec::TerminalPublication,
        pub collect_mathematics: bool,
        pub prelude_reuse: BuildPreludeLoweringReuse<'a>,
    }

    pub fn lower_side_table_bodies(
        input: SideTableLoweringInput<'_>,
        request: SideTableLoweringRequest<'_>,
    ) -> Checked<LoweredSideTableBodies> {
        let origin_map = request.sources.map(build_source_origin_map);
        let extract_req = SideTableExtractRequest {
            sources: request.sources,
            target: request.target,
            entry_scope: request.entry_scope,
            extra_root_symbols: request.extra_root_symbols,
            provider_conformance_symbols: request.provider_conformance_symbols,
            calling_policy_specs: request.calling_policy_specs,
            prepared_provider_selections: request.prepared_provider_selections,
            closed_native_specializations: request.closed_native_specializations,
            mathematical_subject_sources: None,
            selected_mathematical_exports: request.selected_mathematical_exports,
            publication: request.publication,
            collect_mathematics: request.collect_mathematics,
            allow_external_chi_boundaries: false,
            prelude_declarations: request.prelude_reuse.declarations,
        };
        let extracted = extract_side_table_bodies(input, &extract_req)?;
        chi_to_lowered_program::finish_extracted_side_table_bodies(
            extracted,
            SideTableFinishExtractedOptions {
                sources: origin_map.as_ref(),
                prelude_ledger: request.prelude_reuse.finished_storage,
            },
        )
    }

    pub fn finish_extracted_side_table_bodies(
        extracted: ExtractedSideTableBodies,
        request: &SideTableExtractRequest<'_>,
    ) -> Checked<LoweredSideTableBodies> {
        let origin_map = request.sources.map(build_source_origin_map);
        chi_to_lowered_program::finish_extracted_side_table_bodies(
            extracted,
            SideTableFinishExtractedOptions {
                sources: origin_map.as_ref(),
                prelude_ledger: None,
            },
        )
    }

    pub fn lower_side_table_compilation(
        input: SideTableLoweringInput<'_>,
        request: SideTableLoweringRequest<'_>,
    ) -> Checked<SideTableLoweredOutput> {
        let origin_map = request.sources.map(build_source_origin_map);
        let extract_req = SideTableExtractRequest {
            sources: request.sources,
            target: request.target,
            entry_scope: request.entry_scope,
            extra_root_symbols: request.extra_root_symbols,
            provider_conformance_symbols: request.provider_conformance_symbols,
            calling_policy_specs: request.calling_policy_specs,
            prepared_provider_selections: request.prepared_provider_selections,
            closed_native_specializations: request.closed_native_specializations,
            mathematical_subject_sources: None,
            selected_mathematical_exports: request.selected_mathematical_exports,
            publication: request.publication,
            collect_mathematics: request.collect_mathematics,
            allow_external_chi_boundaries: false,
            prelude_declarations: request.prelude_reuse.declarations,
        };
        let (extracted, pending) = extract_side_table_bodies_with_tail_plan(input, &extract_req)?;
        let bodies = chi_to_lowered_program::finish_extracted_side_table_bodies(
            extracted,
            SideTableFinishExtractedOptions {
                sources: origin_map.as_ref(),
                prelude_ledger: request.prelude_reuse.finished_storage,
            },
        )?;
        let mut output = chi_to_lowered_program::finish_lowered_side_table_compilation(
            bodies,
            SideTableFinishRequest {
                sources: origin_map.as_ref(),
                prelude_ledger: request.prelude_reuse.finished_storage,
            },
        )?;
        if let (Some(decls), Some(pending), Some(captured)) = (
            request.prelude_reuse.declarations,
            pending,
            output.captured_frozen_tail.take(),
        ) {
            decls.record_tail_plan(pending, captured);
        }
        Ok(output)
    }

    pub fn test_attach_native_services(
        elaboration: crate::Elaboration,
        lowered: &[LoweredRequirement],
        surfaces: &[NativeServiceInput<'_>],
        roots: &SideTableLoweredRoots,
        sources: &source_symbol_table::source_inputs::SourceMap,
    ) -> Result<crate::Elaboration, &'static str> {
        let origin_map = build_source_origin_map(sources);
        let attach: Vec<_> = surfaces
            .iter()
            .map(|input| input.to_attach_input(sources))
            .collect();
        chi_to_lowered_program::attach_native_services(
            elaboration,
            lowered,
            &attach,
            roots,
            &origin_map,
        )
    }

    pub fn populate_side_table_proof_scope(
        elaboration: &mut crate::Elaboration,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
        origins: Option<(
            &SideTableLoweredRoots,
            &source_symbol_table::source_inputs::SourceMap,
        )>,
    ) {
        let owned = origins.map(|(roots, sources)| (roots, build_source_origin_map(sources)));
        chi_to_lowered_program::populate_side_table_proof_scope(
            elaboration,
            custody,
            owned.as_ref().map(|(roots, map)| (*roots, map)),
        );
    }
}
