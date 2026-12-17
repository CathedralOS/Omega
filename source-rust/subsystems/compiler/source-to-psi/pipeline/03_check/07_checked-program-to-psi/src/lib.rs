//! Terminal production retains the new checker's actual accepted closure, its
//! frozen typed owner and the exact artifact/evidence pair.
//! [`AcceptedTerminalSource`] is the production entrance; invocation identity
//! is fixed before lowering and judgment.
//!
//! Retained Build companions describe the data a producer must provide; none
//! manufactures checking authority. Earlier representation crates (such as
//! `provider-choice-inputs`, `lowered-source-publication`, `prepared-source`,
//! and `published-source-invocation`) are imported directly from their owning
//! crates rather than re-exported through Stage 07:
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::provider_choice_inputs;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::TerminalSourceCompilation;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::ClosedLogicalProviderReach;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::SourceNativeBinding;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::SourcePackageReviewRequirements;
//! ```
//!
//! ```compile_fail,E0432
//! use checked_program_to_psi::issue_target_provider_demand;
//! ```
//!
//! Internal Stage 07 modules stay private:
//! ```compile_fail,E0603
//! use checked_program_to_psi::provider_supply;
//! ```

#![forbid(unsafe_code)]

// Crate-wide aliases for sibling stages and the shared test fixtures.
mod build;
mod production;
#[path = "provider_supply/provider_supply.rs"]
mod provider_supply;
mod source;
#[cfg(test)]
use lowered_program_to_checked_program as checking;
#[cfg(feature = "legacy-typed-trees")]
use lowered_source_publication::source_roster::SourceCompilationRoster;
#[cfg(test)]
use prepared_typed_trees_to_lowered_program as lowering;
use source_declarations::declaration_selection;
#[cfg(test)]
use source_lexer as lexing;
#[cfg(test)]
use source_parser as parsing;
use source_symbol_table::source_inputs;
#[cfg(feature = "legacy-typed-trees")]
use source_symbol_table::source_symbols;
#[cfg(all(test, feature = "legacy-typed-trees"))]
use symbol_resolved_trees_to_typed_trees as typing;
#[cfg(all(test, feature = "legacy-typed-trees"))]
use syntax_trees_to_symbol_resolved_trees as resolution;
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::source_state;
#[cfg(all(test, feature = "legacy-typed-trees"))]
use typed_trees_to_prepared_typed_trees as preparation;
#[cfg(all(test, feature = "legacy-typed-trees"))]
#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;

/// One source file of a unit-test program, admitted at the base stratum.
#[cfg(all(test, feature = "legacy-typed-trees"))]
struct FixtureFile<'a> {
    path: &'a str,
    text: &'a str,
    root: &'a str,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
    origin: source_admission::SourceOrigin,
    scope: source_provenance::DependencyScope,
}

/// Admit, lex, parse, resolve and type the files in order. `bindings` receives
/// each file's source id and returns the scoped top-level bindings to resolve.
#[cfg(all(test, feature = "legacy-typed-trees"))]
fn fixture_trees(
    files: &[FixtureFile<'_>],
    bindings: impl FnOnce(&[source_text::SourceId]) -> Vec<source_symbols::SourceScopedTopLevelBinding>,
) -> (
    typed_trees::source_state::TypedTrees,
    Vec<source_text::SourceId>,
) {
    let mut sources = source_inputs::SourceMap::default();
    let mut syntax = None;
    let mut ids = Vec::with_capacity(files.len());
    for file in files {
        let id = sources
            .add_checked_instance(
                file.path.into(),
                file.text,
                file.root.into(),
                file.package,
                file.origin,
                source_admission::SourceResolutionStratum::Base,
                file.scope,
            )
            .source_id;
        ids.push(id);
        let tokens = frontend_fixture::Lexer::new(file.text).tokenize().unwrap();
        match &mut syntax {
            None => {
                syntax = Some(frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap())
            }
            Some(syntax) => {
                frontend_fixture::parse(syntax, id, &tokens).unwrap();
            }
        }
    }
    let mut request = resolution::ResolutionRequest::new(syntax.unwrap());
    request.sources = Some(std::sync::Arc::new(sources));
    request.top_level_bindings = bindings(&ids);
    let resolved = resolution::test_support::resolve_complete(request).unwrap();
    (typing::lower_symbol_resolved_trees(&resolved).unwrap(), ids)
}

/// Source-free `CompilationForPublication` wrapper over a single side-table
/// `Elaboration` for Stage 07 unit tests.
#[cfg(test)]
struct SideTableTestCompilation {
    program: terminal_check_tables::TerminalCompilation,
}

#[cfg(test)]
impl SideTableTestCompilation {
    fn from_elaboration(elaboration: terminal_check_tables::program::Elaboration) -> Self {
        let prepared = terminal_check_tables::compilation::PreparedCompilation {
            root_purpose: terminal_check_tables::RootPurpose::Execution,
            synchronization_providers: Vec::new(),
            closure: Ok(elaboration),
            further: Vec::new(),
            arrivals: Vec::new(),
            forms: Vec::new(),
            witnesses: Vec::new(),
            specializations: arena::IdTable::default(),
            selection_witnesses: Vec::new(),
            mathematics: Default::default(),
        };
        Self {
            program: terminal_check_tables::TerminalCompilation::Prepared(prepared),
        }
    }
}

#[cfg(test)]
impl terminal_check_tables::compilation::CompilationForPublication for SideTableTestCompilation {
    type Source = ();

    fn into_program_and_source(self) -> (terminal_check_tables::TerminalCompilation, Self::Source) {
        (self.program, ())
    }
}

/// Admit, lex, parse, and lower `files` directly through the additive
/// side-table pipeline (`Stages 02 -> 03 -> 04 -> 05`) without constructing
/// legacy `SymbolResolvedTrees` or `TypedTrees`.
#[cfg(test)]
fn lower_fixture_via_side_tables(
    files: &[FixtureFile<'_>],
    bindings: impl FnOnce(&[source_text::SourceId]) -> Vec<source_symbols::SourceScopedTopLevelBinding>,
) -> SideTableTestCompilation {
    lower_fixture_via_side_tables_for(
        files,
        bindings,
        terminal_codec::TerminalPublication::Portable,
    )
}

/// Side-table fixture lowering parameterized by [`terminal_codec::TerminalPublication`].
#[cfg(test)]
fn lower_fixture_via_side_tables_for(
    files: &[FixtureFile<'_>],
    bindings: impl FnOnce(&[source_text::SourceId]) -> Vec<source_symbols::SourceScopedTopLevelBinding>,
    publication: terminal_codec::TerminalPublication,
) -> SideTableTestCompilation {
    let mut sources = source_inputs::SourceMap::default();
    let mut syntax = None;
    let mut ids = Vec::with_capacity(files.len());
    for file in files {
        let id = sources
            .add_checked_instance(
                file.path.into(),
                file.text,
                file.root.into(),
                file.package,
                file.origin,
                source_admission::SourceResolutionStratum::Base,
                file.scope,
            )
            .source_id;
        ids.push(id);
        let tokens = frontend_fixture::Lexer::new(file.text).tokenize().unwrap();
        match &mut syntax {
            None => {
                syntax = Some(frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap())
            }
            Some(syntax) => {
                frontend_fixture::parse(syntax, id, &tokens).unwrap();
            }
        }
    }
    let mut request = resolution::ResolutionRequest::new(syntax.unwrap());
    request.sources = Some(std::sync::Arc::new(sources));
    request.top_level_bindings = bindings(&ids);
    let resolved_program = resolution::resolve_to_side_table(request);
    assert!(
        resolved_program.is_ok(),
        "side-table resolution refused: {:?}",
        resolved_program.side_table.refusals()
    );
    let typed_program = typing::type_resolved_syntax_program(resolved_program);
    assert!(
        typed_program.is_ok(),
        "side-table typing refused: {:?}",
        typed_program.refusals()
    );
    let prepared = preparation::prepare_syntax_side_table(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
    );
    assert!(
        prepared.is_ok(),
        "side-table preparation refused: {:?}",
        prepared.refusals()
    );
    let mut elaboration = lowering::lower_from_side_tables(lowering::SideTableLoweringInput {
        syntax: &typed_program.ast,
        dense_index: &typed_program.dense_index,
        resolved: &typed_program.resolved,
        typed: &typed_program.typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .expect("side-table lowering refused");
    if publication != terminal_codec::TerminalPublication::Portable {
        let mut builder = terminal_psi::TerminalIdentityTableBuilder::for_invocation();
        for entry in elaboration.module.identities.entries() {
            builder.intern(entry);
        }
        elaboration.module.identities = builder.build();
    }
    SideTableTestCompilation::from_elaboration(elaboration)
}

#[cfg(test)]
fn judge_fixture(
    source: prepared_source::PreparedTypedTrees,
    compilation: lowering::Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Result<AcceptedTerminalSource, Vec<diagnostics::Diagnostic>> {
    let lowered = lowering::lower(lowering::CompilationLowering {
        owner: source,
        compilation,
        publication,
    })?;
    let (judgment, _) =
        checking::judge_publication(lowered, Default::default(), Default::default())?;
    AcceptedTerminalSource::from_judgment(judgment)
}

/// Judge a prepared program whose only entry is the realized machine `entry`.
#[cfg(all(test, feature = "legacy-typed-trees"))]
fn judge_entry(
    program: prepared_source::PreparedTypedTrees,
    entry: &str,
    subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
    purpose: source_provenance::DependencyScope,
    publication: terminal_codec::TerminalPublication,
) -> Result<AcceptedTerminalSource, Vec<diagnostics::Diagnostic>> {
    let entry = program
        .trees()
        .realized_machine_named(entry)
        .unwrap()
        .symbol;
    judge_fixture(
        program,
        lowering::Compilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects,
            purpose,
            selected: &[],
            bindings: &[],
            calling: None,
            providers: None,
            supplies: &[],
        },
        publication,
    )
}

#[cfg(test)]
pub(crate) fn empty_test_machine(
    id: semantic_vocabulary::MachineId,
    entry: semantic_vocabulary::BlockId,
    contract_id: semantic_vocabulary::ContractId,
) -> terminal_psi::TerminalMachine {
    terminal_psi::TerminalMachine {
        call_formations: Vec::new(),
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::default(),
        id,
        attachment: None,
        ranked_scc: None,
        structural_places: Vec::new(),
        block_entry_claims: Vec::new(),
        loan_completions: Vec::new(),
        content_identity_reshuffles: Vec::new(),
        content_partition_compositions: Vec::new(),
        entry,
        blocks: Vec::new(),
        contract: terminal_psi::MachineContract {
            id: contract_id,
            declaration: None,
            selected_application: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::TerminalMachineResult::Unit,
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: false,
            published_may_block: false,
            closed_reach_application: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
            published_writes: None,
            termination: semantic_vocabulary::Termination::NoGuarantee,
            content_entry_claims: Vec::new(),
            crash_routes: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            requires: Vec::new(),
            source_checked_requires: Vec::new(),
            ensures: Vec::new(),
            outcome_specific_ensures: Vec::new(),
        },
    }
}

#[cfg(test)]
pub(crate) fn empty_test_elaboration(
    module: terminal_psi::TerminalModule,
) -> terminal_check_tables::program::Elaboration {
    terminal_check_tables::program::Elaboration {
        installation_bound_refinement: None,
        module,
        tables: Default::default(),
        sources: Default::default(),
        boundaries: Default::default(),
        boundary_owners: Default::default(),
        names: Default::default(),
        domain_sources: Default::default(),
        calling_relationship_spans: Vec::new(),
        machines: Default::default(),
        private_inputs: Vec::new(),
        private_helpers: Vec::new(),
        requirements: Vec::new(),
        root_witness_callees: Vec::new(),
        requirement_ceilings: Default::default(),
        selections: Vec::new(),
        applications: Vec::new(),
        value_parameters: Default::default(),
        generic_binders: Vec::new(),
        generic_storage: Vec::new(),
        nominal_types: Vec::new(),
        nominal_calls: Vec::new(),
        value_arguments: Default::default(),
        generic_templates: Vec::new(),
        conformance_witnesses: Vec::new(),
        supplied: Vec::new(),
        provider_candidate_intents: Vec::new(),
        witness_boundary_conformances: Vec::new(),
        undeclared: Vec::new(),
        check_form_envelopes: Vec::new(),
        static_reach_parameters: Vec::new(),
        static_reach_applications: Vec::new(),
        static_reach_summaries: Vec::new(),
        generic_callable_declarations: Vec::new(),
        reach: Default::default(),
        external_provider_candidates: Vec::new(),
        static_schemas: Vec::new(),
        static_conformances: Vec::new(),
        predicate_sources: Vec::new(),
        clause_applications: Vec::new(),
    }
}

pub(crate) use build::bindings::{build_filesystem, build_provider, build_queries, build_requests};
#[cfg(feature = "legacy-typed-trees")]
pub use build::companions::{
    BuildBoundaryClassification, BuildCompanionsSourceContext, BuildPreludeOperandKind,
    BuildSelectionCallSummary, DeclaredBuildSelectionOccurrence, SideTableBuildCompanionsContext,
    SourceFreeBuildCompanionsContext,
};
#[cfg(feature = "legacy-typed-trees")]
pub use build::receiver::check_build_receiver;
pub use build::receiver::{
    BuildReceiverParameterFact, BuildReceiverRecordSummary, BuildReceiverSourceContext,
    CheckedBuildReceiver, SideTableBuildReceiverContext, SourceFreeBuildReceiverContext,
    StaticBuildReceiverContext,
};
#[cfg(feature = "legacy-typed-trees")]
pub use production::accepted::{AcceptedTerminalSource, boundary_requirements_declared_for};
pub use production::accepted::{
    AcceptedTerminalSummary, BoundaryRequirementSourceContext, BoundaryRequirementSourceSummary,
    BuildBackingSummary, DeclaredBoundaryRequirement, DeclaredRequirementApplication,
    PreparedTerminalPublication, SideTableBoundaryRequirementContext,
    SideTableBoundaryRequirementEntry, SourceFreeBoundaryRequirementContext,
    SourceFreeBuildBackingSupply, StaticBoundaryRequirementContext,
    boundary_requirements_declared_with_context, build_backing_supply_from_summaries,
    dependency_calls_from_summaries, publish_checked_program, unsafe_services_from_identities,
};
pub use production::invocation_site::{
    InvocationCallKindSummary, InvocationSiteCallSummary, InvocationSiteSourceContext,
    InvocationSiteSourceSummary, SideTableInvocationSiteContext, SourceFreeInvocationSiteContext,
    StaticInvocationSiteContext, check_invocation_with_context, check_invocation_with_summary,
    issue_source_free_invocation,
};
#[cfg(feature = "legacy-typed-trees")]
pub use source::publication::{
    SourcePublication, check_lowered_selections, check_lowered_selections_with_context,
};
#[cfg(feature = "legacy-typed-trees")]
pub use source::selection_publication::{
    InvocationNodeSummary, RequirementCallValidationRequest, SelectionSourceContext,
    SelectionSourceFileMetadata, SideTableSelectionContext, SourceFreeSelectionContext,
    SourceFreeSymbolEntry, ValidatedCleanupSummary,
};
pub use source::selections::TerminalSourceSelections;

pub use build::bindings::{
    ProviderSelectionOption, TerminalBuildBindingCall, TerminalBuildBindingOperand,
    TerminalBuildBindingOperation, TerminalBuildBindings, TerminalBuildNativeLocator,
    TerminalBuildNativeLocatorKind, TerminalBuildProviderRequirement,
    TerminalBuildSelectionRequest, TerminalBuildValueCase, TerminalBuildValueField,
    TerminalBuildValueShape,
};
pub use build_filesystem::{
    TerminalBuildFilesystem, TerminalBuildFilesystemCall, TerminalBuildFilesystemOperation,
};
pub use build_provider::{BuildProviderDeclaration, ProducedBuildProvider};
pub use build_queries::{TerminalBuildQueryCall, TerminalBuildQueryOperation};
pub use build_requests::{
    BuildCallSite, TerminalBuildRequestCall, TerminalBuildRequestOperation, TerminalBuildRequests,
};
pub use production::custody::{
    ProducedTerminalProgram, TerminalProductionCustody,
    derive_interface_summary_from_checked_program, emit_modular_psi_from_checked_program,
};
#[cfg(feature = "legacy-typed-trees")]
pub use provider_supply::SourceProviderFacts;
pub use provider_supply::{
    PreparedTargetSupply, ProviderSupply, PublishedTargetProviders, SideTableMachineProvenance,
    SideTableTargetSupplyContext, SourceFreeTargetSupplyContext, SourceProviderDemand,
    SupplyAuthority, SupplyPurpose, SupplySelection, TargetSupplyRequest,
    TargetSupplySourceContext, UnchosenSupply, choose_supply,
};
