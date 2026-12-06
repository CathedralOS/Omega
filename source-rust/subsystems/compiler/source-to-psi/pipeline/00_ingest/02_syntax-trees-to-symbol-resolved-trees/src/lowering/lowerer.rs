/*
    The lowerer's working state.

    `Lowerer` carries the carrier under construction plus the pending sidecars
    each translator leaves for a later phase: authored expressions awaiting
    selection, constant declarations and selections, service-reach names,
    outcome-specific contracts, synthesized continuation states. `resolution`
    drives it; nothing here decides phase order. Seeding fills the same
    sidecars from a retained base so an extension resolves against it.
*/

use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::declarations::declaration_selection::ConstantSelection;
use crate::selections::service_reaches::PendingAuthoredServiceReach;
use crate::source_inputs::SourceMap;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::OperandLifetimeOwnerHandle;
use crate::source_resolved::types::TypeReference;
use diagnostics::Diagnostic;
use source_text::SourceSpan;
use std::sync::Arc;

#[derive(Debug, Clone, Copy)]
pub(crate) struct PendingAuthoredProofMembership {
    pub(crate) fact: arena::Handle<crate::source_resolved::domain::ProofFact>,
    pub(crate) exposure: AuthoredDeclarationSelectionExposure,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct PendingAuthoredExpression {
    pub(crate) expression: ExpressionHandle,
    pub(crate) exposure: AuthoredDeclarationSelectionExposure,
}

/*
    An arm's lexical aliases can only read their own enclosing capture and
    exact structural head. This stack is construction scratch, not a name map.
*/
#[derive(Debug, Clone, Copy)]
pub(crate) struct MatchArmCapture {
    pub(crate) syntax_capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
    pub(crate) syntax_head: syntax_trees::expression::ExpressionHandle,
    pub(crate) resolved_capture:
        arena::Handle<crate::source_resolved::expression::MatchSubjectCapture>,
    pub(crate) resolved_head: ExpressionHandle,
}

#[derive(Debug, Clone)]
pub(crate) struct PendingConstDeclaration {
    pub(crate) declaration: arena::Handle<crate::source_resolved::constant::ConstDeclaration>,
    pub(crate) scope: syntax_trees::identifier::Identifier,
    pub(crate) semantic_name: String,
    pub(crate) source_span: source_text::SourceSpan,
    pub(crate) is_public: bool,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct PendingConstSelection {
    pub(crate) expression: ExpressionHandle,
    pub(crate) source_span: source_text::SourceSpan,
    pub(crate) declaration: symbols::SymbolHandle,
    pub(crate) exposure: AuthoredDeclarationSelectionExposure,
}

#[derive(Debug, Clone)]
pub(crate) struct PendingConstArgumentSelection {
    pub(crate) origin: syntax_trees::types::ConstArgumentOrigin,
    /*
        Copying into a generated instance retains semantic custody without
        creating a new authored interface occurrence.
    */
    pub(crate) exposure: Option<AuthoredDeclarationSelectionExposure>,
    /*
        The selected declaration supplies the complete argument at this
        occurrence. Other retained origins are dependencies of its computation;
        their declared carriers do not become the receiving parameter's type.
    */
    pub(crate) is_argument_value: bool,
}

/*
    A use-site constant occurrence and its actual retained generic argument slot.
    This private link survives symbol allocation; encoded value labels never
    reconstruct which nominal binder received the selected declaration.
*/
#[derive(Debug, Clone, Copy)]
pub(crate) struct PendingConstArgumentSlot {
    pub(crate) selection: usize,
    pub(crate) application: crate::source_resolved::types::ReceivingApplicationHandle,
    pub(crate) arguments: arena::HandleSpan<TypeReference>,
    pub(crate) ordinal: usize,
}

#[derive(Debug, Clone)]
pub(crate) struct PendingOutcomeSpecificContract {
    pub(crate) contract: arena::Handle<crate::source_resolved::signature::SignatureContract>,
    pub(crate) result_data_name: String,
    pub(crate) result_data_source_span: source_text::SourceSpan,
    pub(crate) result_case_name: String,
}
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub(crate) enum ConstResolutionMode {
    #[default]
    Complete,
    ArgumentSelection,
}
pub(crate) struct Lowerer {
    pub(crate) runtime_callable_scopes:
        crate::names::runtime_callable_scopes::RuntimeCallableScopes,
    pub(crate) defer_machine_bodies: bool,
    pub(crate) pending_machine_bodies: Vec<crate::lowering::machine::PendingMachineBody>,
    pub(crate) pending_callable_types:
        Vec<arena::Handle<crate::source_resolved::data::TypeParameter>>,
    pub(crate) pending_type_inputs: Vec<super::type_inputs::LoweredTypeInputs>,
    pub(crate) supplied_operand_owners:
        Vec<(syntax_trees::item::ItemHandle, OperandLifetimeOwnerHandle)>,
    pub(crate) declaration_inputs: Vec<(
        syntax_trees::item::ItemHandle,
        super::operand_owners::DeclarationInput,
    )>,
    pub(crate) encountered_pending_type_arguments: Vec<syntax_trees::types::TypeReferenceHandle>,
    pub(crate) equation_sources: Option<crate::declarations::machine_equations::SourceLinks>,
    pub(crate) const_resolution_mode: ConstResolutionMode,
    /*
        Constant values may be normalized before structural equations have
        their canonical range inputs. Only the complete route clears this.
    */
    pub(crate) structural_type_equations_pending: bool,
    pub(crate) constant_selection: Option<ConstantSelection<'static>>,
    pub(crate) namespace_declarations: crate::names::NamespaceDeclarations,
    pub(crate) symbol_resolved_trees: SymbolResolvedTrees,
    /*
        Origin rows before this frontier already own exact declaration symbols.
        Body completion must bind its suffix without reinterpreting that prefix.
    */
    pub(crate) bound_generic_application_origins: usize,
    /*
        Authored machine `reaches` clauses retained until symbol assignment
        binds every member occurrence to its exact boundary-trait identity.
    */
    pub(crate) pending_machine_service_reaches: Vec<PendingAuthoredServiceReach>,
    pub(crate) pending_signature_service_reaches: Vec<PendingSignatureServiceReach>,
    /*
        Authored expressions whose exact declaration selections are collected
        after symbol assignment. Expressions absent from this list are either
        compiler-generated or belong to a source surface whose public/private
        disposition has not yet been classified by its owning declaration.
    */
    pub(crate) pending_authored_expressions: Vec<PendingAuthoredExpression>,
    // Nested alias expansion retains its declaration tokens until the copied
    // calls have been identified. Only the authored call can issue selections.
    pub(crate) alias_definition_references: Vec<source_text::SourceSpan>,
    // How many alias expansions enclose the type being lowered. An operator
    // lowered inside one without an exposure of its own is a copy of the
    // alias's definition and reuses that token's selection.
    pub(crate) alias_expansion_depth: usize,
    pub(crate) projected_alias_expressions: Vec<ExpressionHandle>,
    pub(crate) pending_authored_proof_memberships: Vec<PendingAuthoredProofMembership>,
    /*
        Const values disappear during lowering, but their declaration identity
        must remain available to package-selection admission.
        Owners whose previously deferred bodies this producer completed.
    */
    pub(crate) completed_machines: Vec<symbols::SymbolHandle>,
    pub(crate) pending_const_declarations: Vec<PendingConstDeclaration>,
    pub(crate) pending_const_argument_selections: Vec<PendingConstArgumentSelection>,
    pub(crate) pending_const_argument_slots: Vec<PendingConstArgumentSlot>,
    /*
        Resolved declaration-construction owners from deferred lexical probes.
        Their Generic parents must outlive the pending const argument slots;
        they are never installed as executable statements in the resolved tree.
    */
    #[cfg_attr(not(any(test, feature = "test-support")), allow(dead_code))]
    pub(crate) derived_const_argument_origins: Vec<syntax_trees::types::ConstArgumentOrigin>,
    pub(crate) derived_const_argument_expressions: Vec<syntax_trees::expression::ExpressionHandle>,
    pub(crate) pending_const_argument_expressions: Vec<ExpressionHandle>,
    pub(crate) derived_const_argument_builtin_operators: Vec<source_text::SourceSpan>,
    pub(crate) pending_const_selections: Vec<PendingConstSelection>,
    /*
        Newly authored initializer roots awaiting declaration-side resolution.
        Retained base roots are already resolved and must not enter this list.
    */
    pub(crate) pending_const_values: Vec<ExpressionHandle>,
    pub(crate) pending_const_initializers:
        Vec<crate::constants::initializer_normalization::PendingInitializer>,
    /*
        Outcome paths are validated against the declared result sum during
        lowering, then stamped with exact declaration symbols after the shared
        symbol-assignment pass has minted those handles.
    */
    pub(crate) pending_outcome_specific_contracts: Vec<PendingOutcomeSpecificContract>,
    pub(crate) current_authored_expression_exposure: Option<AuthoredDeclarationSelectionExposure>,
    /*
        Transient partition for one compiler-instantiated trait-default
        application. It separates copied authored selections that may resolve
        differently in distinct conformances and is cleared between machines.
    */
    pub(crate) current_compiler_selection_partition:
        Option<crate::source_selections::CompilerDerivedSelectionPartition>,
    pub(crate) sources: Option<Arc<SourceMap>>,
    pub(crate) source_scoped_top_level_bindings:
        Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    /*
        Per-lowering counter that mints unique names for synthetic `let`
        temporaries hoisted out of operands, calls and match subjects (see
        `statement::hoist_temps`). `__hoist_` prefixed so the generated names
        cannot collide with source identifiers.
    */
    pub(crate) hoist_counter: u32,
    /*
        Names of the CURRENT state's parameters declared as a shared reference
        to a NAMED type (`table: @EfiSystemTable`). A member read through one
        (`table.con_out`) must dereference the pointer slot; the flat fold reads
        frame garbage (the entry-ref-param face). The guard/operand hoists use
        this to materialize such reads into `let` temps, which lower through the
        boot-verified pointee path. Overwritten at each state's lowering.
    */
    pub(crate) reference_struct_parameters: Vec<String>,
    pub(crate) machine_body: Option<super::machine::MachineBodyScope>,
    pub(crate) current_state_name: Option<String>,
    /*
        Maps a match SUBJECT syntax expression handle to the name and diagnostic
        source span of its single hoisted temp. All arms of one enum-variant match share the same
        syntax subject handle (the parser reuses it across arms), so the first
        arm mints `let __hoist_N = <subject>` and the siblings reuse the name --
        keeping ONE shared subject so match exhaustiveness still groups the arms
        (`statement::hoist_membership_match_subject`).
    */
    match_subject_temps:
        std::collections::HashMap<syntax_trees::expression::ExpressionHandle, (String, SourceSpan)>,
    pub(crate) expression_match_captures: Vec<MatchArmCapture>,
    /* Present when this lowerer extends a retained base. */
    pub(crate) seed: Option<BaseSeed>,
    /* True once `assign_declarations` has extended declarations in this lowerer. */
    pub(crate) declarations_extended: bool,
    /* True if `append_body_symbols` allocated any new state symbol in this lowerer. */
    pub(crate) added_body_states: bool,
    /* Watermarks advanced as incremental body-symbol passes run in this lowerer. */
    pub(crate) validated_expressions: usize,
    pub(crate) validated_statements: usize,
    pub(crate) bound_state_parameters: usize,
    pub(crate) bound_state_statements: usize,
    pub(crate) bound_package_openings: usize,
    pub(crate) bound_runtime_callable_contracts: usize,
    /* Declaration-derived lookup tables retained across pure body completion batches. */
    pub(crate) declaration_scopes: Option<Arc<crate::names::scopes::DeclarationScopeIndex>>,
}
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct RootWatermarks {
    pub(crate) const_declarations: usize,
    pub(crate) data_definitions: usize,
    pub(crate) type_aliases: usize,
    pub(crate) domain_definitions: usize,
    pub(crate) machines: usize,
    pub(crate) measures: usize,
    pub(crate) propositions: usize,
    pub(crate) mathematical_definitions: usize,
    pub(crate) traits: usize,
    pub(crate) conformances: usize,
    pub(crate) wire_schemas: usize,
}

impl RootWatermarks {
    pub(crate) fn capture(program: &SymbolResolvedTrees) -> Self {
        Self {
            const_declarations: program.const_declarations.len(),
            data_definitions: program.data_definitions.len(),
            type_aliases: program.type_aliases.len(),
            domain_definitions: program.domain_definitions.len(),
            machines: program.machines.len(),
            measures: program.measures.len(),
            propositions: program.propositions.len(),
            mathematical_definitions: program.mathematical_definitions.len(),
            traits: program.traits.len(),
            conformances: program.conformances.len(),
            wire_schemas: program.wire_schemas.len(),
        }
    }
}

/* Physical arena frontiers captured from a retained predecessor base. */
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct StorageWatermarks {
    pub(crate) expressions: usize,
    pub(crate) state_statements: usize,
    pub(crate) state_parameters: usize,
    pub(crate) child_type_references: usize,
    pub(crate) package_openings: usize,
    pub(crate) data_type_parameters: usize,
    pub(crate) runtime_callable_contracts: usize,
    pub(crate) signature_contracts: usize,
    pub(crate) signature_invokes: usize,
    pub(crate) assembly_blocks: usize,
    pub(crate) evidence_forwardings: usize,
    pub(crate) service_reach_definitions: usize,
}

impl StorageWatermarks {
    pub(crate) fn capture(program: &SymbolResolvedTrees) -> Self {
        let declarations = &program.tables.declarations;
        Self {
            expressions: program.tables.bodies.expressions.expression_slot_count(),
            state_statements: declarations.state_statements.storage_slice().len(),
            state_parameters: declarations.state_parameters.storage_slice().len(),
            child_type_references: declarations.child_type_references.storage_slice().len(),
            package_openings: declarations
                .child_type_references
                .package_openings
                .storage_slice()
                .len(),
            data_type_parameters: declarations.data_type_parameters.storage_slice().len(),
            runtime_callable_contracts: declarations
                .runtime_callable_contracts
                .storage_slice()
                .len(),
            signature_contracts: declarations.signature_contracts.storage_slice().len(),
            signature_invokes: declarations.signature_invokes.storage_slice().len(),
            assembly_blocks: declarations.assembly_blocks.storage_slice().len(),
            evidence_forwardings: program.evidence_forwardings.len(),
            service_reach_definitions: program.service_reaches.definitions().len(),
        }
    }
}

/* What a seeded lowerer keeps from its base until finishing consumes it. */
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct BaseSeed {
    pub(crate) roots: RootWatermarks,
    pub(crate) storage: StorageWatermarks,
}

impl BaseSeed {
    pub(crate) fn table_append_frontier(self) -> crate::source_resolved::TableAppendFrontier {
        crate::source_resolved::TableAppendFrontier {
            data_definitions: self.roots.data_definitions,
            domain_definitions: self.roots.domain_definitions,
            propositions: self.roots.propositions,
            traits: self.roots.traits,
            machines: self.roots.machines,
            measures: self.roots.measures,
            assembly_blocks: self.storage.assembly_blocks,
            expressions: self.storage.expressions,
        }
    }
}

impl Lowerer {
    pub(crate) fn new(
        sources: Option<Arc<SourceMap>>,
        source_scoped_top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    ) -> Self {
        Self {
            runtime_callable_scopes: Default::default(),
            defer_machine_bodies: false,
            pending_machine_bodies: Vec::new(),
            pending_callable_types: Vec::new(),
            pending_type_inputs: Vec::new(),
            supplied_operand_owners: Vec::new(),
            declaration_inputs: Vec::new(),
            encountered_pending_type_arguments: Vec::new(),
            equation_sources: None,
            const_resolution_mode: ConstResolutionMode::Complete,
            structural_type_equations_pending: true,
            constant_selection: None,
            namespace_declarations: crate::names::NamespaceDeclarations::default(),
            symbol_resolved_trees: SymbolResolvedTrees::default(),
            bound_generic_application_origins: 0,
            pending_machine_service_reaches: Vec::new(),
            pending_signature_service_reaches: Vec::new(),
            pending_authored_expressions: Vec::new(),
            alias_definition_references: Vec::new(),
            alias_expansion_depth: 0,
            projected_alias_expressions: Vec::new(),
            pending_authored_proof_memberships: Vec::new(),
            completed_machines: Vec::new(),
            pending_const_declarations: Vec::new(),
            pending_const_selections: Vec::new(),
            pending_const_values: Vec::new(),
            pending_const_initializers: Vec::new(),
            pending_outcome_specific_contracts: Vec::new(),
            current_authored_expression_exposure: None,
            pending_const_argument_selections: Vec::new(),
            pending_const_argument_slots: Vec::new(),
            derived_const_argument_origins: Vec::new(),
            derived_const_argument_expressions: Vec::new(),
            pending_const_argument_expressions: Vec::new(),
            derived_const_argument_builtin_operators: Vec::new(),
            current_compiler_selection_partition: None,
            sources,
            source_scoped_top_level_bindings,
            hoist_counter: 0,
            reference_struct_parameters: Vec::new(),
            machine_body: None,
            current_state_name: None,
            match_subject_temps: std::collections::HashMap::new(),
            expression_match_captures: Vec::new(),
            seed: None,
            declarations_extended: false,
            added_body_states: false,
            validated_expressions: 0,
            validated_statements: 0,
            bound_state_parameters: 0,
            bound_state_statements: 0,
            bound_package_openings: 0,
            bound_runtime_callable_contracts: 0,
            declaration_scopes: None,
        }
    }

    pub(crate) fn is_pure_body_completion(&self) -> bool {
        !self.declarations_extended
            && self.seed.is_some_and(|seed| {
                seed.roots == RootWatermarks::capture(&self.symbol_resolved_trees)
            })
    }

    pub(crate) fn seed_roots(&self) -> RootWatermarks {
        self.seed
            .map_or_else(RootWatermarks::default, |seed| seed.roots)
    }

    pub(crate) fn seed_storage(&self) -> StorageWatermarks {
        self.seed
            .map_or_else(StorageWatermarks::default, |seed| seed.storage)
    }

    /*
        Extend a retained base: its source frontier must be the exact prefix of
        this lowerer's sources. Retained declarations keep their settled rows;
        pending sidecars record only items lowered after this frontier.
    */
    pub(crate) fn seed_resolved_base(
        &mut self,
        base: Arc<SymbolResolvedTrees>,
    ) -> Result<(), Vec<Diagnostic>> {
        let Some(sources) = &self.sources else {
            return Err(vec![
                Diagnostic::error("seeded symbol resolution requires retained source custody")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]);
        };
        if base.symbols.source_map().is_some_and(|retained| {
            !sources.retains_source_storage(&retained)
                || retained
                    .selected_files()
                    .any(|file| !sources.source_is_selected(file.source_id))
        }) {
            return Err(vec![
                Diagnostic::error(
                    "internal compiler error: incremental symbol resolution source map does not match the base state",
                )
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]);
        }
        let roots = RootWatermarks::capture(&base);
        let storage = StorageWatermarks::capture(&base);
        self.seed = Some(BaseSeed { roots, storage });
        self.validated_expressions = storage.expressions;
        self.validated_statements = storage.state_statements;
        self.bound_state_parameters = storage.state_parameters;
        self.bound_state_statements = storage.state_statements;
        self.bound_package_openings = storage.package_openings;
        self.bound_runtime_callable_contracts = storage.runtime_callable_contracts;
        self.bound_generic_application_origins =
            base.tables.types.generic_application_origins.len();
        self.symbol_resolved_trees = Arc::unwrap_or_clone(base);
        Ok(())
    }

    pub(crate) fn source_reference_can_see_declaration(
        &self,
        reference: source_text::SourceSpan,
        declaration: source_text::SourceSpan,
    ) -> bool {
        self.sources
            .as_deref()
            .is_none_or(|sources| sources.reference_can_see_declaration(reference, declaration))
    }

    pub(crate) fn with_authored_expression_exposure<T>(
        &mut self,
        exposure: AuthoredDeclarationSelectionExposure,
        operation: impl FnOnce(&mut Self) -> Result<T, Diagnostic>,
    ) -> Result<T, Diagnostic> {
        let previous = self.current_authored_expression_exposure.replace(exposure);
        let result = operation(self);
        self.current_authored_expression_exposure = previous;
        result
    }

    /*
        The shared hoist-temp name and source occurrence, if the first arm
        already captured this exact match subject.
    */
    pub(crate) fn match_subject_temp(
        &self,
        subject: syntax_trees::expression::ExpressionHandle,
    ) -> Option<(String, SourceSpan)> {
        self.match_subject_temps.get(&subject).cloned()
    }

    pub(crate) fn record_match_subject_temp(
        &mut self,
        subject: syntax_trees::expression::ExpressionHandle,
        name: String,
        source_span: SourceSpan,
    ) {
        self.match_subject_temps
            .insert(subject, (name, source_span));
    }

    pub(crate) fn next_hoist_name(&mut self) -> String {
        let name = format!("__hoist_{}", self.hoist_counter);
        self.hoist_counter += 1;
        name
    }

    /* The constant selector lowering ran under, handed back before finishing. */
    pub(crate) fn take_constant_selection(
        &mut self,
    ) -> Result<ConstantSelection<'static>, Vec<Diagnostic>> {
        self.constant_selection.take().ok_or_else(|| {
            vec![
                Diagnostic::error("constant preparation lost its source-aware selector")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]
        })
    }

    /*
        The declaration arena owning every lowered child type reference. Callers
        reach it by name instead of respelling the four-hop field path.
    */
    pub(crate) fn declaration_child_type_references(
        &mut self,
    ) -> &mut crate::source_resolved::types::TypeReferenceArena {
        &mut self
            .symbol_resolved_trees
            .tables
            .declarations
            .child_type_references
    }

    /*
        The finished trees: tables rebuilt from the lowered roots, with the
        interned semantic rows and domains built during lowering kept.
    */
    pub(crate) fn into_trees(self) -> SymbolResolvedTrees {
        let SymbolResolvedTrees {
            roots,
            tables,
            symbols,
            service_reaches,
            service_reach_rows,
            authored_service_reach_rows,
            semantic_domains,
            external_bindings,
            evidence_forwardings,
            generic_binding_overlaps,
            pending_token_shape_comparisons,
            resolution_indexes: _,
        } = self.symbol_resolved_trees;
        let mut trees = SymbolResolvedTrees::with_roots(roots, tables, symbols);
        trees.service_reaches = service_reaches;
        trees.service_reach_rows = service_reach_rows;
        trees.authored_service_reach_rows = authored_service_reach_rows;
        trees.semantic_domains = semantic_domains;
        trees.external_bindings = external_bindings;
        trees.evidence_forwardings = evidence_forwardings;
        trees.generic_binding_overlaps = generic_binding_overlaps;
        trees.pending_token_shape_comparisons = pending_token_shape_comparisons;
        trees
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum PendingSignatureLocation {
    Trait(arena::Handle<crate::source_resolved::signature::StateSignature>),
    ParameterContract(arena::Handle<crate::source_resolved::data::TypeParameter>),
    RuntimeCallable(crate::source_resolved::callable_values::RuntimeCallableContractHandle),
}

#[derive(Debug, Clone)]
pub(crate) enum PendingSignatureOwner {
    Trait(DiagnosticName),
    Requirement(DiagnosticName),
}

#[derive(Debug, Clone)]
pub(crate) struct PendingSignatureServiceReach {
    pub(crate) location: PendingSignatureLocation,
    pub(crate) owner: PendingSignatureOwner,
    pub(crate) reaches: PendingAuthoredServiceReach,
}
