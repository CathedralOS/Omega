use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::SignatureContract;
use crate::source_resolved::state::State;
use crate::source_resolved::types::TypeReference;
use arena::{Handle, HandleSpan};
use language_core::operator_spelling::OperatorSpelling;
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum MachineBodyStatus {
    Deferred,
    #[default]
    Complete,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct Machine {
    pub assembly_target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub symbol: SymbolHandle,
    pub lexical_parent: Handle<Machine>,
    pub name: DiagnosticName,
    pub generic_data_origin: GenericDataMachineOrigin,
    pub trait_default_origin: TraitDefaultOrigin,
    pub attached_data: Option<DiagnosticName>,
    pub attached_data_symbol: SymbolHandle,
    /// The declaring domain of a token binding or a core Content projection.
    /// The machine retains its own lexical parent and imports.
    pub attached_domain_symbol: SymbolHandle,
    pub attached_data_application: Option<TypeReference>,
    pub spelling: Option<OperatorSpelling>,
    pub is_public: bool,
    pub interface_exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
    pub supply_mode: source_declarations::MachineSupplyMode,
    pub target: Option<DiagnosticName>,
    pub authored_target: Option<DiagnosticName>,
    pub target_family: SymbolHandle,
    pub target_family_interface: bool,
    pub target_family_contracts_prepared: bool,
    pub target_symbol_name: DiagnosticName,
    pub body_is_present: bool,
    pub body_status: MachineBodyStatus,
    pub structural_type_equations_pending: bool,
    pub has_structural_type_equations: bool,
    pub termination_plan: source_declarations::MachineTerminationPlan,
    pub service_reach_row: semantic_vocabulary::ServiceReachRowId,
    pub service_reach_is_installation_bound: bool,
    pub admitted_same_stack_bytes: u64,
    /// The header wrote `crashes none`; see the syntax trees' field
    /// of the same name.
    pub declares_no_crash_route: bool,
    pub suspends_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub blocks_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub compiler_selection_partition:
        Option<crate::source_selections::CompilerDerivedSelectionPartition>,
    pub storage: MachineStorage,
}

impl Machine {
    /// The declaration that owns this lexical tree and its selected implementation.
    pub fn lexical_root<'a>(&'a self, machines: &'a arena::OrderedRootArena<Self>) -> &'a Self {
        let mut declaration = self;
        while declaration.lexical_parent.is_valid() {
            declaration = machines.get(declaration.lexical_parent);
        }
        declaration
    }

    pub fn symbol_spelling(&self) -> &str {
        if self.target.is_some() {
            self.target_symbol_name.as_str()
        } else {
            self.name.as_str()
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct GenericDataMachineOrigin {
    pub template_source: DiagnosticName,
    pub template: SymbolHandle,
    pub closed_owner: SymbolHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TraitDefaultOrigin {
    pub trait_source: DiagnosticName,
    pub declaring_trait: SymbolHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MachineStorage {
    pub lifetime_parameters: Vec<DiagnosticName>,
    pub type_parameters: HandleSpan<crate::source_resolved::data::TypeParameter>,
    pub declared_type_equations: HandleSpan<DeclaredTypeEquation>,
    pub owned_data: HandleSpan<OwnedData>,
    pub satisfies: HandleSpan<TraitConformance>,
    pub conformance_bounds: Vec<GenericConformanceBound>,
    pub ranking_subjects: HandleSpan<ExpressionHandle>,
    pub ranking_view: HandleSpan<DiagnosticName>,
    pub selected_ranking_view: source_declarations::RankingViewSelection,
    pub ranking_view_arguments: HandleSpan<ExpressionHandle>,
    pub ranking_range: ExpressionHandle,
    pub invokes: HandleSpan<crate::source_resolved::signature::InvocationReference>,
    pub suspends: bool,
    pub blocks: bool,
    pub contracts: HandleSpan<SignatureContract>,
    pub states: HandleSpan<Handle<State>>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DeclaredTypeEquation {
    pub parameter: TypeReference,
    pub definition: TypeReference,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct GenericConformanceBound {
    pub binder: SymbolHandle,
    pub binder_name: DiagnosticName,
    pub trait_symbol: SymbolHandle,
    pub trait_name: DiagnosticName,
    pub lifetime_arguments: Vec<DiagnosticName>,
    pub arguments: HandleSpan<TypeReference>,
}

deref_to_storage!(Machine => MachineStorage);

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct OwnedData {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub type_reference: TypeReference,
    pub initial_value: ExpressionHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct TraitConformance {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub lifetime_arguments: Vec<DiagnosticName>,
    pub arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
    pub requirement: Option<DiagnosticName>,
    pub alias: Option<DiagnosticName>,
    pub external_binding: Option<semantic_vocabulary::ExternalBindingId>,
    pub via_expression: ExpressionHandle,
    pub external_binding_source_span: Option<source_text::SourceSpan>,
}

#[cfg(test)]
pub(crate) fn test_program_with_guarded_transition() -> (
    crate::source_resolved::SymbolResolvedTrees,
    HandleSpan<Handle<State>>,
) {
    let mut program = crate::source_resolved::SymbolResolvedTrees::default();
    let guard = program.expression_table_mut().insert(
        crate::source_resolved::expression::ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(1),
        ),
    );
    let statements = program.declarations_mut().state_statements.insert_many([
        crate::source_resolved::statement::Statement::Transition(
            crate::source_resolved::statement::Transition {
                source_guard: None,
                patterns: Default::default(),
                target: crate::source_resolved::statement::TransitionTarget::Terminal,
                continuation: None,
                guard: crate::source_resolved::statement::TransitionGuard::When(guard),
                proof_selectors: Box::default(),
                exit: Default::default(),
                subject_count: 0,
                ends_dispatch: true,
                source_span: Default::default(),
            },
        ),
    ]);
    let state = program
        .declarations_mut()
        .machine_states
        .append(crate::source_resolved::state::test_state(statements));
    let states = program
        .declarations_mut()
        .machine_state_handles
        .insert_many([state]);
    (program, states)
}

#[cfg(test)]
pub(crate) fn test_machine(states: HandleSpan<Handle<State>>) -> Machine {
    Machine {
        assembly_target_requirement: Default::default(),
        lexical_parent: Handle::invalid(),
        symbol: SymbolHandle::invalid(),
        generic_data_origin: Default::default(),
        trait_default_origin: Default::default(),
        name: DiagnosticName::generated("main"),
        attached_data: None,
        attached_data_symbol: SymbolHandle::invalid(),
        attached_domain_symbol: SymbolHandle::invalid(),
        attached_data_application: None,
        spelling: None,
        is_public: false,
        supply_mode: Default::default(),
        target: None,
        target_symbol_name: Default::default(),
        authored_target: None,
        target_family: SymbolHandle::invalid(),
        target_family_interface: false,
        interface_exposure: Default::default(),
        target_family_contracts_prepared: false,
        body_is_present: true,
        body_status: crate::source_resolved::machine::MachineBodyStatus::Complete,
        has_structural_type_equations: false,
        structural_type_equations_pending: false,
        termination_plan: Default::default(),
        service_reach_row: Default::default(),
        service_reach_is_installation_bound: false,
        admitted_same_stack_bytes: 0,
        declares_no_crash_route: false,
        suspends_keyword_source_spans: Vec::new(),
        blocks_keyword_source_spans: Vec::new(),
        compiler_selection_partition: None,
        storage: MachineStorage {
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            declared_type_equations: HandleSpan::empty(),
            owned_data: HandleSpan::empty(),
            satisfies: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            ranking_subjects: HandleSpan::empty(),
            ranking_view: HandleSpan::empty(),
            selected_ranking_view: Default::default(),
            ranking_view_arguments: HandleSpan::empty(),
            ranking_range: Default::default(),
            invokes: HandleSpan::empty(),
            suspends: false,
            blocks: false,
            contracts: HandleSpan::empty(),
            states,
        },
    }
}
