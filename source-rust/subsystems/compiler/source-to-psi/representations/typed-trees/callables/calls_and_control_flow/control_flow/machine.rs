use crate::source_state::expression::ExpressionHandle;
use crate::source_state::name::Identifier;
use crate::source_state::signature::{AuthoredInvocation, SignatureContract};
use crate::source_state::state::State;
use crate::source_state::types::TypeReferenceHandle;
use arena::HandleSpan;
use language_core::operator_spelling::OperatorSpelling;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum MachineBodyStatus {
    Deferred,
    #[default]
    Complete,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum MachinePurpose {
    #[default]
    Runtime,
    ProviderDefaults,
    /// Private dispatch for a reflected sum. Its arms determine which callbacks are needed.
    ActiveCaseDispatcher,
    /// Private callback helper reached only by its dispatcher's active arm.
    ActiveCaseBranch,
}

impl MachinePurpose {
    pub fn is_active_case_visitor(self) -> bool {
        matches!(self, Self::ActiveCaseDispatcher | Self::ActiveCaseBranch)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct LexicalRegionOrigin {
    pub machine: SymbolHandle,
    pub state: SymbolHandle,
    pub arguments: HandleSpan<ExpressionHandle>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct Machine {
    pub lexical_region_origin: Option<LexicalRegionOrigin>,
    pub assembly_target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub attached_data: Option<Identifier>,
    pub attached_data_symbol: SymbolHandle,
    /// The domain resolved in the machine declaration’s source scope.
    pub attached_domain_symbol: SymbolHandle,
    pub attached_data_application: TypeReferenceHandle,
    pub generic_data_template: SymbolHandle,
    pub spelling: Option<OperatorSpelling>,
    pub is_public: bool,
    pub interface_exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
    pub supply_mode: source_declarations::MachineSupplyMode,
    pub purpose: MachinePurpose,
    pub body_is_present: bool,
    pub body_status: MachineBodyStatus,
    pub structural_type_equations_pending: bool,
    pub termination_plan: source_declarations::MachineTerminationPlan,
    pub service_reach_row: semantic_vocabulary::ServiceReachRowId,
    pub service_reach_is_installation_bound: bool,
    pub admitted_same_stack_bytes: u64,
    /// The header wrote `crashes none`, which leaves no row in
    /// `contracts`. `wiki/spec/language/effects.md`: "An explicit
    /// empty value, `reaches none`, `crashes none`, `suspends false`
    /// or `blocks false`, promises the empty value and rejects any
    /// body or selection that violates it." False for an omitted
    /// clause, which on a private body requests inference.
    pub declares_no_crash_route: bool,
    pub suspends_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub blocks_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub lifetime_parameters: Vec<Identifier>,
    pub type_parameters: HandleSpan<crate::source_state::data::TypeParameter>,
    pub declared_type_equations: HandleSpan<DeclaredTypeEquation>,
    pub owned_data: HandleSpan<OwnedData>,
    pub satisfies: HandleSpan<TraitConformance>,
    pub conformance_bounds: Vec<GenericConformanceBound>,
    pub invokes: HandleSpan<AuthoredInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub suspend_modality: language_core::OperationalModality,
    pub block_modality: language_core::OperationalModality,
    pub contracts: HandleSpan<SignatureContract>,
    pub states: HandleSpan<State>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct DeclaredTypeEquation {
    pub parameter: TypeReferenceHandle,
    pub definition: TypeReferenceHandle,
}

impl Machine {
    /// A qualified header can name a module. Only resolved data
    /// attachment makes this a data-owned declaration.
    pub fn has_data_owner(&self) -> bool {
        self.attached_data_symbol.is_valid()
            || self.attached_data_application.is_valid()
            || self.generic_data_template.is_valid()
    }

    pub fn has_specialization_parameters(&self) -> bool {
        !self.type_parameters.is_empty() || !self.conformance_bounds.is_empty()
    }

    pub fn supplies_checked_body(&self) -> bool {
        match self.supply_mode {
            source_declarations::MachineSupplyMode::CheckedBody => true,
            source_declarations::MachineSupplyMode::Boundary => self.body_is_present,
            _ => false,
        }
    }

    pub fn has_bodyless_signature(&self) -> bool {
        !self.supplies_checked_body() && !self.body_is_present
    }

    pub fn symbol_spelling(&self) -> std::borrow::Cow<'_, str> {
        std::borrow::Cow::Borrowed(self.name.as_str())
    }
}

impl Default for Machine {
    fn default() -> Self {
        Self {
            lexical_region_origin: None,
            assembly_target_requirement:
                language_core::inline_assembly::AsmTargetApplicability::Any,
            symbol: SymbolHandle::invalid(),
            name: Identifier::default(),
            attached_data: None,
            attached_data_symbol: SymbolHandle::invalid(),
            attached_domain_symbol: SymbolHandle::invalid(),
            attached_data_application: TypeReferenceHandle::invalid(),
            generic_data_template: SymbolHandle::invalid(),
            spelling: None,
            is_public: false,
            interface_exposure: Default::default(),
            supply_mode: source_declarations::MachineSupplyMode::CheckedBody,
            purpose: MachinePurpose::Runtime,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            structural_type_equations_pending: false,
            termination_plan: source_declarations::MachineTerminationPlan::default(),
            service_reach_row: semantic_vocabulary::ServiceReachRowId::NULL,
            service_reach_is_installation_bound: false,
            admitted_same_stack_bytes: 0,
            declares_no_crash_route: false,
            suspends_keyword_source_spans: Vec::new(),
            blocks_keyword_source_spans: Vec::new(),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            declared_type_equations: HandleSpan::empty(),
            owned_data: HandleSpan::empty(),
            satisfies: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            invokes: HandleSpan::empty(),
            suspends: false,
            blocks: false,
            suspend_modality: language_core::OperationalModality::Never,
            block_modality: language_core::OperationalModality::Never,
            contracts: HandleSpan::empty(),
            states: HandleSpan::empty(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct GenericConformanceBound {
    pub binder: SymbolHandle,
    pub binder_name: Identifier,
    pub trait_symbol: SymbolHandle,
    pub trait_name: Identifier,
    pub lifetime_arguments: Vec<Identifier>,
    pub arguments: Vec<TypeReferenceHandle>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct OwnedData {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub type_reference: TypeReferenceHandle,
    pub initial_value: ExpressionHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TraitConformance {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub trait_lifetime_arguments: Vec<u32>,
    pub arguments: HandleSpan<crate::source_state::types::TypeReferenceHandle>,
    pub requirement: Option<Identifier>,
    pub requirement_symbol: SymbolHandle,
    pub requirement_source_span: Option<source_text::SourceSpan>,
    pub alias: Option<Identifier>,
    pub external_binding: Option<semantic_vocabulary::ExternalBindingId>,
    pub via_expression: crate::source_state::expression::ExpressionHandle,
    pub external_binding_source_span: Option<source_text::SourceSpan>,
}

#[derive(Debug, Clone, Copy)]
pub enum SatisfiedDeclaration<'program> {
    Trait {
        definition: &'program crate::source_state::trait_definition::TraitDefinition,
        requirement: &'program crate::source_state::signature::StateSignature,
    },
    TopLevelRequirement(&'program Machine),
    Operator(&'program crate::source_state::operator::OperatorDefinition),
}

impl SatisfiedDeclaration<'_> {
    pub fn symbol(self) -> SymbolHandle {
        match self {
            Self::Trait { requirement, .. } => requirement.symbol,
            Self::TopLevelRequirement(requirement) => requirement.symbol,
            Self::Operator(operator) => operator.symbol,
        }
    }
}

/// A selected generic implementation declares its overload before its type
/// parameters are replaced. Only the matching prepared application can use that
/// declaration's signature to distinguish its siblings.
fn overload_implementation_template<'program>(
    program: &'program crate::source_state::TypedTrees,
    machine: &'program Machine,
    edge: &TraitConformance,
) -> Option<&'program Machine> {
    let Some(crate::source_state::MachineInstantiation::Specialization(receipt)) =
        program.machine_instantiation(machine.symbol).ok()?
    else {
        return Some(machine);
    };
    let table = &program.expression_table;
    if !table.static_machine_application_is_valid(receipt.binding_application) {
        return None;
    }
    let actual = table.static_machine_application(receipt.binding_application);
    let Some(selected) = program.closed_requirement_application(actual.registration_operation)
    else {
        return Some(machine);
    };
    if selected.template != edge.requirement_symbol
        || program.specialization_binding_declaration(receipt).ok()? != receipt.template
    {
        return None;
    }
    program
        .require_closed_requirement_call_application(
            selected.signature.symbol,
            selected.application,
        )
        .ok()?;
    let template = program.machine_by_symbol(receipt.template)?;
    let mut declared = program
        .machine_trait_conformances(template)
        .iter()
        .filter(|candidate| {
            candidate.symbol == edge.symbol
                && candidate.requirement_symbol == selected.template
                && candidate.requirement == edge.requirement
        });
    declared.next()?;
    declared.next().is_none().then_some(template)
}

pub fn resolve_satisfied_declaration<'program>(
    program: &'program crate::source_state::TypedTrees,
    machine: &'program Machine,
    conformance: &'program TraitConformance,
) -> Option<SatisfiedDeclaration<'program>> {
    let requirement_name = conformance.requirement.as_ref()?;
    if let Some(definition) = program.trait_definition_by_symbol(conformance.symbol) {
        let mut named_iter = program
            .trait_machine_signatures(definition)
            .iter()
            .filter(|requirement| requirement.name == *requirement_name);
        let first = named_iter.next()?;
        let requirement = if let Some(second) = named_iter.next() {
            let header_machine = overload_implementation_template(program, machine, conformance)?;
            let entry = program.machine_states(header_machine).first()?;
            let implementation_dispatch = program.normalized_result_dispatch_set(entry.return_type);
            let mut matching = Vec::new();
            for candidate in [first, second].into_iter().chain(named_iter) {
                if program.normalized_result_dispatch_set(candidate.return_type)
                    == implementation_dispatch
                {
                    matching.push(candidate);
                }
            }
            let requirement = match matching.as_slice() {
                [only] => *only,
                _ => {
                    let mut exact = matching.into_iter().filter(|requirement| {
                        crate::source_state::callable_signature_shapes::realizes_signature(
                            program,
                            header_machine,
                            program.state_signature_type_parameters(requirement),
                            program.state_signature_parameters(requirement),
                            requirement.return_type,
                        )
                    });
                    let (Some(only), None) = (exact.next(), exact.next()) else {
                        return None;
                    };
                    only
                }
            };
            if header_machine.symbol != machine.symbol
                && requirement.symbol != conformance.requirement_symbol
            {
                return None;
            }
            requirement
        } else {
            program.machine_states(machine).first()?;
            first
        };
        return Some(SatisfiedDeclaration::Trait {
            definition,
            requirement,
        });
    }

    if !program
        .type_reference_handles(conformance.arguments)
        .is_empty()
    {
        return None;
    }
    // A requirement's name can denote several input/result-domain
    // overloads. Resolve its complete signature independently of any
    // token binding; named catalog calls use the same declaration.
    let path = format!("{}::{}", conformance.name, requirement_name);
    let matches = |symbol| {
        if let Some(requirement) = program.machine_by_symbol(symbol)
            && requirement.supply_mode
                == source_declarations::MachineSupplyMode::TopLevelRequirement
        {
            let Some(entry) = program.machine_states(requirement).first() else {
                return false;
            };
            return crate::source_state::callable_signature_shapes::realizes_signature(
                program,
                machine,
                program.machine_type_parameters(requirement),
                program.state_parameters(entry),
                entry.return_type,
            );
        }
        program
            .operator_definition_by_symbol(symbol)
            .is_some_and(|operator| {
                crate::source_state::callable_signature_shapes::realizes_signature(
                    program,
                    machine,
                    program.operator_type_parameters(operator),
                    program.operator_parameters(operator),
                    operator.return_type,
                )
            })
    };
    let selected = program
        .symbols
        .lookup_signature_free_top_level_from_source_matching(
            &path,
            &[symbols::SymbolKind::Machine, symbols::SymbolKind::Operator],
            conformance.requirement_source_span.unwrap_or_default(),
            matches,
        )
        .unique()?;
    if conformance.requirement_symbol.is_valid() && conformance.requirement_symbol != selected {
        return None;
    }
    if let Some(requirement) = program.machine_by_symbol(selected)
        && requirement.supply_mode == source_declarations::MachineSupplyMode::TopLevelRequirement
    {
        Some(SatisfiedDeclaration::TopLevelRequirement(requirement))
    } else {
        program
            .operator_definition_by_symbol(selected)
            .map(SatisfiedDeclaration::Operator)
    }
}
