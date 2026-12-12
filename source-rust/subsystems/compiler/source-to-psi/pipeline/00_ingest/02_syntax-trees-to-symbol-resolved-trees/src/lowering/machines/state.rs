/*
    Machine states: signatures, parameters, contracts, and bodies.

    Signature lowering covers invokes, service-reach names, and contracts,
    including outcome-specific contracts over a declared result sum whose
    symbols finalize after assignment. Bodies lower statement by statement
    into pending form. The guarded-arm rewrites in `statement` mint their
    continuation states here.
*/

mod lexical_inputs {
    /*
        One-shot lexical preparation for type operands.

        These are declaration construction records, not executable statements. They
        are never installed into a state's body, and the machine stays Deferred.
        Ordinary body lowering shares the local declaration constructor; symbol
        assignment shares its preceding-local scope and append-only allocation.
    */

    use crate::lowering::lowerer::Lowerer;
    use crate::lowering::type_reference::lower_type_reference_handle;
    use crate::source_resolved::{
        state::State,
        statement::{LocalData, LocalDataStorage, Statement},
        types::TypeReference,
    };
    use arena::Handle;

    use diagnostics::Diagnostic;
    use symbols::SymbolHandle;
    use syntax_trees::{self as syntax, SyntaxTrees};

    pub(crate) struct StateLexicalInputs {
        pub(crate) machine: SymbolHandle,
        pub(crate) state: Handle<State>,
        pub(crate) locals: Vec<Statement>,
        /* Each input sees only the authored locals preceding its statement. */
        pub(crate) types: Vec<(usize, TypeReference)>,
    }

    pub(crate) fn lower_local_declaration(
        lowerer: &mut Lowerer,
        syntax: &SyntaxTrees,
        local: &syntax::statement::TableLocalData,
    ) -> Result<LocalData, Diagnostic> {
        let type_reference = if local.type_reference.is_valid() {
            lower_type_reference_handle(lowerer, syntax, local.type_reference)?
        } else {
            TypeReference::Unit
        };
        /*
            A record pattern's roster keeps its authored spellings here.
            Each entry receives its field once the subject's type is known,
            in typed preparation, so no entry is resolved by this stage.
        */
        let pattern_fields = if local.pattern_fields.is_empty() {
            arena::HandleSpan::empty()
        } else {
            let roster = syntax
                .expressions
                .match_fields(local.pattern_fields)
                .iter()
                .map(|field| {
                    use crate::source_resolved::expression::{MatchFieldAction, TableMatchField};
                    TableMatchField {
                        component: field.component,
                        selector: field.selector,
                        member: crate::lowering::name::lower_name(syntax, &field.member),
                        field_symbol: SymbolHandle::invalid(),
                        action: match &field.action {
                            syntax::expression::MatchFieldAction::Bind(binding) => {
                                MatchFieldAction::Bind(crate::lowering::name::lower_name(
                                    syntax, binding,
                                ))
                            }
                            syntax::expression::MatchFieldAction::Waive
                            | syntax::expression::MatchFieldAction::Equal(_) => {
                                MatchFieldAction::Waive
                            }
                        },
                    }
                })
                .collect::<Vec<_>>();
            lowerer
                .symbol_resolved_trees
                .tables
                .bodies
                .expressions
                .insert_match_fields(roster)
        };
        Ok(LocalData {
            symbol: SymbolHandle::invalid(),
            name: crate::lowering::name::lower_name(syntax, &local.name),
            storage: LocalDataStorage {
                role: local.role,
                type_reference,
                initial_value: crate::source_resolved::expression::ExpressionHandle::invalid(),
                is_mutable: local.is_mutable,
                type_is_inferred: !local.type_reference.is_valid(),
                is_operand_capture: false,
                relevance: local.relevance,
                pattern_fields,
            },
        })
    }
}
pub(crate) use lexical_inputs::{StateLexicalInputs, lower_local_declaration};

use crate::lowering::domain::lower_proof_facts;
use crate::lowering::lowerer::Lowerer;
use crate::lowering::name::lower_names;
use crate::lowering::statement::lower_statement_handle;
use crate::lowering::type_reference::lower_type_reference_handle;
use crate::source_resolved::data::DataMember;
use crate::source_resolved::signature::{
    CrashCause, NativeCallbackParameter, SignatureContract, SignatureContractKind, StateParameter,
    StateSignature, StateSignatureStorage,
};
use crate::source_resolved::state::State;
use crate::source_resolved::statement::Statement;
use crate::source_resolved::types::TypeReference;
use crate::tables::syntax_items;
use arena::{Handle, HandleSpan};
use diagnostics::Diagnostic;
use std::mem::replace;
use symbols::SymbolHandle;
use syntax::identifier::Identifier;
use syntax::item::CapabilityContract;
use syntax::item::CapabilityContractKind;
use syntax::item::NativeCallbackParameterNode;
use syntax::item::StateParameterHandle;
use syntax::item::TypeParameter;
use syntax::operator_spelling::OperatorSpelling;
use syntax::statement::StatementHandle;
use syntax::statement::StatementNode;
use syntax::types::TypeReferenceHandle;
use syntax_trees::{self as syntax, SyntaxTrees};

pub(crate) fn lower_state_node(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    state: &syntax::item::State,
    public_signature: bool,
) -> Result<State, Diagnostic> {
    lower_state_parts(
        lowerer,
        syntax_trees,
        &state.name,
        state.parameters,
        state.return_type,
        state.contracts,
        state.statements,
        public_signature,
    )
}

fn lower_state_parts(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    name: &Identifier,
    parameters: HandleSpan<StateParameterHandle>,
    return_type_handle: TypeReferenceHandle,
    contracts: HandleSpan<CapabilityContract>,
    statements: arena::HandleSpan<StatementHandle>,
    public_signature: bool,
) -> Result<State, Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
    let exposure = if public_signature {
        AuthoredDeclarationSelectionExposure::PublicInterface
    } else {
        AuthoredDeclarationSelectionExposure::PrivateImplementation
    };
    let (parameters, return_type) =
        lowerer.with_authored_expression_exposure(exposure, |lowerer| {
            let parameters = lower_state_parameters(lowerer, syntax_trees, parameters)?;
            let return_type = return_type_handle
                .is_valid()
                .then(|| lower_type_reference_handle(lowerer, syntax_trees, return_type_handle))
                .transpose()?;
            Ok::<_, Diagnostic>((parameters, return_type))
        })?;
    let mut state = State::header(
        crate::lowering::name::lower_name(syntax_trees, name),
        parameters,
        return_type,
    );
    if !contracts.is_empty() {
        state.contracts = with_state_scope(lowerer, &state, |lowerer| {
            lower_signature_contracts(lowerer, syntax_trees, contracts)
        })?;
    }
    if !lowerer.defer_machine_bodies {
        let body = lower_state_body(lowerer, syntax_trees, &state, statements)?;
        state.set_construction_statements(body);
    }
    Ok(state)
}

/*
    Complete statements under their already indexed signature. The caller owns
    the pending syntax and only publishes the machine as Complete afterwards.
*/
pub(crate) fn lower_state_body(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    declaration: &State,
    statements: HandleSpan<StatementHandle>,
) -> Result<HandleSpan<Statement>, Diagnostic> {
    if statements.is_empty() {
        return Ok(HandleSpan::empty());
    }
    with_state_scope(lowerer, declaration, |lowerer| {
        lower_state_statements(lowerer, syntax, statements)
    })
}

pub(crate) fn lower_state_body_by_handle(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    state_handle: Handle<State>,
    statements: HandleSpan<StatementHandle>,
) -> Result<HandleSpan<Statement>, Diagnostic> {
    if statements.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let state = lowerer.symbol_resolved_trees.machine_state(state_handle);
    let name = state.name.as_str().to_owned();
    let parameters = state.parameters;
    with_state_scope_parts(lowerer, name, parameters, |lowerer| {
        lower_state_statements(lowerer, syntax, statements)
    })
}

/*
    Signatures and statements read the same declared parameter scope.
    Restore the previous scope on both success and failure; completing one state
    must not change how a later state's body or generated continuation is lowered.
*/
fn with_state_scope<T>(
    lowerer: &mut Lowerer,
    state: &State,
    operation: impl FnOnce(&mut Lowerer) -> Result<T, Diagnostic>,
) -> Result<T, Diagnostic> {
    with_state_scope_parts(
        lowerer,
        state.name.as_str().to_owned(),
        state.parameters,
        operation,
    )
}

fn with_state_scope_parts<T>(
    lowerer: &mut Lowerer,
    state_name: String,
    parameters: HandleSpan<StateParameter>,
    operation: impl FnOnce(&mut Lowerer) -> Result<T, Diagnostic>,
) -> Result<T, Diagnostic> {
    let previous_name = lowerer.current_state_name.replace(state_name);
    let reference_parameters = if lowerer
        .machine_body
        .as_ref()
        .is_some_and(|scope| scope.is_boundary)
    {
        reference_struct_parameter_names(lowerer, &parameters)
    } else {
        Vec::new()
    };
    let previous_references = replace(
        &mut lowerer.reference_struct_parameters,
        reference_parameters,
    );
    let result = operation(lowerer);
    lowerer.current_state_name = previous_name;
    lowerer.reference_struct_parameters = previous_references;
    result
}

pub(crate) fn lower_state_signature_node(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    signature: &syntax::item::StateSignature,
) -> Result<LoweredStateSignature, Diagnostic> {
    lower_state_signature_parts(
        lowerer,
        syntax_trees,
        StateSignatureParts {
            name: &signature.name,
            spelling: signature.spelling,
            lifetime_parameters: &signature.lifetime_parameters,
            type_parameters: signature.type_parameters,
            conformance_bounds: &signature.conformance_bounds,
            parameters: signature.parameters,
            native_callback_parameters: &signature.native_callback_parameters,
            return_type_handle: signature.return_type,
            is_default: signature.default_body.is_some(),
            service_reach_is_installation_bound: signature.service_reach_is_installation_bound,
            service_reach_keyword_source_spans: &signature.service_reach_keyword_source_spans,
            service_reaches: signature.service_reaches,
            invokes: signature.invokes,
            suspends_keyword_source_spans: &signature.suspends_keyword_source_spans,
            blocks_keyword_source_spans: &signature.blocks_keyword_source_spans,
            suspends: signature.suspends,
            blocks: signature.blocks,
            suspend_modality: signature.suspend_modality,
            block_modality: signature.block_modality,
            admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
            contracts: signature.contracts,
            terminates_guarantee: signature.terminates_guarantee,
            contract_axes: signature.contract_axes,
        },
    )
}

/*
    The authored parts of one state or structural machine-parameter signature,
    borrowed from its syntax node.
*/
#[derive(Debug)]
pub(crate) struct StateSignatureParts<'a> {
    pub(crate) name: &'a Identifier,
    pub(crate) spelling: Option<OperatorSpelling>,
    pub(crate) lifetime_parameters: &'a [Identifier],
    pub(crate) type_parameters: HandleSpan<TypeParameter>,
    pub(crate) conformance_bounds: &'a [syntax::item::GenericConformanceBound],
    pub(crate) parameters: HandleSpan<StateParameterHandle>,
    pub(crate) native_callback_parameters: &'a [NativeCallbackParameterNode],
    pub(crate) return_type_handle: TypeReferenceHandle,
    pub(crate) is_default: bool,
    pub(crate) service_reach_is_installation_bound: bool,
    pub(crate) service_reach_keyword_source_spans: &'a [source_text::SourceSpan],
    pub(crate) service_reaches: HandleSpan<syntax::types::TypeReferenceHandle>,
    pub(crate) invokes: HandleSpan<syntax::types::TypeReferenceHandle>,
    pub(crate) suspends_keyword_source_spans: &'a [source_text::SourceSpan],
    pub(crate) blocks_keyword_source_spans: &'a [source_text::SourceSpan],
    pub(crate) suspends: bool,
    pub(crate) blocks: bool,
    pub(crate) suspend_modality: language_core::OperationalModality,
    pub(crate) block_modality: language_core::OperationalModality,
    pub(crate) admitted_same_stack_bytes: u64,
    pub(crate) contracts: HandleSpan<CapabilityContract>,
    pub(crate) terminates_guarantee: bool,
    pub(crate) contract_axes: language_core::CallableContractAxes,
}

pub(crate) fn lower_state_signature_parts(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    inputs: StateSignatureParts<'_>,
) -> Result<LoweredStateSignature, Diagnostic> {
    let scope = lowerer.runtime_callable_scopes.begin(None);
    let result = lower_state_signature_contents(lowerer, syntax_trees, inputs, scope);
    lowerer.runtime_callable_scopes.end(scope);
    result
}

fn lower_state_signature_contents(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    inputs: StateSignatureParts<'_>,
    callable_scope: crate::names::runtime_callable_scopes::CallableScopeHandle,
) -> Result<LoweredStateSignature, Diagnostic> {
    let StateSignatureParts {
        name,
        spelling,
        lifetime_parameters,
        type_parameters,
        conformance_bounds,
        parameters,
        native_callback_parameters,
        return_type_handle,
        is_default,
        service_reach_is_installation_bound,
        service_reach_keyword_source_spans,
        service_reaches,
        invokes,
        suspends_keyword_source_spans,
        blocks_keyword_source_spans,
        suspends,
        blocks,
        suspend_modality,
        block_modality,
        admitted_same_stack_bytes,
        contracts,
        terminates_guarantee,
        contract_axes,
    } = inputs;
    let type_parameters =
        crate::lowering::data::lower_type_parameters(lowerer, syntax_trees, type_parameters)?;
    let conformance_bounds = crate::lowering::machine::lower_generic_conformance_bounds(
        lowerer,
        syntax_trees,
        conformance_bounds,
    )?;
    let parameters = lower_state_parameters(lowerer, syntax_trees, parameters)?;
    let return_type = return_type_handle
        .is_valid()
        .then(|| lower_type_reference_handle(lowerer, syntax_trees, return_type_handle))
        .transpose()?;
    let service_reaches = lower_effect_references(lowerer, syntax_trees, service_reaches)?;
    let invokes = lower_signature_invokes(lowerer, syntax_trees, invokes)?;
    let contracts = lower_signature_contracts(lowerer, syntax_trees, contracts)?;

    Ok(LoweredStateSignature {
        callable_scope,
        signature: StateSignature {
            symbol: SymbolHandle::invalid(),
            name: crate::lowering::name::lower_name(syntax_trees, name),
            storage: StateSignatureStorage {
                spelling,
                lifetime_parameters: lower_names(syntax_trees, lifetime_parameters),
                type_parameters,
                conformance_bounds,
                is_default,
                parameters,
                native_callback_parameters: native_callback_parameters
                    .iter()
                    .map(|parameter| NativeCallbackParameter {
                        name: crate::lowering::name::lower_name(syntax_trees, &parameter.name),
                        binder: crate::lowering::name::lower_name(syntax_trees, &parameter.binder),
                        native_ordinal: parameter.native_ordinal,
                    })
                    .collect(),
                return_type,
                invokes,
                service_reach_row: semantic_vocabulary::ServiceReachRowId::NULL,
                service_reach_is_installation_bound,
                suspends_keyword_source_spans: suspends_keyword_source_spans.to_vec(),
                blocks_keyword_source_spans: blocks_keyword_source_spans.to_vec(),
                suspends,
                blocks,
                suspend_modality,
                block_modality,
                admitted_same_stack_bytes,
                contracts,
                terminates_guarantee,
                contract_axes,
            },
        },
        service_reach_keyword_source_spans: service_reach_keyword_source_spans.to_vec(),
        service_reaches,
    })
}

pub(crate) struct LoweredStateSignature {
    pub(crate) callable_scope: crate::names::runtime_callable_scopes::CallableScopeHandle,
    pub(crate) signature: StateSignature,
    pub(crate) service_reach_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub(crate) service_reaches: Vec<crate::source_resolved::trait_definition::TraitRequirement>,
}

pub(crate) fn lower_signature_invokes(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    invokes: HandleSpan<syntax::types::TypeReferenceHandle>,
) -> Result<HandleSpan<crate::source_resolved::signature::InvocationReference>, Diagnostic> {
    if invokes.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let mut span = HandleSpan::empty();
    for &member in syntax_trees.type_references.type_reference_handles(invokes) {
        let reference = crate::lowering::trait_definition::lower_trait_requirement_node(
            lowerer,
            syntax_trees,
            member,
        )?;
        lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .signature_invokes
            .append_to_span(
                &mut span,
                crate::source_resolved::signature::InvocationReference::Name(reference),
            );
    }
    Ok(span)
}

pub(crate) fn lower_effect_references(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    members: HandleSpan<syntax::types::TypeReferenceHandle>,
) -> Result<Vec<crate::source_resolved::trait_definition::TraitRequirement>, Diagnostic> {
    if members.is_empty() {
        return Ok(Vec::new());
    }
    let handles = syntax_trees.type_references.type_reference_handles(members);
    let mut lowered = Vec::with_capacity(handles.len());
    for &member in handles {
        lowered.push(
            crate::lowering::trait_definition::lower_trait_requirement_node(
                lowerer,
                syntax_trees,
                member,
            )?,
        );
    }
    Ok(lowered)
}

pub(crate) fn lower_signature_contracts(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    contracts: HandleSpan<CapabilityContract>,
) -> Result<HandleSpan<SignatureContract>, Diagnostic> {
    lower_signature_contracts_with_result_sum(lowerer, syntax_trees, contracts, None)
}

pub(crate) fn lower_machine_signature_contracts(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    contracts: HandleSpan<CapabilityContract>,
    states: HandleSpan<Handle<crate::source_resolved::state::State>>,
) -> Result<HandleSpan<SignatureContract>, Diagnostic> {
    if contracts.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let has_outcome_rows = syntax_items(syntax_trees)
        .capability_contracts(contracts)
        .iter()
        .any(|contract| {
            matches!(
                &contract.kind,
                CapabilityContractKind::EnsuresForResultCase { .. }
            )
        });
    if !has_outcome_rows {
        return lower_signature_contracts_with_result_sum(lowerer, syntax_trees, contracts, None);
    }

    let root_state = lowerer
        .symbol_resolved_trees
        .machine_state_handles(states)
        .first()
        .copied()
        .map(|handle| lowerer.symbol_resolved_trees.machine_state(handle))
        .ok_or_else(|| {
            Diagnostic::error("outcome-specific ensures requires a machine result state")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidOutcomeEnsures)
        })?;
    let result_data_name = match root_state.return_type.as_ref() {
        Some(TypeReference::Named { name, .. }) => name,
        Some(TypeReference::Generic(generic)) => &generic.base_name,
        _ => {
            return Err(Diagnostic::error(
                "outcome-specific `ensures` requires a named sum result type",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidOutcomeEnsures));
        }
    };
    let data = lowerer
        .symbol_resolved_trees
        .data_definitions
        .iter()
        .filter(|data| {
            data.name.as_str() == result_data_name.as_str()
                && lowerer.source_reference_can_see_declaration(
                    result_data_name.source_span(),
                    data.name.source_span(),
                )
        })
        .min_by_key(|data| {
            data.name.source_span().source_id != result_data_name.source_span().source_id
        })
        .ok_or_else(|| {
            Diagnostic::error(
                "outcome-specific ensures result does not resolve to a declared data sum",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidOutcomeEnsures)
        })?;
    let variants = lowerer
        .symbol_resolved_trees
        .data_members(data.members)
        .iter()
        .filter_map(|member| match member {
            DataMember::Variant(variant) => Some(variant.name.to_string()),
            DataMember::Field(_) => None,
        })
        .collect::<Vec<_>>();
    if variants.is_empty() {
        return Err(Diagnostic::error(format!(
            "outcome-specific ensures requires a sum result; `{}` declares no cases",
            data.name
        ))
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidOutcomeEnsures));
    }
    let result_sum = ResultSumContractContext {
        data_name: data.name.to_string(),
        variants,
    };
    lower_signature_contracts_with_result_sum(lowerer, syntax_trees, contracts, Some(&result_sum))
}

struct ResultSumContractContext {
    data_name: String,
    variants: Vec<String>,
}

fn lower_signature_contracts_with_result_sum(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    contracts: HandleSpan<CapabilityContract>,
    result_sum: Option<&ResultSumContractContext>,
) -> Result<HandleSpan<SignatureContract>, Diagnostic> {
    if contracts.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let mut span = HandleSpan::empty();

    for contract in syntax_trees.items.capability_contracts(contracts) {
        let (kind, pending_outcome) = match &contract.kind {
            CapabilityContractKind::Requires => (SignatureContractKind::Requires, None),
            CapabilityContractKind::Ensures => (SignatureContractKind::Ensures, None),
            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                let Some(result_sum) = result_sum else {
                    return Err(Diagnostic::error(
                        "outcome-specific `ensures` is only allowed on a top-level machine result",
                    )
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidOutcomeEnsures));
                };
                let members = syntax_trees.items.identifier_path_members(*result_case);
                let [result_name, case_name] = members else {
                    return Err(Diagnostic::error(
                        "outcome-specific ensures requires the exact path `Result::Case`",
                    )
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidOutcomeEnsures));
                };
                if result_name.as_str(syntax_trees) != result_sum.data_name.as_str() {
                    return Err(Diagnostic::error(format!(
                        "outcome-specific ensures case `{result_name}::{case_name}` does not belong to declared result sum `{}`",
                        result_sum.data_name,
                        result_name = result_name.as_str(syntax_trees),
                        case_name = case_name.as_str(syntax_trees)
                    ))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidOutcomeEnsures));
                }
                let result_case_name = result_sum
                .variants
                .iter()
                .find(|name| name.as_str() == case_name.as_str(syntax_trees))
                .cloned()
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "outcome-specific ensures names unknown case `{case_name}` of declared result sum `{}`",
                        result_sum.data_name
                    , case_name = case_name.as_str(syntax_trees)))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidOutcomeEnsures)
                })?;
                (
                    SignatureContractKind::EnsuresForResultCase {
                        result_data: symbols::SymbolHandle::invalid(),
                        result_case: symbols::SymbolHandle::invalid(),
                    },
                    Some((
                        result_sum.data_name.clone(),
                        result_name.source_span(),
                        result_case_name,
                    )),
                )
            }
            CapabilityContractKind::Crashes { cause, modality } => (
                SignatureContractKind::Crashes {
                    cause: match cause {
                        syntax::item::CrashCause::Trap => CrashCause::Trap,
                        syntax::item::CrashCause::Abort => CrashCause::Abort,
                    },
                    modality: *modality,
                },
                None,
            ),
        };
        let facts = lower_proof_facts(lowerer, syntax_trees, contract.facts)?;
        let handle = lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .signature_contracts
            .append_to_span(
                &mut span,
                SignatureContract {
                    kind,
                    keyword_source_span: contract.keyword_source_span,
                    binding: contract
                        .binding
                        .as_ref()
                        .map(|name| crate::lowering::name::lower_name(syntax_trees, name)),
                    facts,
                },
            );
        if let Some((result_data_name, result_data_source_span, result_case_name)) = pending_outcome
        {
            lowerer.pending_outcome_specific_contracts.push(
                crate::lowering::lowerer::PendingOutcomeSpecificContract {
                    contract: handle,
                    result_data_name,
                    result_data_source_span,
                    result_case_name,
                },
            );
        }
    }

    Ok(span)
}

fn lower_state_statements(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    statements: HandleSpan<StatementHandle>,
) -> Result<HandleSpan<Statement>, Diagnostic> {
    if statements.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let source_statements = syntax_trees.items.statements(statements);
    let mut pending: Vec<Statement> = Vec::with_capacity(source_statements.len());
    let mut run_start: Option<usize> = None;
    let track_origins = lowerer.equation_sources.is_some();
    let mut statement_origins = Vec::new();

    for statement in source_statements {
        lower_statement_into_pending(
            lowerer,
            syntax_trees,
            *statement,
            &mut pending,
            &mut run_start,
            track_origins.then_some(&mut statement_origins),
        )?;
    }

    let mut span = HandleSpan::empty();
    let mut origin_cursor = 0usize;
    for (index, lowered) in pending.into_iter().enumerate() {
        let handle = lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .state_statements
            .append_to_span(&mut span, lowered);
        if let Some(sources) = &mut lowerer.equation_sources {
            while origin_cursor < statement_origins.len()
                && statement_origins[origin_cursor].0 < index
            {
                origin_cursor += 1;
            }
            if let Some(&(offset, original)) = statement_origins.get(origin_cursor)
                && offset == index
            {
                sources.statements.push((original, handle));
            }
        }
    }
    Ok(span)
}

fn lower_statement_into_pending(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    statement: StatementHandle,
    pending: &mut Vec<Statement>,
    run_start: &mut Option<usize>,
    mut statement_origins: Option<&mut Vec<(usize, StatementHandle)>>,
) -> Result<(), Diagnostic> {
    let has_preceding_transition = run_start.is_some();
    let mut lowered = lower_statement_handle(
        lowerer,
        syntax_trees,
        statement,
        pending.len(),
        has_preceding_transition,
    )?;
    let ends_in_transition = matches!(lowered.last(), Some(Statement::Transition(_)));
    if ends_in_transition {
        let lets_count = lowered.len() - 1;
        match *run_start {
            Some(start) if lets_count > 0 => {
                if let Some(origins) = statement_origins.as_deref_mut() {
                    for (offset, _) in origins.iter_mut() {
                        if *offset >= start {
                            *offset += lets_count;
                        }
                    }
                }
                let transition = lowered.pop().expect("transition chunk is non-empty");
                pending.splice(start..start, lowered);
                pending.push(transition);
            }
            _ => {
                if run_start.is_none() {
                    *run_start = Some(pending.len() + lets_count);
                }
                pending.extend(lowered);
            }
        }
    } else {
        pending.extend(lowered);
        *run_start = None;
    }

    match syntax_trees.statements.statement(statement) {
        StatementNode::Transition(transition) if transition.ends_dispatch => {
            *run_start = None;
        }
        StatementNode::Call(_) | StatementNode::LocalData(_) => {
            if let Some(origins) = statement_origins {
                origins.push((pending.len() - 1, statement));
            }
        }
        _ => {}
    }
    Ok(())
}

pub(crate) fn lower_state_parameters(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    parameters: HandleSpan<StateParameterHandle>,
) -> Result<HandleSpan<StateParameter>, Diagnostic> {
    if parameters.is_empty() {
        return Ok(HandleSpan::empty());
    }
    let mut span = HandleSpan::empty();

    for parameter in syntax_trees.items.state_parameters(parameters) {
        let syntax_parameter = syntax_items(syntax_trees).state_parameter(*parameter);
        let authored_type = syntax_parameter.type_reference;
        let parameter = lower_state_parameter_node(lowerer, syntax_trees, syntax_parameter)?;
        let handle = lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .state_parameters
            .append_to_span(&mut span, parameter);
        if let Some(sources) = &mut lowerer.equation_sources {
            sources.declared_types.push((
                crate::declarations::machine_equations::DeclaredTypeOrigin::Parameter(handle),
                authored_type,
            ));
        }
    }

    Ok(span)
}

pub(crate) fn lower_state_parameter(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    parameter: StateParameterHandle,
) -> Result<StateParameter, Diagnostic> {
    lower_state_parameter_node(
        lowerer,
        syntax_trees,
        syntax_trees.items.state_parameter(parameter),
    )
}

fn lower_state_parameter_node(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    parameter: &syntax::item::StateParameterNode,
) -> Result<StateParameter, Diagnostic> {
    Ok(StateParameter {
        symbol: SymbolHandle::invalid(),
        name: crate::lowering::name::lower_name(syntax_trees, &parameter.name),
        type_reference: lower_type_reference_handle(
            lowerer,
            syntax_trees,
            parameter.type_reference,
        )?,
        is_const: parameter.is_const,
        is_mutable: parameter.is_mutable,
        relevance: parameter.relevance,
    })
}

/*
    The names of parameters declared as a SHARED reference to a NAMED type
    (`table: @EfiSystemTable`) -- the shapes whose member reads must deref the
    pointer slot rather than fold flat.
*/
fn reference_struct_parameter_names(
    lowerer: &Lowerer,
    parameters: &HandleSpan<crate::source_resolved::signature::StateParameter>,
) -> Vec<String> {
    lowerer
        .symbol_resolved_trees
        .state_parameters(*parameters)
        .iter()
        .filter_map(|parameter| {
            let TypeReference::Reference(reference) = &parameter.type_reference else {
                return None;
            };
            if reference.access.is_exclusive() {
                return None;
            }
            matches!(
                lowerer
                    .symbol_resolved_trees
                    .child_type_reference(reference.referee),
                TypeReference::Named { .. }
            )
            .then(|| parameter.name.as_str().to_string())
        })
        .collect()
}
