//! Source-free context abstraction for selection publication, isolating
//! `FrozenTypedTrees` expression, statement, type-reference, and package-opening
//! reads from `declarations`, `package_callables`, and `questions`.

use super::declarations::intrinsic_identity;
use super::{package_callables, refused, refused_with};
use crate::source_state::callable_values::RuntimeCallableContractHandle;
use crate::source_state::{FrozenTypedTrees, TypedTrees};
use diagnostics::Diagnostic;
use lowered_source_publication::selection_questions::RawDesignationInput;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use semantic_vocabulary::{ContractId, MachineId, PackageKeyIdentity};
use std::path::PathBuf;
use symbols::{SymbolHandle, SymbolKind};
use terminal_psi::TerminalModule;

/// Source-free metadata about the file declaring a symbol.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectionSourceFileMetadata {
    pub dependency_scope: source_provenance::DependencyScope,
    pub package_identity: Option<PackageKeyIdentity>,
    pub path: PathBuf,
}

/// Source-free summary of an invocation's source expression or statement node.
#[derive(Debug, Clone)]
pub enum InvocationNodeSummary {
    Cast {
        numeric_conversion: Option<numerics::intrinsics::NumericIntrinsic>,
    },
    Call {
        runtime_contract_identity: Option<Result<String, String>>,
        static_machine_parameter: SymbolHandle,
        static_requirement_dispatch: Option<(SymbolHandle, SymbolHandle)>,
        source_target: SymbolHandle,
    },
}

/// Request to validate a trait-requirement call against its source call site.
pub struct RequirementCallValidationRequest<'a> {
    pub module: &'a TerminalModule,
    pub elaboration: &'a terminal_check_tables::program::Elaboration,
    pub source: crate::source_state::SourceCallCorrespondence,
    pub required: ContractId,
    pub body: MachineId,
    pub target_symbol: SymbolHandle,
    pub selection: &'a terminal_check_tables::program::Selected,
}

/// Validated source metadata for a carrier cleanup binding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ValidatedCleanupSummary {
    pub registered: SymbolHandle,
    pub occurrence_ordinal: u64,
    pub partition_ordinal: Option<u64>,
}

/// Source context for selection publication (`declarations`, `package_callables`,
/// and `questions`), decoupling Stage 07 selection logic from direct
/// `FrozenTypedTrees` AST-table walks.
pub trait SelectionSourceContext {
    fn symbol_arena_len(&self) -> usize;
    fn is_valid_symbol(&self, symbol: SymbolHandle) -> bool;
    fn symbol_kind(&self, symbol: SymbolHandle) -> SymbolKind;
    fn symbol_parent(&self, symbol: SymbolHandle) -> SymbolHandle;
    fn symbol_generated_from(&self, symbol: SymbolHandle) -> SymbolHandle;
    fn symbol_name(&self, symbol: SymbolHandle) -> &str;
    fn symbol_display_path(&self, symbol: SymbolHandle) -> String;
    fn symbol_provenance_source_span(
        &self,
        symbol: SymbolHandle,
    ) -> Option<source_text::SourceSpan>;
    fn source_file_metadata(
        &self,
        span: source_text::SourceSpan,
    ) -> Option<SelectionSourceFileMetadata>;
    fn source_map(&self) -> Option<std::sync::Arc<crate::source_inputs::SourceMap>>;

    fn declaring_trait_of_signature(&self, symbol: SymbolHandle) -> Option<SymbolHandle>;
    fn runtime_callable_contract_entries(
        &self,
    ) -> Vec<(SymbolHandle, RuntimeCallableContractHandle)>;
    fn callable_contract_identity(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Result<String, String>;
    fn runtime_callable_contract_lexical_owner(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> SymbolHandle;
    fn package_callable_bindings(
        &self,
    ) -> Result<Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>, Diagnostic>;
    fn package_witness_scopes(&self) -> Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>;
    fn declaration_custody(&self, symbol: SymbolHandle) -> Result<DeclarationCustody, String>;
    fn normalized_hermetic_symbol_identity(&self, symbol: SymbolHandle) -> Result<String, String>;
    fn unique_machine_by_entry_state(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<SymbolHandle>, Diagnostic>;
    fn is_proof_parameter(&self, symbol: SymbolHandle) -> bool;
    fn machine_contains_state(&self, machine: SymbolHandle, state: SymbolHandle) -> bool;
    fn owned_conformance_realization_owner(&self, symbol: SymbolHandle) -> Option<SymbolHandle>;
    fn executable_application_template(&self, symbol: SymbolHandle) -> Option<SymbolHandle>;
    fn closed_requirement_application_template(&self, symbol: SymbolHandle)
    -> Option<SymbolHandle>;
    fn builtin_intrinsic_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic>;

    fn classify_invocation_node(
        &self,
        node: crate::source_state::SourceNode,
    ) -> Result<InvocationNodeSummary, Diagnostic>;
    fn check_cast_target_boundary(
        &self,
        selected: SymbolHandle,
        expected: numerics::intrinsics::NumericIntrinsic,
    ) -> bool;
    fn validate_requirement_call(
        &self,
        request: RequirementCallValidationRequest<'_>,
    ) -> Result<SymbolHandle, Diagnostic>;
    fn validate_cleanup_binding(
        &self,
        record: &crate::source_state::SourceRecordCorrespondence,
    ) -> Result<ValidatedCleanupSummary, Diagnostic>;
    fn is_machine_value_expression(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool;
    fn has_build_selection_inputs(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<bool, Diagnostic>;
    fn authored_selection_partition(
        &self,
        occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    ) -> Result<Option<u64>, Diagnostic>;
    fn runtime_call_contract_identity(
        &self,
        binding: crate::source_state::callable_values::RuntimeCallBinding,
    ) -> Result<String, Diagnostic>;
    fn compute_product_designation_digests(
        &self,
        owner_identity: &str,
        raw_lexical_owner: SymbolHandle,
        raw_occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        input: RawDesignationInput,
    ) -> Result<([u8; 32], Option<[u8; 32]>), Diagnostic>;
}

impl<T: SelectionSourceContext + ?Sized> SelectionSourceContext for std::sync::Arc<T> {
    fn symbol_arena_len(&self) -> usize {
        (**self).symbol_arena_len()
    }

    fn is_valid_symbol(&self, symbol: SymbolHandle) -> bool {
        (**self).is_valid_symbol(symbol)
    }

    fn symbol_kind(&self, symbol: SymbolHandle) -> SymbolKind {
        (**self).symbol_kind(symbol)
    }

    fn symbol_parent(&self, symbol: SymbolHandle) -> SymbolHandle {
        (**self).symbol_parent(symbol)
    }

    fn symbol_generated_from(&self, symbol: SymbolHandle) -> SymbolHandle {
        (**self).symbol_generated_from(symbol)
    }

    fn symbol_name(&self, symbol: SymbolHandle) -> &str {
        (**self).symbol_name(symbol)
    }

    fn symbol_display_path(&self, symbol: SymbolHandle) -> String {
        (**self).symbol_display_path(symbol)
    }

    fn symbol_provenance_source_span(
        &self,
        symbol: SymbolHandle,
    ) -> Option<source_text::SourceSpan> {
        (**self).symbol_provenance_source_span(symbol)
    }

    fn source_file_metadata(
        &self,
        span: source_text::SourceSpan,
    ) -> Option<SelectionSourceFileMetadata> {
        (**self).source_file_metadata(span)
    }

    fn source_map(&self) -> Option<std::sync::Arc<crate::source_inputs::SourceMap>> {
        (**self).source_map()
    }

    fn declaring_trait_of_signature(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        (**self).declaring_trait_of_signature(symbol)
    }

    fn runtime_callable_contract_entries(
        &self,
    ) -> Vec<(SymbolHandle, RuntimeCallableContractHandle)> {
        (**self).runtime_callable_contract_entries()
    }

    fn callable_contract_identity(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Result<String, String> {
        (**self).callable_contract_identity(contract)
    }

    fn runtime_callable_contract_lexical_owner(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> SymbolHandle {
        (**self).runtime_callable_contract_lexical_owner(contract)
    }

    fn package_callable_bindings(
        &self,
    ) -> Result<Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>, Diagnostic> {
        (**self).package_callable_bindings()
    }

    fn package_witness_scopes(&self) -> Vec<(SymbolHandle, SymbolHandle, SymbolHandle)> {
        (**self).package_witness_scopes()
    }

    fn declaration_custody(&self, symbol: SymbolHandle) -> Result<DeclarationCustody, String> {
        (**self).declaration_custody(symbol)
    }

    fn normalized_hermetic_symbol_identity(&self, symbol: SymbolHandle) -> Result<String, String> {
        (**self).normalized_hermetic_symbol_identity(symbol)
    }

    fn unique_machine_by_entry_state(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<SymbolHandle>, Diagnostic> {
        (**self).unique_machine_by_entry_state(symbol)
    }

    fn is_proof_parameter(&self, symbol: SymbolHandle) -> bool {
        (**self).is_proof_parameter(symbol)
    }

    fn machine_contains_state(&self, machine: SymbolHandle, state: SymbolHandle) -> bool {
        (**self).machine_contains_state(machine, state)
    }

    fn owned_conformance_realization_owner(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        (**self).owned_conformance_realization_owner(symbol)
    }

    fn executable_application_template(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        (**self).executable_application_template(symbol)
    }

    fn closed_requirement_application_template(
        &self,
        symbol: SymbolHandle,
    ) -> Option<SymbolHandle> {
        (**self).closed_requirement_application_template(symbol)
    }

    fn builtin_intrinsic_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic> {
        (**self).builtin_intrinsic_identity(symbol)
    }

    fn classify_invocation_node(
        &self,
        node: crate::source_state::SourceNode,
    ) -> Result<InvocationNodeSummary, Diagnostic> {
        (**self).classify_invocation_node(node)
    }

    fn check_cast_target_boundary(
        &self,
        selected: SymbolHandle,
        expected: numerics::intrinsics::NumericIntrinsic,
    ) -> bool {
        (**self).check_cast_target_boundary(selected, expected)
    }

    fn validate_requirement_call(
        &self,
        request: RequirementCallValidationRequest<'_>,
    ) -> Result<SymbolHandle, Diagnostic> {
        (**self).validate_requirement_call(request)
    }

    fn validate_cleanup_binding(
        &self,
        record: &crate::source_state::SourceRecordCorrespondence,
    ) -> Result<ValidatedCleanupSummary, Diagnostic> {
        (**self).validate_cleanup_binding(record)
    }

    fn is_machine_value_expression(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        (**self).is_machine_value_expression(expression)
    }

    fn has_build_selection_inputs(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<bool, Diagnostic> {
        (**self).has_build_selection_inputs(expression)
    }

    fn authored_selection_partition(
        &self,
        occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    ) -> Result<Option<u64>, Diagnostic> {
        (**self).authored_selection_partition(occurrence)
    }

    fn runtime_call_contract_identity(
        &self,
        binding: crate::source_state::callable_values::RuntimeCallBinding,
    ) -> Result<String, Diagnostic> {
        (**self).runtime_call_contract_identity(binding)
    }

    fn compute_product_designation_digests(
        &self,
        owner_identity: &str,
        raw_lexical_owner: SymbolHandle,
        raw_occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        input: RawDesignationInput,
    ) -> Result<([u8; 32], Option<[u8; 32]>), Diagnostic> {
        (**self).compute_product_designation_digests(
            owner_identity,
            raw_lexical_owner,
            raw_occurrence,
            input,
        )
    }
}

/// Caching `TypedTrees`-backed [`SelectionSourceContext`] retaining the
/// `OperationRecordTable` and toolchain source identity digest cache across
/// all selection questions in one publication.
pub(crate) struct TypedTreesSelectionContext<'a> {
    typed: &'a TypedTrees,
    exact_toolchain_sources:
        std::cell::OnceCell<Result<Vec<(source_text::SourceId, [u8; 32])>, String>>,
    operation_records: crate::source_state::type_identity::OperationRecordTable,
}

impl<'a> TypedTreesSelectionContext<'a> {
    pub(crate) fn new(typed: &'a TypedTrees) -> Self {
        Self {
            typed,
            exact_toolchain_sources: std::cell::OnceCell::new(),
            operation_records: Default::default(),
        }
    }

    fn toolchain_sources(&self) -> Result<&[(source_text::SourceId, [u8; 32])], Diagnostic> {
        self.exact_toolchain_sources
            .get_or_init(|| {
                self.typed
                    .symbols
                    .toolchain_source_identities()
                    .map(<[(source_text::SourceId, [u8; 32])]>::to_vec)
            })
            .as_deref()
            .map_err(refused)
    }
}

fn validate_requirement_call_in_typed_trees(
    typed: &TypedTrees,
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    operation_records: Option<&crate::source_state::type_identity::OperationRecordTable>,
    request: RequirementCallValidationRequest<'_>,
) -> Result<SymbolHandle, Diagnostic> {
    use crate::source_state::references::StaticArgumentCall;

    let RequirementCallValidationRequest {
        module,
        elaboration,
        source,
        required,
        body,
        target_symbol,
        selection,
    } = request;
    if elaboration.machines.get(source.source_member) != Some(&source.owner)
        || !typed.symbols.symbols().nodes().is_valid(source.owner)
    {
        return Err(refused("requirement call lost its original source owner"));
    }
    let call = match source.source {
        crate::source_state::SourceNode::Expression(expression)
            if typed.expression_table.expression_is_valid(expression) =>
        {
            let crate::source_state::expression::ExpressionNode::Call(call) =
                typed.expression_table.expression(expression)
            else {
                return Err(refused("requirement source is no call expression"));
            };
            if call.runtime_call.is_some() {
                return Err(refused("runtime source callee became a requirement call"));
            }
            StaticArgumentCall::Expression(expression, call)
        }
        crate::source_state::SourceNode::Statement(statement)
            if typed.statement_table.statement_is_valid(statement) =>
        {
            let crate::source_state::statement::StatementNode::Call(call) =
                typed.statement_table.statement(statement)
            else {
                return Err(refused("requirement source is no call statement"));
            };
            if call.runtime_call.is_some() {
                return Err(refused("runtime source callee became a requirement call"));
            }
            StaticArgumentCall::Statement(call)
        }
        _ => return Err(refused("requirement call has a stale source occurrence")),
    };
    let lexical_owner = call.lexical_owner(typed);
    let owner = if lexical_owner == SymbolHandle::invalid() {
        source.owner
    } else {
        lexical_owner
    };
    if !typed.symbols.symbols().nodes().is_valid(owner) {
        return Err(refused("requirement call lost its supplying declaration"));
    }
    let signature = typed
        .source_call_requirement_signature(owner, call)
        .map_err(refused)?;
    let (declaring, _) = typed
        .trait_machine_signature(signature.symbol)
        .ok_or_else(|| refused("requirement call lost its exact declaring trait"))?;
    let identity = typed.trait_requirement_callable_identity_text(declaring, signature);
    let declaration = module
        .declaration_contract(required)
        .and_then(|contract| contract.declaration.as_ref())
        .ok_or_else(|| refused("requirement call lost its retained public declaration"))?;
    if module.identities.text(declaration.callable) != Some(identity.as_str()) {
        return Err(refused(
            "requirement call changes its source public signature",
        ));
    }
    let (mut operand, mut supplier) = typed
        .source_call_selected_operand_with_records(owner, call, operation_records)
        .map_err(refused)?;
    let retained = selection
        .source_operand
        .as_ref()
        .ok_or_else(|| refused("requirement call lost its retained implementation operand"))?;
    // A copied helper names the selected implementation, but its enclosing
    // application supplied the record value. Rejoin that same argument
    // before comparing the supplier retained during source checking.
    let record = typed
        .source_call_record_operand_with_records(
            source.owner,
            call,
            &operand,
            supplier,
            toolchain_sources,
            operation_records,
        )
        .map_err(refused)?;
    match (record, retained.static_record.as_ref()) {
        (Some(record), Some(expected))
            if record.parameter == expected.parameter
                && record.application == expected.application =>
        {
            operand = std::borrow::Cow::Owned(record.operand);
            supplier = record.supplier;
        }
        (None, None) => {}
        _ => {
            return Err(refused_with(
                diagnostics::PublicationRefusalKind::RequirementCallRecordSchemaChanged,
                "requirement call changes its retained record parameter or schema",
            ));
        }
    }
    let identity = typed
        .declared_static_operand_identity_with_records(
            crate::source_state::type_identity::DeclaredStaticOperandIdentityRequest {
                operand: crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                    &operand,
                ),
                lexical_owner: supplier,
                binders: &[],
                lifetime_binders: &[],
                exact_toolchain_sources: toolchain_sources,
            },
            operation_records,
        )
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| {
            refused("requirement call lost its complete implementation operand identity")
        })?;
    if identity != retained.identity || supplier != retained.supplier {
        return Err(refused_with(
            diagnostics::PublicationRefusalKind::RequirementCallOperandChanged,
            "requirement call changes its retained implementation operand or supplier",
        ));
    }
    let _ = body;
    let selected = if selection.parameter.is_valid() {
        let (dispatch, entered) = match call {
            StaticArgumentCall::Expression(_, call) => (
                call.static_requirement_dispatch.as_ref(),
                call.target_symbol,
            ),
            StaticArgumentCall::Statement(call) => (
                call.static_requirement_dispatch.as_ref(),
                call.target_symbol,
            ),
        };
        let dispatch = dispatch
            .ok_or_else(|| refused("requirement call lost its actual parameter dispatch"))?;
        if dispatch.evidence_parameter != selection.parameter
            || dispatch.declaring_trait != selection.declaring_trait
            || dispatch.requirement != selection.requirement
        {
            return Err(refused_with(
                diagnostics::PublicationRefusalKind::RequirementCallOperandChanged,
                "requirement call changes its retained parameter selection",
            ));
        }
        let entry = typed
            .machine_by_symbol(target_symbol)
            .and_then(|machine| typed.machine_states(machine).first())
            .ok_or_else(|| refused("requirement call has no body entry"))?;
        // A const-generic requirement enters a copy of its realization.
        // The call names that exact copy and its entry must map back to
        // the entry selected by the conformance.
        if (entered != target_symbol && entered != entry.symbol)
            || !typed.instantiated_machine_state_matches(
                target_symbol,
                dispatch.realization_machine,
                dispatch.realization_state,
                entry.symbol,
            )
        {
            return Err(refused(
                "requirement call changed its selected realization or entry",
            ));
        }
        let (bound, supplying) = typed
            .selected_implementation_operand(owner, selection.parameter)
            .map_err(refused)?;
        if operand.as_ref() != bound || supplier != supplying {
            return Err(refused(
                "requirement call changes its implementation operand or supplier",
            ));
        }
        selection.parameter
    } else {
        target_symbol
    };
    Ok(selected)
}

impl SelectionSourceContext for TypedTrees {
    fn symbol_arena_len(&self) -> usize {
        self.symbols.symbols().nodes().len()
    }

    fn is_valid_symbol(&self, symbol: SymbolHandle) -> bool {
        symbol.is_valid() && self.symbols.symbols().nodes().is_valid(symbol)
    }

    fn symbol_kind(&self, symbol: SymbolHandle) -> SymbolKind {
        self.symbols.get(symbol).kind
    }

    fn symbol_parent(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.symbols.get(symbol).parent
    }

    fn symbol_generated_from(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.symbols.get(symbol).generated_from
    }

    fn symbol_name(&self, symbol: SymbolHandle) -> &str {
        self.symbols.name(symbol)
    }

    fn symbol_display_path(&self, symbol: SymbolHandle) -> String {
        self.symbols.display_path(symbol, "::")
    }

    fn symbol_provenance_source_span(
        &self,
        symbol: SymbolHandle,
    ) -> Option<source_text::SourceSpan> {
        self.symbols.symbol_provenance_source_span(symbol)
    }

    fn source_file_metadata(
        &self,
        span: source_text::SourceSpan,
    ) -> Option<SelectionSourceFileMetadata> {
        let file = self.symbols.source_file(span)?;
        Some(SelectionSourceFileMetadata {
            dependency_scope: file.dependency_scope,
            package_identity: file.package_identity,
            path: file.path.clone(),
        })
    }

    fn source_map(&self) -> Option<std::sync::Arc<crate::source_inputs::SourceMap>> {
        self.symbols.source_map()
    }

    fn declaring_trait_of_signature(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.trait_machine_signature(symbol)
            .map(|(trait_definition, _)| trait_definition.symbol)
    }

    fn runtime_callable_contract_entries(
        &self,
    ) -> Vec<(SymbolHandle, RuntimeCallableContractHandle)> {
        self.runtime_callable_contracts
            .iter()
            .map(|(handle, contract)| (contract.signature.symbol, handle))
            .collect()
    }

    fn callable_contract_identity(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Result<String, String> {
        self.runtime_callable_contract_identity(contract, &[])
            .map_err(|error| error.to_string())
    }

    fn runtime_callable_contract_lexical_owner(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> SymbolHandle {
        self.runtime_callable_contract(contract).lexical_owner
    }

    fn package_callable_bindings(
        &self,
    ) -> Result<Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>, Diagnostic> {
        package_callables::collect_typed_trees_bindings(self)
    }

    fn package_witness_scopes(&self) -> Vec<(SymbolHandle, SymbolHandle, SymbolHandle)> {
        if self.package_openings.is_empty() {
            return Vec::new();
        }
        let mut scopes = Vec::new();
        for (_, opening) in self.package_openings.iter() {
            if !opening.subject.steps.is_empty() {
                continue;
            }
            let crate::source_state::package_openings::PackageSubjectRoot::Binding(owner) =
                opening.subject.root
            else {
                continue;
            };
            for (_, witness) in &opening.witnesses {
                if let crate::source_state::types::TypeReferenceNode::Named {
                    symbol: named, ..
                } = self.type_reference_table.type_reference(*witness)
                {
                    scopes.push((owner, *named, opening.state));
                }
            }
        }
        scopes
    }

    fn declaration_custody(&self, symbol: SymbolHandle) -> Result<DeclarationCustody, String> {
        lowered_source_publication::selection_questions::declaration_custody(self, symbol)
            .map_err(str::to_owned)
    }

    fn normalized_hermetic_symbol_identity(&self, symbol: SymbolHandle) -> Result<String, String> {
        self.normalized_hermetic_symbol_identity(symbol)
    }

    fn unique_machine_by_entry_state(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<SymbolHandle>, Diagnostic> {
        if let Some((machine, _)) = self.unique_machine_by_entry_state_symbol(symbol) {
            return Ok(Some(machine.symbol));
        }
        let has_entry = self.machine_states_named(symbol).any(|(machine, _)| {
            self.machine_states(machine)
                .first()
                .is_some_and(|entry| entry.symbol == symbol)
        });
        if has_entry {
            return Err(refused(format!(
                "source selection state `{}` ({symbol:?}) has competing registered machine entries; source {:?}",
                self.symbols.display_path(symbol, "::"),
                self.symbols.symbol_provenance_source_span(symbol),
            )));
        }
        Ok(None)
    }

    fn is_proof_parameter(&self, symbol: SymbolHandle) -> bool {
        self.proof_parameter_contract(symbol).is_some()
    }

    fn machine_contains_state(&self, machine: SymbolHandle, state: SymbolHandle) -> bool {
        self.machine_by_symbol(machine).is_some_and(|machine| {
            self.machine_states(machine)
                .iter()
                .any(|row| row.symbol == state)
        })
    }

    fn owned_conformance_realization_owner(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.owned_conformance_realization(symbol)
            .map(|(owner, _)| owner.symbol)
    }

    fn executable_application_template(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.executable_application_template(symbol).ok().flatten()
    }

    fn closed_requirement_application_template(
        &self,
        symbol: SymbolHandle,
    ) -> Option<SymbolHandle> {
        self.closed_requirement_application(symbol)
            .map(|closed| closed.template)
    }

    fn builtin_intrinsic_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic> {
        if let Some(atom) = self.symbols.builtin_type_atom(symbol) {
            return Ok(Some(intrinsic_identity(&atom, "builtin-type-v1:")?));
        }
        // Parameter-width integer families (`u<N>`, `i<N>`) are compiler builtins.
        if let Some(sign) = self.symbols.integer_family(symbol) {
            return Ok(Some(intrinsic_identity(
                &sign,
                "builtin-integer-family-v1:",
            )?));
        }
        if let Some(function) = self.symbols.builtin_function_for_symbol(symbol) {
            return Ok(Some(intrinsic_identity(&function, "builtin-function-v1:")?));
        }
        if let Some(member) = self.symbols.builtin_type_member(symbol) {
            return Ok(Some(intrinsic_identity(
                &member,
                "builtin-type-member-v1:",
            )?));
        }
        if let Some(declaration) = self.symbols.fixed_core_declaration_for_symbol(symbol) {
            // Built-in core declarations live at fixed root slots with no source file.
            let ordinal = u8::try_from(declaration.ordinal())
                .map_err(|_| refused("fixed core declaration exceeds its closed ordinal"))?;
            return Ok(Some(intrinsic_identity(
                &ordinal,
                "fixed-core-declaration-v1:",
            )?));
        }
        Ok(None)
    }

    fn classify_invocation_node(
        &self,
        node: crate::source_state::SourceNode,
    ) -> Result<InvocationNodeSummary, Diagnostic> {
        let (runtime, parameter, dispatch, source_target) = match node {
            crate::source_state::SourceNode::Expression(expression) => {
                if !self.expression_table.expression_is_valid(expression) {
                    return Err(refused("invocation source expression is stale"));
                }
                use crate::source_state::expression::ExpressionNode;
                let occurrence = self.expression_table.expression(expression);
                if let ExpressionNode::Cast(cast) = occurrence {
                    return Ok(InvocationNodeSummary::Cast {
                        numeric_conversion: self.cast_numeric_conversion(cast),
                    });
                }
                let ExpressionNode::Call(call) = occurrence else {
                    return Err(refused("emitted invocation source is no call expression"));
                };
                let source_target = call
                    .quotient_operation
                    .as_ref()
                    .map_or(call.target_symbol, |op| op.representative_operation.symbol);
                (
                    call.runtime_call,
                    call.static_machine_parameter,
                    call.static_requirement_dispatch.as_ref(),
                    source_target,
                )
            }
            crate::source_state::SourceNode::Statement(statement) => {
                if !self.statement_table.statement_is_valid(statement) {
                    return Err(refused("invocation source statement is stale"));
                }
                match self.statement_table.statement(statement) {
                    crate::source_state::statement::StatementNode::Call(call) => (
                        call.runtime_call,
                        call.static_machine_parameter,
                        call.static_requirement_dispatch.as_ref(),
                        call.target_symbol,
                    ),
                    crate::source_state::statement::StatementNode::Transition(transition) => {
                        if !self
                            .statement_table
                            .transition_target_is_valid(transition.target)
                        {
                            return Err(refused("invocation source transition target is stale"));
                        }
                        let crate::source_state::statement::TransitionTargetNode::Named {
                            path,
                            static_machine_parameter,
                            ..
                        } = self.statement_table.transition_target(transition.target)
                        else {
                            return Err(refused(
                                "emitted invocation source is no named transition call",
                            ));
                        };
                        (None, *static_machine_parameter, None, path.symbol)
                    }
                    _ => return Err(refused("emitted invocation source is no call statement")),
                }
            }
        };
        let runtime_contract_identity = runtime.map(|binding| {
            binding.signature(self).map_err(str::to_owned)?;
            self.runtime_callable_contract_identity(binding.contract, &[])
                .map_err(|error| error.to_string())
        });
        let static_requirement_dispatch =
            dispatch.map(|dispatch| (dispatch.realization_machine, dispatch.evidence_parameter));
        Ok(InvocationNodeSummary::Call {
            runtime_contract_identity,
            static_machine_parameter: parameter,
            static_requirement_dispatch,
            source_target,
        })
    }

    fn check_cast_target_boundary(
        &self,
        selected: SymbolHandle,
        expected: numerics::intrinsics::NumericIntrinsic,
    ) -> bool {
        self.symbols.sealed_intrinsic(selected)
            == Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement)
            && self.numeric_intrinsic_execution(selected) == Some(expected)
    }

    fn validate_requirement_call(
        &self,
        request: RequirementCallValidationRequest<'_>,
    ) -> Result<SymbolHandle, Diagnostic> {
        let toolchain_sources = self
            .symbols
            .toolchain_source_identities()
            .map_err(refused)?;
        validate_requirement_call_in_typed_trees(self, toolchain_sources, None, request)
    }

    fn validate_cleanup_binding(
        &self,
        record: &crate::source_state::SourceRecordCorrespondence,
    ) -> Result<ValidatedCleanupSummary, Diagnostic> {
        let cleanup = record
            .cleanup
            .as_ref()
            .ok_or_else(|| refused("cleanup source lost its actual cleanup correspondence"))?;
        let subject = self
            .closed_data_field_definition(cleanup.selection.subject)
            .ok_or_else(|| refused("cleanup source lost its actual carrier application"))?;
        if subject.symbol != record.declaration {
            return Err(refused(
                "cleanup source differs from its actual carrier application",
            ));
        }
        if let Some(application) = &record.application {
            let actual = self
                .closed_data_field_definition(application.reference)
                .ok_or_else(|| refused("cleanup carrier has no retained complete application"))?;
            if actual != subject {
                return Err(refused("cleanup carrier changed its complete application"));
            }
        } else if subject.generic_instance.is_some() || !subject.type_parameters.is_empty() {
            return Err(refused(
                "applied cleanup carrier lost its complete type arguments",
            ));
        }
        let application = cleanup.selection.application;
        if !self
            .expression_table
            .static_machine_application_is_valid(application)
        {
            return Err(refused(
                "cleanup source lost its selected static application",
            ));
        }
        let registered = self
            .expression_table
            .static_machine_application(application)
            .registration_operation;
        let occurrence = cleanup
            .selection
            .authorization
            .ok_or_else(|| refused("cleanup source lost its authored selection occurrence"))?;
        let ledger = self
            .authored_declaration_selections()
            .get(occurrence)
            .ok_or_else(|| refused("cleanup source selection is outside its typed owner"))?;
        if ledger.kind()
            != crate::declaration_selection::AuthoredDeclarationSelectionKind::DomainCleanupSelection
        {
            return Err(refused("cleanup source occurrence is not a cleanup choice"));
        }
        Ok(ValidatedCleanupSummary {
            registered,
            occurrence_ordinal: occurrence.ordinal(),
            partition_ordinal: ledger
                .compiler_partition()
                .map(|partition| partition.ordinal()),
        })
    }

    fn is_machine_value_expression(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        match self.expression_table.expression(expression) {
            crate::source_state::expression::ExpressionNode::MachineValue(_) => true,
            crate::source_state::expression::ExpressionNode::Name(path) => {
                self.named_const_declaration(path).is_some_and(|constant| {
                    constant.materialized_initializer.is_valid()
                        && matches!(
                            self.expression_table
                                .expression(constant.materialized_initializer),
                            crate::source_state::expression::ExpressionNode::MachineValue(_)
                        )
                })
            }
            _ => false,
        }
    }

    fn has_build_selection_inputs(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<bool, Diagnostic> {
        Ok(self
            .expression_table
            .build_selection_inputs(expression)
            .map_err(refused)?
            .is_some())
    }

    fn authored_selection_partition(
        &self,
        occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    ) -> Result<Option<u64>, Diagnostic> {
        let ledger = self
            .authored_declaration_selections()
            .get(occurrence)
            .ok_or_else(|| refused("captured authored selection lost its exact ledger row"))?;
        Ok(ledger
            .compiler_partition()
            .map(|partition| partition.ordinal()))
    }

    fn runtime_call_contract_identity(
        &self,
        binding: crate::source_state::callable_values::RuntimeCallBinding,
    ) -> Result<String, Diagnostic> {
        binding.signature(self).map_err(refused)?;
        self.runtime_callable_contract_identity(binding.contract, &[])
            .map_err(refused)
    }

    fn compute_product_designation_digests(
        &self,
        owner_identity: &str,
        raw_lexical_owner: SymbolHandle,
        raw_occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        input: RawDesignationInput,
    ) -> Result<([u8; 32], Option<[u8; 32]>), Diagnostic> {
        use ::wire::digest_encoder::DomainDigestEncoder;

        let retained = self
            .expression_table
            .build_selection_inputs(input.expression)
            .map_err(refused)?
            .ok_or_else(|| refused("Product input has no exact source association"))?;
        if retained.lexical_owner != raw_lexical_owner || retained.request != input.request {
            return Err(refused(
                "Product input belongs to another source owner or request",
            ));
        }
        let mut inputs = retained.inputs.iter().filter(|selected| {
            selected.occurrence == raw_occurrence
                && selected.argument_ordinal == input.argument_ordinal
        });
        let (Some(selected), None) = (inputs.next(), inputs.next()) else {
            return Err(refused(
                "Product input has no unique exact occurrence and ordinal",
            ));
        };
        if selected.resolved_target != input.resolved_target {
            return Err(refused(
                "Product input changed its resolver-owned selected declaration",
            ));
        }
        let encoded = record_storage::encode(selected, Default::default()).map_err(refused)?;
        let request = self
            .expression_table
            .build_selection_request(input.request)
            .ok_or_else(|| refused("Product input lost its complete request"))?;
        let request_bytes = record_storage::encode(request, Default::default()).map_err(refused)?;
        let mut digest = DomainDigestEncoder::new(b"omega.source-product-input.v1\0");
        digest.bytes(owner_identity.as_bytes());
        digest.bytes(&encoded);
        digest.bytes(&request_bytes);
        let input_selection = digest.finish();
        let crate::source_state::expression::ExpressionNode::Call(call) =
            self.expression_table.expression(input.expression)
        else {
            return Err(refused("Product input is attached to no actual call"));
        };
        let static_application = if call.authored_machine_application.is_valid() {
            if !self
                .expression_table
                .static_machine_application_is_valid(call.authored_machine_application)
            {
                return Err(refused("Product input has a stale static application"));
            }
            let application = self
                .expression_table
                .static_machine_application(call.authored_machine_application);
            let encoded =
                record_storage::encode(application, Default::default()).map_err(refused)?;
            let mut digest =
                DomainDigestEncoder::new(b"omega.source-product-static-application.v1\0");
            digest.bytes(owner_identity.as_bytes());
            digest.bytes(&encoded);
            Some(digest.finish())
        } else {
            None
        };
        Ok((input_selection, static_application))
    }
}

impl SelectionSourceContext for FrozenTypedTrees {
    fn symbol_arena_len(&self) -> usize {
        TypedTrees::symbol_arena_len(self)
    }

    fn is_valid_symbol(&self, symbol: SymbolHandle) -> bool {
        TypedTrees::is_valid_symbol(self, symbol)
    }

    fn symbol_kind(&self, symbol: SymbolHandle) -> SymbolKind {
        TypedTrees::symbol_kind(self, symbol)
    }

    fn symbol_parent(&self, symbol: SymbolHandle) -> SymbolHandle {
        TypedTrees::symbol_parent(self, symbol)
    }

    fn symbol_generated_from(&self, symbol: SymbolHandle) -> SymbolHandle {
        TypedTrees::symbol_generated_from(self, symbol)
    }

    fn symbol_name(&self, symbol: SymbolHandle) -> &str {
        TypedTrees::symbol_name(self, symbol)
    }

    fn symbol_display_path(&self, symbol: SymbolHandle) -> String {
        TypedTrees::symbol_display_path(self, symbol)
    }

    fn symbol_provenance_source_span(
        &self,
        symbol: SymbolHandle,
    ) -> Option<source_text::SourceSpan> {
        TypedTrees::symbol_provenance_source_span(self, symbol)
    }

    fn source_file_metadata(
        &self,
        span: source_text::SourceSpan,
    ) -> Option<SelectionSourceFileMetadata> {
        TypedTrees::source_file_metadata(self, span)
    }

    fn source_map(&self) -> Option<std::sync::Arc<crate::source_inputs::SourceMap>> {
        TypedTrees::source_map(self)
    }

    fn declaring_trait_of_signature(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        TypedTrees::declaring_trait_of_signature(self, symbol)
    }

    fn runtime_callable_contract_entries(
        &self,
    ) -> Vec<(SymbolHandle, RuntimeCallableContractHandle)> {
        TypedTrees::runtime_callable_contract_entries(self)
    }

    fn callable_contract_identity(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Result<String, String> {
        SelectionSourceContext::callable_contract_identity(&**self, contract)
    }

    fn runtime_callable_contract_lexical_owner(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> SymbolHandle {
        TypedTrees::runtime_callable_contract_lexical_owner(self, contract)
    }

    fn package_callable_bindings(
        &self,
    ) -> Result<Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>, Diagnostic> {
        TypedTrees::package_callable_bindings(self)
    }

    fn package_witness_scopes(&self) -> Vec<(SymbolHandle, SymbolHandle, SymbolHandle)> {
        TypedTrees::package_witness_scopes(self)
    }

    fn declaration_custody(&self, symbol: SymbolHandle) -> Result<DeclarationCustody, String> {
        TypedTrees::declaration_custody(self, symbol)
    }

    fn normalized_hermetic_symbol_identity(&self, symbol: SymbolHandle) -> Result<String, String> {
        SelectionSourceContext::normalized_hermetic_symbol_identity(&**self, symbol)
    }

    fn unique_machine_by_entry_state(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<SymbolHandle>, Diagnostic> {
        TypedTrees::unique_machine_by_entry_state(self, symbol)
    }

    fn is_proof_parameter(&self, symbol: SymbolHandle) -> bool {
        TypedTrees::is_proof_parameter(self, symbol)
    }

    fn machine_contains_state(&self, machine: SymbolHandle, state: SymbolHandle) -> bool {
        TypedTrees::machine_contains_state(self, machine, state)
    }

    fn owned_conformance_realization_owner(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        TypedTrees::owned_conformance_realization_owner(self, symbol)
    }

    fn executable_application_template(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        SelectionSourceContext::executable_application_template(&**self, symbol)
    }

    fn closed_requirement_application_template(
        &self,
        symbol: SymbolHandle,
    ) -> Option<SymbolHandle> {
        TypedTrees::closed_requirement_application_template(self, symbol)
    }

    fn builtin_intrinsic_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic> {
        TypedTrees::builtin_intrinsic_identity(self, symbol)
    }

    fn classify_invocation_node(
        &self,
        node: crate::source_state::SourceNode,
    ) -> Result<InvocationNodeSummary, Diagnostic> {
        TypedTrees::classify_invocation_node(self, node)
    }

    fn check_cast_target_boundary(
        &self,
        selected: SymbolHandle,
        expected: numerics::intrinsics::NumericIntrinsic,
    ) -> bool {
        TypedTrees::check_cast_target_boundary(self, selected, expected)
    }

    fn validate_requirement_call(
        &self,
        request: RequirementCallValidationRequest<'_>,
    ) -> Result<SymbolHandle, Diagnostic> {
        TypedTrees::validate_requirement_call(self, request)
    }

    fn validate_cleanup_binding(
        &self,
        record: &crate::source_state::SourceRecordCorrespondence,
    ) -> Result<ValidatedCleanupSummary, Diagnostic> {
        TypedTrees::validate_cleanup_binding(self, record)
    }

    fn is_machine_value_expression(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        TypedTrees::is_machine_value_expression(self, expression)
    }

    fn has_build_selection_inputs(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<bool, Diagnostic> {
        TypedTrees::has_build_selection_inputs(self, expression)
    }

    fn authored_selection_partition(
        &self,
        occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    ) -> Result<Option<u64>, Diagnostic> {
        TypedTrees::authored_selection_partition(self, occurrence)
    }

    fn runtime_call_contract_identity(
        &self,
        binding: crate::source_state::callable_values::RuntimeCallBinding,
    ) -> Result<String, Diagnostic> {
        TypedTrees::runtime_call_contract_identity(self, binding)
    }

    fn compute_product_designation_digests(
        &self,
        owner_identity: &str,
        raw_lexical_owner: SymbolHandle,
        raw_occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        input: RawDesignationInput,
    ) -> Result<([u8; 32], Option<[u8; 32]>), Diagnostic> {
        TypedTrees::compute_product_designation_digests(
            self,
            owner_identity,
            raw_lexical_owner,
            raw_occurrence,
            input,
        )
    }
}

impl SelectionSourceContext for TypedTreesSelectionContext<'_> {
    fn symbol_arena_len(&self) -> usize {
        self.typed.symbol_arena_len()
    }

    fn is_valid_symbol(&self, symbol: SymbolHandle) -> bool {
        self.typed.is_valid_symbol(symbol)
    }

    fn symbol_kind(&self, symbol: SymbolHandle) -> SymbolKind {
        self.typed.symbol_kind(symbol)
    }

    fn symbol_parent(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.typed.symbol_parent(symbol)
    }

    fn symbol_generated_from(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.typed.symbol_generated_from(symbol)
    }

    fn symbol_name(&self, symbol: SymbolHandle) -> &str {
        self.typed.symbol_name(symbol)
    }

    fn symbol_display_path(&self, symbol: SymbolHandle) -> String {
        self.typed.symbol_display_path(symbol)
    }

    fn symbol_provenance_source_span(
        &self,
        symbol: SymbolHandle,
    ) -> Option<source_text::SourceSpan> {
        self.typed.symbol_provenance_source_span(symbol)
    }

    fn source_file_metadata(
        &self,
        span: source_text::SourceSpan,
    ) -> Option<SelectionSourceFileMetadata> {
        self.typed.source_file_metadata(span)
    }

    fn source_map(&self) -> Option<std::sync::Arc<crate::source_inputs::SourceMap>> {
        self.typed.source_map()
    }

    fn declaring_trait_of_signature(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.typed.declaring_trait_of_signature(symbol)
    }

    fn runtime_callable_contract_entries(
        &self,
    ) -> Vec<(SymbolHandle, RuntimeCallableContractHandle)> {
        self.typed.runtime_callable_contract_entries()
    }

    fn callable_contract_identity(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Result<String, String> {
        SelectionSourceContext::callable_contract_identity(self.typed, contract)
    }

    fn runtime_callable_contract_lexical_owner(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> SymbolHandle {
        self.typed.runtime_callable_contract_lexical_owner(contract)
    }

    fn package_callable_bindings(
        &self,
    ) -> Result<Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>, Diagnostic> {
        self.typed.package_callable_bindings()
    }

    fn package_witness_scopes(&self) -> Vec<(SymbolHandle, SymbolHandle, SymbolHandle)> {
        self.typed.package_witness_scopes()
    }

    fn declaration_custody(&self, symbol: SymbolHandle) -> Result<DeclarationCustody, String> {
        self.typed.declaration_custody(symbol)
    }

    fn normalized_hermetic_symbol_identity(&self, symbol: SymbolHandle) -> Result<String, String> {
        SelectionSourceContext::normalized_hermetic_symbol_identity(self.typed, symbol)
    }

    fn unique_machine_by_entry_state(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<SymbolHandle>, Diagnostic> {
        self.typed.unique_machine_by_entry_state(symbol)
    }

    fn is_proof_parameter(&self, symbol: SymbolHandle) -> bool {
        self.typed.is_proof_parameter(symbol)
    }

    fn machine_contains_state(&self, machine: SymbolHandle, state: SymbolHandle) -> bool {
        self.typed.machine_contains_state(machine, state)
    }

    fn owned_conformance_realization_owner(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.typed.owned_conformance_realization_owner(symbol)
    }

    fn executable_application_template(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        SelectionSourceContext::executable_application_template(self.typed, symbol)
    }

    fn closed_requirement_application_template(
        &self,
        symbol: SymbolHandle,
    ) -> Option<SymbolHandle> {
        self.typed.closed_requirement_application_template(symbol)
    }

    fn builtin_intrinsic_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic> {
        self.typed.builtin_intrinsic_identity(symbol)
    }

    fn classify_invocation_node(
        &self,
        node: crate::source_state::SourceNode,
    ) -> Result<InvocationNodeSummary, Diagnostic> {
        self.typed.classify_invocation_node(node)
    }

    fn check_cast_target_boundary(
        &self,
        selected: SymbolHandle,
        expected: numerics::intrinsics::NumericIntrinsic,
    ) -> bool {
        self.typed.check_cast_target_boundary(selected, expected)
    }

    fn validate_requirement_call(
        &self,
        request: RequirementCallValidationRequest<'_>,
    ) -> Result<SymbolHandle, Diagnostic> {
        let toolchain_sources = self.toolchain_sources()?;
        validate_requirement_call_in_typed_trees(
            self.typed,
            toolchain_sources,
            Some(&self.operation_records),
            request,
        )
    }

    fn validate_cleanup_binding(
        &self,
        record: &crate::source_state::SourceRecordCorrespondence,
    ) -> Result<ValidatedCleanupSummary, Diagnostic> {
        self.typed.validate_cleanup_binding(record)
    }

    fn is_machine_value_expression(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        self.typed.is_machine_value_expression(expression)
    }

    fn has_build_selection_inputs(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<bool, Diagnostic> {
        self.typed.has_build_selection_inputs(expression)
    }

    fn authored_selection_partition(
        &self,
        occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    ) -> Result<Option<u64>, Diagnostic> {
        self.typed.authored_selection_partition(occurrence)
    }

    fn runtime_call_contract_identity(
        &self,
        binding: crate::source_state::callable_values::RuntimeCallBinding,
    ) -> Result<String, Diagnostic> {
        self.typed.runtime_call_contract_identity(binding)
    }

    fn compute_product_designation_digests(
        &self,
        owner_identity: &str,
        raw_lexical_owner: SymbolHandle,
        raw_occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        input: RawDesignationInput,
    ) -> Result<([u8; 32], Option<[u8; 32]>), Diagnostic> {
        self.typed.compute_product_designation_digests(
            owner_identity,
            raw_lexical_owner,
            raw_occurrence,
            input,
        )
    }
}

/// One symbol's flat metadata for [`SourceFreeSelectionContext`].
#[derive(Debug, Clone)]
pub struct SourceFreeSymbolEntry {
    pub symbol: SymbolHandle,
    pub kind: SymbolKind,
    pub parent: SymbolHandle,
    pub generated_from: SymbolHandle,
    pub name: String,
    pub display_path: String,
    pub span: Option<source_text::SourceSpan>,
    pub file: Option<SelectionSourceFileMetadata>,
    pub custody: DeclarationCustody,
    pub hermetic_identity: String,
}

/// Source-free [`SelectionSourceContext`] backed by flat metadata tables
/// instead of `FrozenTypedTrees`. Queries for absent metadata fail closed.
#[derive(Debug, Default, Clone)]
pub struct SourceFreeSelectionContext {
    pub arena_len: usize,
    pub symbols: Vec<SourceFreeSymbolEntry>,
    pub package_bindings: Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>,
    pub package_witness_scopes: Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>,
    pub builtin_intrinsics: Vec<(SymbolHandle, String)>,
}

impl SourceFreeSelectionContext {
    fn entry(&self, symbol: SymbolHandle) -> Option<&SourceFreeSymbolEntry> {
        self.symbols.iter().find(|entry| entry.symbol == symbol)
    }
}

impl SelectionSourceContext for SourceFreeSelectionContext {
    fn symbol_arena_len(&self) -> usize {
        self.arena_len
    }

    fn is_valid_symbol(&self, symbol: SymbolHandle) -> bool {
        symbol.is_valid() && self.entry(symbol).is_some()
    }

    fn symbol_kind(&self, symbol: SymbolHandle) -> SymbolKind {
        self.entry(symbol)
            .map_or(SymbolKind::Root, |entry| entry.kind)
    }

    fn symbol_parent(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.entry(symbol)
            .map_or(SymbolHandle::invalid(), |entry| entry.parent)
    }

    fn symbol_generated_from(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.entry(symbol)
            .map_or(SymbolHandle::invalid(), |entry| entry.generated_from)
    }

    fn symbol_name(&self, symbol: SymbolHandle) -> &str {
        self.entry(symbol).map_or("", |entry| entry.name.as_str())
    }

    fn symbol_display_path(&self, symbol: SymbolHandle) -> String {
        self.entry(symbol)
            .map_or_else(String::new, |entry| entry.display_path.clone())
    }

    fn symbol_provenance_source_span(
        &self,
        symbol: SymbolHandle,
    ) -> Option<source_text::SourceSpan> {
        self.entry(symbol).and_then(|entry| entry.span)
    }

    fn source_file_metadata(
        &self,
        span: source_text::SourceSpan,
    ) -> Option<SelectionSourceFileMetadata> {
        self.symbols
            .iter()
            .find(|entry| entry.span == Some(span))
            .and_then(|entry| entry.file.clone())
    }

    fn source_map(&self) -> Option<std::sync::Arc<crate::source_inputs::SourceMap>> {
        None
    }

    fn declaring_trait_of_signature(&self, _symbol: SymbolHandle) -> Option<SymbolHandle> {
        None
    }

    fn runtime_callable_contract_entries(
        &self,
    ) -> Vec<(SymbolHandle, RuntimeCallableContractHandle)> {
        Vec::new()
    }

    fn callable_contract_identity(
        &self,
        _contract: RuntimeCallableContractHandle,
    ) -> Result<String, String> {
        Err("runtime callable contract metadata is unavailable in source-free context".into())
    }

    fn runtime_callable_contract_lexical_owner(
        &self,
        _contract: RuntimeCallableContractHandle,
    ) -> SymbolHandle {
        SymbolHandle::invalid()
    }

    fn package_callable_bindings(
        &self,
    ) -> Result<Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>, Diagnostic> {
        Ok(self.package_bindings.clone())
    }

    fn package_witness_scopes(&self) -> Vec<(SymbolHandle, SymbolHandle, SymbolHandle)> {
        self.package_witness_scopes.clone()
    }

    fn declaration_custody(&self, symbol: SymbolHandle) -> Result<DeclarationCustody, String> {
        let entry = self.entry(symbol).ok_or_else(|| {
            "declaration custody is unavailable in source-free context".to_owned()
        })?;
        if entry.span.is_none() {
            return Err("source declaration has no retained source provenance".to_owned());
        }
        Ok(entry.custody)
    }

    fn normalized_hermetic_symbol_identity(&self, symbol: SymbolHandle) -> Result<String, String> {
        self.entry(symbol)
            .map(|entry| entry.hermetic_identity.clone())
            .ok_or_else(|| "symbol identity is unavailable in source-free context".into())
    }

    fn unique_machine_by_entry_state(
        &self,
        _symbol: SymbolHandle,
    ) -> Result<Option<SymbolHandle>, Diagnostic> {
        Ok(None)
    }

    fn is_proof_parameter(&self, _symbol: SymbolHandle) -> bool {
        false
    }

    fn machine_contains_state(&self, _machine: SymbolHandle, _state: SymbolHandle) -> bool {
        false
    }

    fn owned_conformance_realization_owner(&self, _symbol: SymbolHandle) -> Option<SymbolHandle> {
        None
    }

    fn executable_application_template(&self, _symbol: SymbolHandle) -> Option<SymbolHandle> {
        None
    }

    fn closed_requirement_application_template(
        &self,
        _symbol: SymbolHandle,
    ) -> Option<SymbolHandle> {
        None
    }

    fn builtin_intrinsic_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic> {
        Ok(self
            .builtin_intrinsics
            .iter()
            .find_map(|(candidate, identity)| (*candidate == symbol).then(|| identity.clone())))
    }

    fn classify_invocation_node(
        &self,
        _node: crate::source_state::SourceNode,
    ) -> Result<InvocationNodeSummary, Diagnostic> {
        Err(refused(
            "invocation AST metadata is unavailable in source-free context",
        ))
    }

    fn check_cast_target_boundary(
        &self,
        _selected: SymbolHandle,
        _expected: numerics::intrinsics::NumericIntrinsic,
    ) -> bool {
        false
    }

    fn validate_requirement_call(
        &self,
        _request: RequirementCallValidationRequest<'_>,
    ) -> Result<SymbolHandle, Diagnostic> {
        Err(refused(
            "requirement call metadata is unavailable in source-free context",
        ))
    }

    fn validate_cleanup_binding(
        &self,
        _record: &crate::source_state::SourceRecordCorrespondence,
    ) -> Result<ValidatedCleanupSummary, Diagnostic> {
        Err(refused(
            "cleanup binding metadata is unavailable in source-free context",
        ))
    }

    fn is_machine_value_expression(
        &self,
        _expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        false
    }

    fn has_build_selection_inputs(
        &self,
        _expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<bool, Diagnostic> {
        Ok(false)
    }

    fn authored_selection_partition(
        &self,
        _occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    ) -> Result<Option<u64>, Diagnostic> {
        Err(refused(
            "authored selection ledger is unavailable in source-free context",
        ))
    }

    fn runtime_call_contract_identity(
        &self,
        _binding: crate::source_state::callable_values::RuntimeCallBinding,
    ) -> Result<String, Diagnostic> {
        Err(refused(
            "runtime callable binding metadata is unavailable in source-free context",
        ))
    }

    fn compute_product_designation_digests(
        &self,
        _owner_identity: &str,
        _raw_lexical_owner: SymbolHandle,
        _raw_occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        _input: RawDesignationInput,
    ) -> Result<([u8; 32], Option<[u8; 32]>), Diagnostic> {
        Err(refused(
            "product designation metadata is unavailable in source-free context",
        ))
    }
}

/// Side-table [`SelectionSourceContext`] extending [`SourceFreeSelectionContext`]
/// with flat declaration-relationship, source-map, and invocation lookup tables
/// (zero `FrozenTypedTrees` or `SyntaxTrees`). Absent entries fail closed.
#[derive(Default)]
pub struct SideTableSelectionContext {
    pub base: SourceFreeSelectionContext,
    pub sources: Option<std::sync::Arc<crate::source_inputs::SourceMap>>,
    pub declaring_traits: Vec<(SymbolHandle, SymbolHandle)>,
    pub entry_state_machines: Vec<(SymbolHandle, SymbolHandle)>,
    pub proof_parameters: Vec<SymbolHandle>,
    pub machine_states: Vec<(SymbolHandle, SymbolHandle)>,
    pub conformance_realization_owners: Vec<(SymbolHandle, SymbolHandle)>,
    pub executable_application_templates: Vec<(SymbolHandle, SymbolHandle)>,
    pub closed_requirement_templates: Vec<(SymbolHandle, SymbolHandle)>,
    pub cast_target_boundaries: Vec<(SymbolHandle, numerics::intrinsics::NumericIntrinsic)>,
    pub authored_partitions: Vec<(
        source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        Option<u64>,
    )>,
}

impl SelectionSourceContext for SideTableSelectionContext {
    fn symbol_arena_len(&self) -> usize {
        self.base.symbol_arena_len()
    }

    fn is_valid_symbol(&self, symbol: SymbolHandle) -> bool {
        self.base.is_valid_symbol(symbol)
    }

    fn symbol_kind(&self, symbol: SymbolHandle) -> SymbolKind {
        self.base.symbol_kind(symbol)
    }

    fn symbol_parent(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.base.symbol_parent(symbol)
    }

    fn symbol_generated_from(&self, symbol: SymbolHandle) -> SymbolHandle {
        self.base.symbol_generated_from(symbol)
    }

    fn symbol_name(&self, symbol: SymbolHandle) -> &str {
        self.base.symbol_name(symbol)
    }

    fn symbol_display_path(&self, symbol: SymbolHandle) -> String {
        self.base.symbol_display_path(symbol)
    }

    fn symbol_provenance_source_span(
        &self,
        symbol: SymbolHandle,
    ) -> Option<source_text::SourceSpan> {
        self.base.symbol_provenance_source_span(symbol)
    }

    fn source_file_metadata(
        &self,
        span: source_text::SourceSpan,
    ) -> Option<SelectionSourceFileMetadata> {
        self.base.source_file_metadata(span).or_else(|| {
            let file = self.sources.as_deref()?.get(span.source_id)?;
            Some(SelectionSourceFileMetadata {
                dependency_scope: file.dependency_scope,
                package_identity: file.package_identity,
                path: file.path.clone(),
            })
        })
    }

    fn source_map(&self) -> Option<std::sync::Arc<crate::source_inputs::SourceMap>> {
        self.sources.clone()
    }

    fn declaring_trait_of_signature(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.declaring_traits
            .iter()
            .find_map(|(sig, owner)| (*sig == symbol).then_some(*owner))
    }

    fn runtime_callable_contract_entries(
        &self,
    ) -> Vec<(SymbolHandle, RuntimeCallableContractHandle)> {
        self.base.runtime_callable_contract_entries()
    }

    fn callable_contract_identity(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> Result<String, String> {
        self.base.callable_contract_identity(contract)
    }

    fn runtime_callable_contract_lexical_owner(
        &self,
        contract: RuntimeCallableContractHandle,
    ) -> SymbolHandle {
        self.base.runtime_callable_contract_lexical_owner(contract)
    }

    fn package_callable_bindings(
        &self,
    ) -> Result<Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>, Diagnostic> {
        self.base.package_callable_bindings()
    }

    fn package_witness_scopes(&self) -> Vec<(SymbolHandle, SymbolHandle, SymbolHandle)> {
        self.base.package_witness_scopes()
    }

    fn declaration_custody(&self, symbol: SymbolHandle) -> Result<DeclarationCustody, String> {
        self.base.declaration_custody(symbol)
    }

    fn normalized_hermetic_symbol_identity(&self, symbol: SymbolHandle) -> Result<String, String> {
        self.base.normalized_hermetic_symbol_identity(symbol)
    }

    fn unique_machine_by_entry_state(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<SymbolHandle>, Diagnostic> {
        let mut matches = self
            .entry_state_machines
            .iter()
            .filter_map(|(state, machine)| (*state == symbol).then_some(*machine));
        match (matches.next(), matches.next()) {
            (None, None) => Ok(None),
            (Some(machine), None) => Ok(Some(machine)),
            _ => Err(refused(
                "ambiguous machine entry state in side-table context",
            )),
        }
    }

    fn is_proof_parameter(&self, symbol: SymbolHandle) -> bool {
        self.proof_parameters.contains(&symbol)
    }

    fn machine_contains_state(&self, machine: SymbolHandle, state: SymbolHandle) -> bool {
        self.machine_states.contains(&(machine, state))
    }

    fn owned_conformance_realization_owner(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.conformance_realization_owners
            .iter()
            .find_map(|(candidate, owner)| (*candidate == symbol).then_some(*owner))
    }

    fn executable_application_template(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.executable_application_templates
            .iter()
            .find_map(|(candidate, template)| (*candidate == symbol).then_some(*template))
    }

    fn closed_requirement_application_template(
        &self,
        symbol: SymbolHandle,
    ) -> Option<SymbolHandle> {
        self.closed_requirement_templates
            .iter()
            .find_map(|(candidate, template)| (*candidate == symbol).then_some(*template))
    }

    fn builtin_intrinsic_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic> {
        self.base.builtin_intrinsic_identity(symbol)
    }

    fn classify_invocation_node(
        &self,
        node: crate::source_state::SourceNode,
    ) -> Result<InvocationNodeSummary, Diagnostic> {
        self.base.classify_invocation_node(node)
    }

    fn check_cast_target_boundary(
        &self,
        selected: SymbolHandle,
        expected: numerics::intrinsics::NumericIntrinsic,
    ) -> bool {
        self.cast_target_boundaries.contains(&(selected, expected))
    }

    fn validate_requirement_call(
        &self,
        request: RequirementCallValidationRequest<'_>,
    ) -> Result<SymbolHandle, Diagnostic> {
        self.base.validate_requirement_call(request)
    }

    fn validate_cleanup_binding(
        &self,
        record: &crate::source_state::SourceRecordCorrespondence,
    ) -> Result<ValidatedCleanupSummary, Diagnostic> {
        self.base.validate_cleanup_binding(record)
    }

    fn is_machine_value_expression(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        self.base.is_machine_value_expression(expression)
    }

    fn has_build_selection_inputs(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<bool, Diagnostic> {
        self.base.has_build_selection_inputs(expression)
    }

    fn authored_selection_partition(
        &self,
        occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    ) -> Result<Option<u64>, Diagnostic> {
        self.authored_partitions
            .iter()
            .find_map(|(candidate, partition)| (*candidate == occurrence).then_some(*partition))
            .ok_or_else(|| {
                refused("authored selection ledger entry is unavailable in side-table context")
            })
    }

    fn runtime_call_contract_identity(
        &self,
        binding: crate::source_state::callable_values::RuntimeCallBinding,
    ) -> Result<String, Diagnostic> {
        self.base.runtime_call_contract_identity(binding)
    }

    fn compute_product_designation_digests(
        &self,
        owner_identity: &str,
        raw_lexical_owner: SymbolHandle,
        raw_occurrence: source_declarations::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        input: RawDesignationInput,
    ) -> Result<([u8; 32], Option<[u8; 32]>), Diagnostic> {
        self.base.compute_product_designation_digests(
            owner_identity,
            raw_lexical_owner,
            raw_occurrence,
            input,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::{SelectionSourceFileMetadata, SourceFreeSelectionContext, SourceFreeSymbolEntry};
    use crate::source::selection_publication::declarations::Declarations;
    use crate::source::selection_publication::{SelectionSourceView, prepare_view};
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
    use semantic_vocabulary::source_selections::{SelectionJoin, SelectionQuestions};
    use semantic_vocabulary::{BlockId, ContractId, EdgeId, MachineId};
    use symbols::{SymbolHandle, SymbolKind};
    use terminal_psi::{
        Block, CheckedMachineDeclaration, NominalDeclarationIdentity, TerminalIdentityTableBuilder,
        TerminalModule, Terminator,
    };

    #[test]
    fn selection_publication_works_without_frozen_typed_trees() {
        let machine_id = MachineId::new(1).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let contract_id = ContractId::new(1).unwrap();
        let edge_id = EdgeId::new(1).unwrap();
        let machine_symbol = SymbolHandle::from_parts(1, 1);
        let callable_symbol = SymbolHandle::from_parts(2, 1);
        let state_symbol = SymbolHandle::from_parts(3, 1);
        let witness_symbol = SymbolHandle::from_parts(4, 1);
        let span =
            source_text::SourceSpan::new(source_text::SourceId(1), source_text::Span::new(0, 10));

        let context = SourceFreeSelectionContext {
            arena_len: 8,
            symbols: vec![SourceFreeSymbolEntry {
                symbol: machine_symbol,
                kind: SymbolKind::Machine,
                parent: SymbolHandle::invalid(),
                generated_from: SymbolHandle::invalid(),
                name: "entry".into(),
                display_path: "app::entry".into(),
                span: Some(span),
                file: Some(SelectionSourceFileMetadata {
                    dependency_scope: source_provenance::DependencyScope::Product,
                    package_identity: None,
                    path: std::path::PathBuf::from("app.omg"),
                }),
                custody: DeclarationCustody::UnownedUser,
                hermetic_identity: "app::entry#hermetic".into(),
            }],
            package_bindings: vec![(callable_symbol, state_symbol, witness_symbol)],
            package_witness_scopes: Vec::new(),
            builtin_intrinsics: Vec::new(),
        };

        let mut identities = TerminalIdentityTableBuilder::default();
        let machine_name = identities.intern("app::entry");
        let state_name = identities.intern("app::entry::start");
        let semantic_identity = identities.intern("app::entry#semantic");
        let callable_identity = identities.intern("app::entry#callable");
        let unit_result = identities.intern("unit");

        let mut module = TerminalModule {
            identities: identities.build(),
            ..TerminalModule::declarations()
        };
        let mut machine = crate::empty_test_machine(machine_id, block_id, contract_id);
        machine.contract.declaration = Some(CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(machine_name),
            state: NominalDeclarationIdentity::new(state_name),
            semantic_declaration: semantic_identity,
            parameter_types: Vec::new(),
            callable: callable_identity,
            result_type: unit_result,
            contract: [0u8; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });
        machine.blocks.push(Block::plain(
            block_id,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: Vec::new(),
            },
        ));
        module.machines.push(machine);

        let mut elaboration = crate::empty_test_elaboration(module.clone());
        let pushed_machine = elaboration.machines.push(machine_symbol);
        assert_eq!(pushed_machine, machine_id);
        let pushed_sources = elaboration
            .sources
            .push(terminal_check_tables::program::MachineSources::default());
        assert_eq!(pushed_sources, machine_id);
        let form = lowered_source_publication::SourceFormCorrespondence {
            selection_questions: Some(Default::default()),
            ..Default::default()
        };
        let correspondence = lowered_source_publication::SourceCorrespondence {
            forms: vec![Some(form)],
            ..Default::default()
        };

        let view = SelectionSourceView::with_context(&context, &elaboration, &correspondence);
        let prepared = prepare_view(view, &module, None)
            .expect("selection publication must run over SourceFreeSelectionContext");
        assert_eq!(prepared.questions.declarations.len(), 1);
        assert!(prepared.questions.joins.iter().any(|join| matches!(
            join,
            SelectionJoin::Machine { machine, head, .. } if *machine == machine_id && *head == block_id
        )));

        // Detached Declarations also works directly over SourceFreeSelectionContext.
        let mut detached = Declarations::detached(&context);
        let mut output = SelectionQuestions::default();
        let decl_id = detached
            .declaration(&mut output, machine_symbol)
            .expect("detached declaration lookup must succeed without FrozenTypedTrees");
        assert_eq!(
            output.declarations.get(decl_id).map(|d| d.name.as_str()),
            Some("app::entry")
        );

        // SideTableSelectionContext resolves flat relationship tables and fails closed on ambiguity.
        let side_table = super::SideTableSelectionContext {
            base: context,
            entry_state_machines: vec![(state_symbol, machine_symbol)],
            machine_states: vec![(machine_symbol, state_symbol)],
            proof_parameters: vec![witness_symbol],
            ..Default::default()
        };
        assert_eq!(
            super::SelectionSourceContext::unique_machine_by_entry_state(&side_table, state_symbol)
                .unwrap(),
            Some(machine_symbol)
        );
        assert!(super::SelectionSourceContext::machine_contains_state(
            &side_table,
            machine_symbol,
            state_symbol
        ));
        assert!(super::SelectionSourceContext::is_proof_parameter(
            &side_table,
            witness_symbol
        ));
        assert!(!super::SelectionSourceContext::is_proof_parameter(
            &side_table,
            machine_symbol
        ));
        let ambiguous = super::SideTableSelectionContext {
            entry_state_machines: vec![
                (state_symbol, machine_symbol),
                (state_symbol, callable_symbol),
            ],
            ..Default::default()
        };
        assert!(
            super::SelectionSourceContext::unique_machine_by_entry_state(&ambiguous, state_symbol)
                .is_err()
        );
    }
}
