pub mod signature {
    use crate::source_state::name::Identifier;
    use crate::source_state::types::TypeReferenceHandle;
    use arena::HandleSpan;
    use symbols::SymbolHandle;

    #[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
    pub enum ReachSubject {
        Service(semantic_vocabulary::ServiceReachId),
        Static(SymbolHandle),
    }

    impl ReachSubject {
        pub fn symbol(self, program: &crate::source_state::TypedTrees) -> Option<SymbolHandle> {
            match self {
                Self::Service(id) => program.service_reaches.definition(id).map(|row| row.symbol),
                Self::Static(symbol) => Some(symbol),
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
    pub struct AuthoredServiceReachTarget {
        pub service: ReachSubject,
        pub source_span: source_text::SourceSpan,
    }

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct AuthoredServiceReachRow {
        pub owner: SymbolHandle,
        pub keyword_source_spans: Vec<source_text::SourceSpan>,
        pub targets: Vec<AuthoredServiceReachTarget>,
        pub installation_bound: bool,
    }

    impl source_symbol_table::owner_rows::OwnedRow for AuthoredServiceReachRow {
        fn row_owner(&self) -> SymbolHandle {
            self.owner
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
    pub enum AuthoredInvocationTarget {
        /// Typing found no target, but the source this row was written
        /// in can see some declaration of that spelling (another kind,
        /// or two candidate requirements), or the row is a path typing
        /// does not follow: a request no reader serves yet.
        Unresolved,
        /// No parameter, and no declaration of any kind visible from
        /// the row's source under ordinary resolution, has the written
        /// name: wrong in every program (effects.md, "A row names a
        /// parameter path or a requirement identity").
        Undeclared,
        Parameter {
            ordinal: u32,
            symbol: SymbolHandle,
        },
        Service(SymbolHandle),
        AppliedService(semantic_vocabulary::ServiceReachId),
    }

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct AuthoredInvocation {
        pub name: Identifier,
        pub source_span: source_text::SourceSpan,
        pub target: AuthoredInvocationTarget,
    }

    impl Default for AuthoredInvocation {
        fn default() -> Self {
            Self {
                name: Identifier::default(),
                source_span: source_text::SourceSpan::default(),
                target: AuthoredInvocationTarget::Unresolved,
            }
        }
    }

    impl AuthoredInvocation {
        pub fn as_str(&self) -> &str {
            self.name.as_str()
        }
    }

    impl std::fmt::Display for AuthoredInvocation {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            self.name.fmt(formatter)
        }
    }

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct StateSignature {
        pub symbol: SymbolHandle,
        pub name: Identifier,
        pub spelling: Option<language_core::OperatorSpelling>,
        pub lifetime_parameters: Vec<Identifier>,
        pub type_parameters: HandleSpan<crate::source_state::data::TypeParameter>,
        pub conformance_bounds: Vec<crate::source_state::machine::GenericConformanceBound>,
        pub is_default: bool,
        pub parameters: HandleSpan<StateParameter>,
        pub native_callback_parameters: Vec<NativeCallbackParameter>,
        pub return_type: TypeReferenceHandle,
        pub invokes: HandleSpan<AuthoredInvocation>,
        pub service_reach_row: semantic_vocabulary::ServiceReachRowId,
        pub service_reach_is_installation_bound: bool,
        pub suspends_keyword_source_spans: Vec<source_text::SourceSpan>,
        pub blocks_keyword_source_spans: Vec<source_text::SourceSpan>,
        pub suspends: bool,
        pub blocks: bool,
        pub suspend_modality: language_core::OperationalModality,
        pub block_modality: language_core::OperationalModality,
        pub admitted_same_stack_bytes: u64,
        pub contracts: HandleSpan<SignatureContract>,
        pub termination_guarantee: source_declarations::TerminationGuarantee,
        /// The requirement wrote `crashes none`. It publishes no contract
        /// row, so this is what tells it from an omitted clause, which
        /// defers to the selected member's routes (generics.md).
        pub declares_no_crash_route: bool,
    }

    impl Default for StateSignature {
        fn default() -> Self {
            Self {
                symbol: SymbolHandle::invalid(),
                name: Identifier::default(),
                spelling: None,
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                conformance_bounds: Vec::new(),
                is_default: false,
                parameters: HandleSpan::empty(),
                native_callback_parameters: Vec::new(),
                return_type: TypeReferenceHandle::invalid(),
                invokes: HandleSpan::empty(),
                service_reach_row: semantic_vocabulary::ServiceReachRowId::NULL,
                service_reach_is_installation_bound: false,
                suspends_keyword_source_spans: Vec::new(),
                blocks_keyword_source_spans: Vec::new(),
                suspends: false,
                blocks: false,
                suspend_modality: language_core::OperationalModality::Never,
                block_modality: language_core::OperationalModality::Never,
                admitted_same_stack_bytes: 0,
                contracts: HandleSpan::empty(),
                termination_guarantee: source_declarations::TerminationGuarantee::NoGuarantee,
                declares_no_crash_route: false,
            }
        }
    }

    #[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub struct NativeCallbackParameter {
        pub name: Identifier,
        pub binder: Identifier,
        pub native_ordinal: u32,
    }

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct StateParameter {
        pub symbol: SymbolHandle,
        pub name: Identifier,
        pub type_reference: TypeReferenceHandle,
        pub is_const: bool,
        pub is_mutable: bool,
        pub relevance: language_core::BindingRelevance,
    }

    pub fn state_parameter_position(
        parameters: arena::RootRows<'_, StateParameter>,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        parameters
            .iter()
            .position(|parameter| parameter.symbol == symbol)
    }

    impl Default for StateParameter {
        fn default() -> Self {
            Self {
                symbol: SymbolHandle::invalid(),
                name: Identifier::default(),
                type_reference: TypeReferenceHandle::invalid(),
                is_const: false,
                is_mutable: false,
                relevance: language_core::BindingRelevance::Relevant,
            }
        }
    }

    #[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub struct SignatureContract {
        pub kind: SignatureContractKind,
        pub keyword_source_span: Option<source_text::SourceSpan>,
        pub binding: Option<Identifier>,
        pub facts: arena::HandleSpan<crate::source_state::domain::ProofFact>,
    }

    impl SignatureContract {
        pub fn is_crashes(&self) -> bool {
            matches!(self.kind, SignatureContractKind::Crashes { .. })
        }
    }

    #[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub enum SignatureContractKind {
        #[default]
        Requires,
        Ensures,
        EnsuresForResultCase {
            result_data: SymbolHandle,
            result_case: SymbolHandle,
        },
        Crashes {
            cause: CrashCause,
            modality: language_core::OperationalModality,
        },
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
    pub enum CrashCause {
        Trap,
        Abort,
    }
}
pub mod static_applications {
    use crate::source_state::expression::{ExpressionHandle, StaticMachineArgument};
    use crate::source_state::name::Identifier;
    use crate::source_state::type_identity::declaration_lifetime_parameters;
    use crate::source_state::type_identity::lifetime_parameter_identity;
    use crate::source_state::types::TypeReferenceHandle;
    use arena::{Handle, HandleSpan};
    use symbols::SymbolHandle;

    pub type StaticMachineApplicationHandle = Handle<StaticMachineApplication>;

    #[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub struct StaticConformanceSelection {
        pub operand_ordinal: u32,
        pub application: Option<Box<crate::source_state::ClosedConformanceApplication>>,
    }

    #[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub struct StaticMachineApplication {
        pub callable_contract_source: StaticMachineApplicationHandle,
        /// Original const-record receiver retained before specialization replaces it.
        /// This is source custody, never a selected implementation or proof.
        pub source_record_receiver: Option<SymbolHandle>,
        pub registration_operation: SymbolHandle,
        pub lexical_owner: SymbolHandle,
        pub target: Identifier,
        pub arguments: HandleSpan<StaticMachineArgument>,
        pub input_selections:
            HandleSpan<crate::source_state::product_operand::ProductInputSelection>,
        pub selected_machine_arguments: HandleSpan<StaticMachineArgument>,
        pub bindings: HandleSpan<StaticMachineBinding>,
        pub lifetime_bindings: HandleSpan<StaticMachineLifetimeBinding>,
        pub lifetime_binding_declaration: SymbolHandle,
        pub binding_declaration: SymbolHandle,
        pub conformance_selection: Option<Box<StaticConformanceSelection>>,
        /// Machine binder positions forwarded from the enclosing template before
        /// specialization replaced them: `(argument_position, caller_binder_symbol)`.
        pub forwarded_machine_binders: Box<[(u32, SymbolHandle)]>,
    }

    #[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub struct StaticMachineLifetimeBinding {
        pub parameter: Identifier,
        pub argument: Identifier,
    }

    #[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub struct StaticMachineBinding {
        pub parameter: SymbolHandle,
        pub value: StaticMachineBindingValue,
    }

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub enum StaticMachineBindingValue {
        Type(TypeReferenceHandle),
        Const(TypeReferenceHandle),
        RuntimeValue {
            type_reference: TypeReferenceHandle,
            subject: SymbolHandle,
            expression: ExpressionHandle,
        },
        Machine(StaticMachineArgument),
        Conformance(StaticMachineArgument),
        /// An explicit logical citation, retained for checking. It does
        /// not select executable code or establish its requested contract.
        Proof(StaticMachineArgument),
    }

    impl Default for StaticMachineBindingValue {
        fn default() -> Self {
            Self::Type(TypeReferenceHandle::invalid())
        }
    }

    pub fn project_type_operand(
        program: &crate::source_state::TypedTrees,
        reference: TypeReferenceHandle,
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> TypeReferenceHandle {
        if let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(reference)
            && let Some((_, actual)) = substitutions.iter().find(|(formal, _)| formal == symbol)
        {
            return *actual;
        }
        reference
    }

    impl crate::source_state::TypedTrees {
        pub fn static_application_lifetimes_for_declaration(
            &self,
            application: StaticMachineApplicationHandle,
            receiving: SymbolHandle,
        ) -> Result<std::borrow::Cow<'_, [StaticMachineLifetimeBinding]>, &'static str> {
            let source = self
                .expression_table
                .static_machine_application(application);
            let bindings = self
                .expression_table
                .static_machine_application_lifetimes(application);
            if bindings.is_empty() {
                return Ok(std::borrow::Cow::Borrowed(bindings));
            }
            let original = self.lifetime_declaration_owner(source.lifetime_binding_declaration);
            let receiving = self.lifetime_declaration_owner(receiving);
            let registered = self.lifetime_declaration_owner(source.registration_operation);
            let registered = if declaration_lifetime_parameters(self, registered).is_some() {
                registered
            } else if let Some((_, signature)) =
                self.machine_parameter_signature(source.registration_operation)
            {
                self.lifetime_declaration_owner(signature.symbol)
            } else if let Some(machine) = self.machine_holding_state(source.registration_operation)
            {
                self.lifetime_declaration_owner(machine.symbol)
            } else {
                return Err("static region group lost its original registered callable telescope");
            };
            if original != registered {
                return Err(
                    "static region group does not belong to its exact registered callable telescope",
                );
            }
            let original_parameters = declaration_lifetime_parameters(self, original)
                .ok_or("static region group lost its original receiving declaration")?;
            let receiving_parameters = declaration_lifetime_parameters(self, receiving)
                .ok_or("static region group lost its requested receiving declaration")?;
            let same_declaration = original == receiving;
            if !same_declaration {
                let corresponds = |implementation, requirement| {
                    self.trait_machine_signature(requirement)
                        .is_some_and(|(owner, signature)| {
                            self.owned_conformance_requirement_scope(
                                implementation,
                                owner.symbol,
                                signature.symbol,
                            )
                            .is_some()
                        })
                };
                if !corresponds(receiving, original) && !corresponds(original, receiving) {
                    return Err(
                        "static region group has no exact requirement/owned-realizer correspondence",
                    );
                }
                if original_parameters.len() != receiving_parameters.len() {
                    return Err(
                        "requirement and owned realizer have different own region telescopes",
                    );
                }
            }
            let mut projected = Vec::new();
            for (ordinal, binding) in bindings.iter().enumerate() {
                let parameter = lifetime_parameter_identity(
                    self,
                    original,
                    binding.parameter.as_str(),
                )
                .filter(|parameter| parameter.declaration == original)
                .ok_or(
                    "static region binding does not name its original declaration's own formal",
                )?;
                if bindings[..ordinal]
                    .iter()
                    .any(|previous| previous.parameter == binding.parameter)
                {
                    return Err("static region group repeats an original receiving formal");
                }
                lifetime_parameter_identity(self, source.lexical_owner, binding.argument.as_str())
                    .ok_or(
                        "static region argument has no identity in its original supplying scope",
                    )?;
                if !same_declaration {
                    projected.push(StaticMachineLifetimeBinding {
                        parameter: receiving_parameters
                            .get(parameter.ordinal)
                            .ok_or(
                                "static region formal ordinal exceeds its exact realizer telescope",
                            )?
                            .clone(),
                        argument: binding.argument.clone(),
                    });
                }
            }
            if same_declaration {
                Ok(std::borrow::Cow::Borrowed(bindings))
            } else {
                Ok(std::borrow::Cow::Owned(projected))
            }
        }
    }
}
use crate::source_state::expression::ExpressionNode::Name;
use crate::source_state::expression::TableCallExpression;

// Readers use this typed declaration relation to distinguish a namespace
// qualifier from an extra runtime argument, without re-reading source.
impl crate::source_state::TypedTrees {
    pub fn call_has_no_runtime_receiver_for_target(&self, call: &TableCallExpression) -> bool {
        if let Some(owner) = self.machine_holding_state(call.target_symbol)
            && let Some(target) = self
                .machine_states(owner)
                .iter()
                .find(|target| target.symbol == call.target_symbol)
        {
            return self.call_has_no_runtime_receiver(call, owner, target);
        }
        if crate::source_state::operator::selected_named_expression_call_has_no_runtime_receiver(
            self, call,
        ) {
            return true;
        }
        if let Some(receiver) = self.expression_table.name_path_node(call.receiver)
            && receiver.symbol.is_valid()
            && self.symbols.symbols().nodes().is_valid(receiver.symbol)
            && matches!(
                self.static_record_bound_requirement(
                    self.symbols.get(receiver.symbol).parent,
                    receiver.symbol,
                    call.target_symbol,
                ),
                Ok(Some(_))
            )
        {
            return true;
        }
        if let Some(receiver) = self.expression_table.name_path_node(call.receiver)
            && receiver.symbol.is_valid()
            && self.symbols.get(receiver.symbol).kind == symbols::SymbolKind::ConformanceParameter
            && let Ok(Some(requirement)) = self.evidence_bound_requirement(
                self.symbols.get(receiver.symbol).parent,
                receiver.symbol,
                call.target_symbol,
            )
        {
            return call.target == requirement.signature.name
                && call.arguments.len()
                    == self.state_signature_parameters(requirement.signature).len();
        }
        let binder = self.symbols.get(call.target_symbol).parent;
        if binder.is_valid()
            && self.symbols.get(binder).kind == symbols::SymbolKind::ConformanceParameter
            && let Ok(Some(requirement)) = self.evidence_bound_requirement(
                self.symbols.get(binder).parent,
                binder,
                call.target_symbol,
            )
        {
            return self
                .expression_table
                .name_path_node(call.receiver)
                .is_some_and(|path| path.symbol == binder)
                && call.target == requirement.signature.name
                && call.arguments.len()
                    == self.state_signature_parameters(requirement.signature).len();
        }
        let mut requirements = self.traits().iter().filter_map(|owner| {
            self.trait_machine_signature_by_symbol(owner, call.target_symbol)
                .map(|signature| (owner, signature))
        });
        let Some((owner, signature)) = requirements.next() else {
            return false;
        };
        let parameters = self.state_signature_parameters(signature);
        let arguments = self.expression_table.expression_handles(call.arguments);
        if requirements.next().is_some()
            || !call.target_symbol.is_valid()
            || arguments.len() != call.arguments.count() as usize
            || arguments.len() != parameters.len()
            || call.target.as_str() != signature.name.as_str()
        {
            return false;
        }
        if !call.receiver.is_valid() {
            return true;
        }
        if !self.expression_table.expression_is_valid(call.receiver) {
            return false;
        }
        matches!(self.expression_table.expression(call.receiver),
        Name(path) if path.symbol == owner.symbol)
    }

    fn call_has_no_runtime_receiver(
        &self,
        call: &TableCallExpression,
        owner: &crate::source_state::machine::Machine,
        target: &crate::source_state::state::State,
    ) -> bool {
        if call.target_symbol != target.symbol {
            return false;
        }
        if !call.receiver.is_valid() {
            return true;
        }
        if !self.expression_table.expression_is_valid(call.receiver) {
            return false;
        }
        let Name(path) = self.expression_table.expression(call.receiver) else {
            return false;
        };
        if path.symbol.is_valid()
            && matches!(
                self.symbols.get(path.symbol).kind,
                symbols::SymbolKind::Conformance | symbols::SymbolKind::ConformanceParameter
            )
        {
            return true;
        }
        owner.attached_data_symbol.is_valid() && path.symbol == owner.attached_data_symbol
    }
}
