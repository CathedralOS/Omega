//! Compare callable signatures before building bodies or proof witnesses.
//! Declaration matching checks exact static binders and types; bound callers
//! supply their own substitutions. Neither lowers a type to compare it.

use crate::source_state::references::StaticArgumentCall;
use crate::source_state::signature::StateParameter;
use crate::source_state::trait_definition::ConformanceCallMember;
use crate::source_state::types::TypeReferenceHandle;
use source_admission::RetainedDeclaration;
use symbols::SymbolHandle;

/// The call keeps both the supplied record value and the scope that supplied
/// it. Copying a helper body must not replace that scope.
pub struct SelectedRecordCallOperand {
    pub operand: crate::source_state::expression::StaticMachineArgument,
    pub supplier: SymbolHandle,
    pub parameter: SymbolHandle,
    pub application: String,
}

/// Declaration matching ignores whether expression syntax also names this
/// callable. Exact static binders, parameter modes and full result types choose
/// an overload; this comparison establishes no contract refinement.
pub(crate) fn realizes_signature(
    program: &crate::source_state::TypedTrees,
    machine: &crate::source_state::machine::Machine,
    required_statics: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    required_parameters: arena::RootRows<'_, StateParameter>,
    result: TypeReferenceHandle,
) -> bool {
    let Some(state) = program.machine_states(machine).first() else {
        return false;
    };
    if state.return_type.is_valid() != result.is_valid() {
        return false;
    }
    let actual_parameters = program.state_parameters(state);
    if actual_parameters.len() != required_parameters.len()
        || !actual_parameters
            .iter()
            .zip(required_parameters)
            .all(|(actual, required)| {
                actual.is_const == required.is_const && actual.is_mutable == required.is_mutable
            })
    {
        return false;
    }
    let Some((machine_binders, required_binders)) =
        realization_static_binders(program, machine, required_statics)
    else {
        return false;
    };
    let no_binders = machine_binders.is_empty();
    actual_parameters
        .iter()
        .zip(required_parameters)
        .all(|(actual, required)| {
            (no_binders && actual.type_reference == required.type_reference)
                || program.type_identity(crate::source_state::type_identity::TypeIdentityRequest {
                    binders: &machine_binders,
                    ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                        actual.type_reference,
                    )
                }) == program.type_identity(
                    crate::source_state::type_identity::TypeIdentityRequest {
                        binders: &required_binders,
                        ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                            required.type_reference,
                        )
                    },
                )
        })
        && (!result.is_valid()
            || (no_binders && state.return_type == result)
            || program.type_identity(crate::source_state::type_identity::TypeIdentityRequest {
                binders: &machine_binders,
                ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                    state.return_type,
                )
            }) == program.type_identity(
                crate::source_state::type_identity::TypeIdentityRequest {
                    binders: &required_binders,
                    ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(result)
                },
            ))
}
fn realization_static_binders(
    program: &crate::source_state::TypedTrees,
    machine: &crate::source_state::machine::Machine,
    required_parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
) -> Option<(Vec<(SymbolHandle, String)>, Vec<(SymbolHandle, String)>)> {
    let machine_parameters = program.machine_type_parameters(machine);
    if machine_parameters.len() != required_parameters.len() {
        return None;
    }
    if machine_parameters.is_empty() {
        return Some((Vec::new(), Vec::new()));
    }
    let mut needs_carrier_check = false;
    for (machine_parameter, required_parameter) in
        machine_parameters.iter().zip(required_parameters)
    {
        match (&machine_parameter.kind, &required_parameter.kind) {
            (
                crate::source_state::data::TypeParameterKind::Type,
                crate::source_state::data::TypeParameterKind::Type,
            ) if !crate::source_state::data::type_parameter_demands_stronger_properties(
                required_parameter,
                machine_parameter,
            ) => {}
            (
                crate::source_state::data::TypeParameterKind::Const { .. },
                crate::source_state::data::TypeParameterKind::Const { .. },
            )
            | (
                crate::source_state::data::TypeParameterKind::Value { .. },
                crate::source_state::data::TypeParameterKind::Value { .. },
            ) if machine_parameter.bounds == required_parameter.bounds => {
                needs_carrier_check = true;
            }
            _ => return None,
        }
    }
    let mut machine_binders = Vec::with_capacity(machine_parameters.len());
    let mut required_binders = Vec::with_capacity(required_parameters.len());
    for (ordinal, (machine_parameter, required_parameter)) in machine_parameters
        .iter()
        .zip(required_parameters)
        .enumerate()
    {
        let label = format!("${ordinal}");
        machine_binders.push((machine_parameter.symbol, label.clone()));
        required_binders.push((required_parameter.symbol, label));
    }
    if needs_carrier_check {
        for (machine_parameter, required_parameter) in
            machine_parameters.iter().zip(required_parameters)
        {
            match (&machine_parameter.kind, &required_parameter.kind) {
                (
                    crate::source_state::data::TypeParameterKind::Const {
                        type_reference: machine_carrier,
                    },
                    crate::source_state::data::TypeParameterKind::Const {
                        type_reference: required_carrier,
                    },
                )
                | (
                    crate::source_state::data::TypeParameterKind::Value {
                        type_reference: machine_carrier,
                    },
                    crate::source_state::data::TypeParameterKind::Value {
                        type_reference: required_carrier,
                    },
                ) if program.type_identity(
                    crate::source_state::type_identity::TypeIdentityRequest {
                        binders: &machine_binders,
                        ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                            *machine_carrier,
                        )
                    },
                ) != program.type_identity(
                    crate::source_state::type_identity::TypeIdentityRequest {
                        binders: &required_binders,
                        ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                            *required_carrier,
                        )
                    },
                ) =>
                {
                    return None;
                }
                _ => {}
            }
        }
    }
    Some((machine_binders, required_binders))
}

/// One source binding, before any body is read. The coordinator resolves the
/// slot and its source owner; Psi consumes declaration occurrences rather than
/// interpreting a target name. This records a shape obligation, not installation
/// authority, a provider choice, or an effect ceiling.
#[derive(Debug, Clone)]
pub struct BoundCallableShape {
    /// Diagnostic text only; selection has already resolved the declarations.
    pub slot: String,
    /// Diagnostic description of the resolved visible arrival contract.
    pub arrival_description: &'static str,
    pub source_span: Option<source_text::SourceSpan>,
    pub implementation: SymbolHandle,
    /// Coordinates in the producing typed context, used to retain the source
    /// closure before projection. The receipts below authenticate rejoining.
    pub semantic_schema_symbol: SymbolHandle,
    pub requirement_symbol: SymbolHandle,
    pub semantic_schema: RetainedDeclaration,
    pub requirement: RetainedDeclaration,
    pub visible_parameters: Vec<ParameterOccurrence>,
    /// The selected binding's exact mathematical address interpretation.
    pub address_model: Option<CallableAddressModel>,
}

pub use semantic_vocabulary::ScalarAddressModel as CallableAddressModel;
pub use symbols::ParameterOccurrence;

/// Caller construction reads the public declaration before selection has an
/// executable body. The view borrows the existing signature or machine; it
/// conveys no permission or refinement result.
#[derive(Clone, Copy)]
pub enum CallableDeclaration<'source> {
    Signature(&'source crate::source_state::signature::StateSignature),
    Machine(SymbolHandle),
}

impl<'source> CallableDeclaration<'source> {
    pub fn symbol(self) -> SymbolHandle {
        match self {
            Self::Signature(signature) => signature.symbol,
            Self::Machine(symbol) => symbol,
        }
    }

    pub fn shape(
        self,
        program: &'source crate::source_state::TypedTrees,
    ) -> Result<CallableSignatureShape<'source>, &'static str> {
        let (parameters, return_type, generic_arity) = match self {
            Self::Signature(signature) => (
                program.state_signature_parameters(signature),
                signature.return_type,
                program.state_signature_type_parameters(signature).len(),
            ),
            Self::Machine(symbol) => {
                let machine = program
                    .machine_by_symbol(symbol)
                    .ok_or("callable declaration lost its exact machine")?;
                let Some([state]) = program.machine_states(machine).as_array() else {
                    return Err("callable declaration has no unique entry state");
                };
                (
                    program.state_parameters(state),
                    state.return_type,
                    program.machine_type_parameters(machine).len(),
                )
            }
        };
        Ok(CallableSignatureShape {
            generic_arity,
            parameters,
            return_type,
        })
    }

    pub fn static_parameters(
        self,
        program: &'source crate::source_state::TypedTrees,
    ) -> Result<arena::RootRows<'source, crate::source_state::data::TypeParameter>, &'static str>
    {
        match self {
            Self::Signature(signature) => Ok(program.state_signature_type_parameters(signature)),
            Self::Machine(symbol) => program
                .machine_by_symbol(symbol)
                .map(|machine| program.machine_type_parameters(machine))
                .ok_or("callable declaration lost its exact machine"),
        }
    }

    pub fn lifetime_parameters(
        self,
        program: &'source crate::source_state::TypedTrees,
    ) -> Result<&'source [crate::source_state::name::Identifier], &'static str> {
        match self {
            Self::Signature(signature) => Ok(&signature.lifetime_parameters),
            Self::Machine(symbol) => program
                .machine_by_symbol(symbol)
                .map(|machine| machine.lifetime_parameters.as_slice())
                .ok_or("callable declaration lost its exact machine"),
        }
    }
}

impl crate::source_state::TypedTrees {
    /// Borrow the operand actually bound to this parameter, with the owner
    /// that supplied it. The specialization and source application must agree;
    /// this query describes the input and does not prove its conformance.
    pub fn selected_implementation_operand(
        &self,
        instance: SymbolHandle,
        parameter: SymbolHandle,
    ) -> Result<
        (
            &crate::source_state::expression::StaticMachineArgument,
            SymbolHandle,
        ),
        &'static str,
    > {
        self.selected_implementation_receipt(instance, parameter)
            .map(|(_, operand, owner)| (operand, owner))
    }

    /// [`Self::selected_implementation_operand`], also returning the one
    /// specialization receipt that supplied it, so a caller that needs the
    /// receipt does not search the specialization rows a second time.
    fn selected_implementation_receipt(
        &self,
        instance: SymbolHandle,
        parameter: SymbolHandle,
    ) -> Result<
        (
            &crate::source_state::MachineSpecialization,
            &crate::source_state::expression::StaticMachineArgument,
            SymbolHandle,
        ),
        &'static str,
    > {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let mut receipts = self.machine_specializations.for_instance(instance);
        let receipt = receipts
            .next()
            .ok_or("selected parameter has no supplying specialization")?;
        if receipts.next().is_some()
            || !self
                .expression_table
                .static_machine_application_is_valid(receipt.binding_application)
        {
            return Err("selected parameter has an ambiguous or stale supplying application");
        }
        let source = self.static_machine_application(receipt.binding_application);
        if source.binding_declaration != self.specialization_binding_declaration(receipt)?
            || !self
                .symbols
                .symbols()
                .nodes()
                .is_valid(source.lexical_owner)
        {
            return Err("selected parameter lost its exact source declaration");
        }
        let StaticMachineBindingValue::Conformance(operand) = self
            .specialization_binding(receipt, parameter)
            .ok_or("selected parameter has no unique retained binding")?
        else {
            return Err("selected parameter was not bound to an implementation operand");
        };
        Ok((receipt, operand, source.lexical_owner))
    }

    /// Read the public requirement chosen by the existing named-member or
    /// implementation-parameter owner, before asking for an executable body.
    pub fn source_call_requirement_signature<'source>(
        &'source self,
        owner: SymbolHandle,
        call: crate::source_state::references::StaticArgumentCall<'_>,
    ) -> Result<&'source crate::source_state::signature::StateSignature, String> {
        let source = self.source_call_requirement_declaration(owner, call)?;
        Ok(self
            .selected_requirement_invocation_signature(owner, call.application(), source)?
            .unwrap_or(source))
    }

    /// A bare call inside an implementation can name a sibling requirement.
    /// Its authored occurrence owns the requirement, its lexical declaration
    /// owns the map, and the resolved target must be that map's exact row.
    fn lexical_conformance_call(
        &self,
        owner: SymbolHandle,
        call: crate::source_state::references::StaticArgumentCall<'_>,
    ) -> Result<Option<ConformanceCallMember<'_>>, &'static str> {
        let (target, selection) = match call {
            StaticArgumentCall::Expression(_, call)
                if !call.receiver.is_valid()
                    && !call.requirement_application.is_valid()
                    && call.static_requirement_dispatch.is_none() =>
            {
                (call.target_symbol, call.authored_call_selection)
            }
            StaticArgumentCall::Statement(call)
                if call.receiver.is_empty()
                    && !call.receiver_symbol.is_valid()
                    && !call.receiver_root_symbol.is_valid()
                    && call.static_requirement_dispatch.is_none() =>
            {
                (call.target_symbol, call.authored_call_selection)
            }
            _ => return Ok(None),
        };
        let Some(required) = selection
            .and_then(|id| self.authored_declaration_selections().get(id))
            .and_then(|selection| {
                selection
                    .target()
                    .as_resolved()
                    .map(|selected| selected.selected_symbol())
            })
        else {
            return Ok(None);
        };
        if target == required || self.trait_machine_signature(required).is_none() {
            return Ok(None);
        }
        let Some(caller) = self.machine_by_own_or_state_symbol(owner) else {
            return Ok(None);
        };
        let authored = self.lifetime_declaration_owner(caller.symbol);
        let Some(implementation) = self.enclosing_source_conformance(authored) else {
            return Ok(None);
        };
        let scope = match self.enclosing_map_capture(caller.symbol)? {
            Some(capture) => capture.conformance_application.trait_scope.scope(self),
            None => crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                self,
                implementation,
            ),
        }
        .ok_or("lexical requirement call lost its map's trait application")?;
        let (_, row, signature) = self
            .named_conformance_member_at(implementation.symbol, required, Some(scope))?
            .ok_or("lexical requirement call lost its implementation row")?;
        if row.realization_state != target {
            return Err("lexical requirement call selected a different implementation entry");
        }
        Ok(Some(ConformanceCallMember {
            implementation,
            row,
            signature,
        }))
    }

    /// Explicit and lexical calls expose the same selected public contract.
    pub fn source_conformance_call_member(
        &self,
        caller: SymbolHandle,
        call: StaticArgumentCall<'_>,
    ) -> Result<Option<ConformanceCallMember<'_>>, &'static str> {
        let named = match call {
            StaticArgumentCall::Expression(_, expression) => {
                self.named_conformance_call_member(expression)?
            }
            StaticArgumentCall::Statement(statement)
                if statement.static_requirement_dispatch.is_some() =>
            {
                return Ok(None);
            }
            StaticArgumentCall::Statement(statement) => {
                self.named_conformance_member(statement.receiver_symbol, statement.target_symbol)?
            }
        };
        match named {
            Some((implementation, row, signature)) => Ok(Some(ConformanceCallMember {
                implementation,
                row,
                signature,
            })),
            None => self.lexical_conformance_call(caller, call),
        }
    }

    fn source_call_requirement_declaration<'source>(
        &'source self,
        owner: SymbolHandle,
        call: crate::source_state::references::StaticArgumentCall<'_>,
    ) -> Result<&'source crate::source_state::signature::StateSignature, String> {
        for application in call.applications() {
            if !self
                .expression_table
                .static_machine_application_is_valid(application)
            {
                return Err("public call has a stale source application".into());
            }
        }
        let (target, dispatch, authored_binding) = match call {
            StaticArgumentCall::Expression(_, call) => (
                call.target_symbol,
                call.static_requirement_dispatch.as_ref(),
                call.authored_call_binding,
            ),
            StaticArgumentCall::Statement(call) => (
                call.target_symbol,
                call.static_requirement_dispatch.as_ref(),
                None,
            ),
        };
        if let Some(dispatch) = dispatch {
            // The receipt is the unique one the operand query authenticated.
            let (receipt, operand, _) =
                self.selected_implementation_receipt(owner, dispatch.evidence_parameter)?;
            let original = authored_binding
                .map(|binding| binding.original)
                .unwrap_or_else(|| call.registration_operation(self));
            if !self.symbols.symbols().nodes().is_valid(original)
                || self.symbols.get(original).parent != dispatch.evidence_parameter
            {
                return Err("public call lost its exact authored parameter member".into());
            }
            let bound = self
                .evidence_bound_requirement(
                    receipt.template,
                    dispatch.evidence_parameter,
                    original,
                )?
                .ok_or("public call lost its exact authored requirement bound")?;
            if bound.signature.symbol != dispatch.requirement
                || bound.application.declaration.symbol != dispatch.declaring_trait
            {
                return Err("public call changed its declaring trait or requirement".into());
            }
            // The selected record owns the applied requirement. Its
            // realization may be an independent machine shared by other rows.
            if !bound.application.declaration.type_parameters.is_empty() {
                let selected = self.implementation_value_head(operand.symbol);
                let (_, row, signature) = self
                    .named_conformance_member(selected, dispatch.requirement)?
                    .ok_or("public call has no applied requirement in its implementation")?;
                if row.realization_machine != dispatch.realization_machine
                    || row.realization_state != dispatch.realization_state
                {
                    return Err("public call selected a different implementation member".into());
                }
                return Ok(signature);
            }
            return self
                .applied_callable_signature(&bound.application, bound.signature.symbol)
                .or_else(|| {
                    bound
                        .application
                        .keeps_declared_signatures(self)
                        .then_some(bound.signature)
                })
                .ok_or_else(|| "public call has no complete applied requirement signature".into());
        }
        if let Some(member) = self.source_conformance_call_member(owner, call)? {
            return Ok(member.signature);
        }
        if let Some(application) = self.closed_requirement_application(target) {
            return Ok(application.signature);
        }
        let (declaration, signature) = self
            .trait_machine_signature(target)
            .ok_or("public call has no exact retained requirement declaration")?;
        if !declaration.type_parameters.is_empty() || !declaration.lifetime_parameters.is_empty() {
            return Err("public call needs its complete applied declaring trait".into());
        }
        Ok(signature)
    }

    /// Borrow the implementation operand that supplied this retained call.
    /// A parameter keeps its original binding scope; a named call keeps its
    /// receiver application. This describes a selection without accepting it.
    pub fn source_call_selected_operand<'source>(
        &'source self,
        owner: SymbolHandle,
        call: crate::source_state::references::StaticArgumentCall<'source>,
    ) -> Result<
        (
            std::borrow::Cow<'source, crate::source_state::expression::StaticMachineArgument>,
            SymbolHandle,
        ),
        String,
    > {
        self.source_call_selected_operand_with_records(owner, call, None)
    }

    pub fn source_call_selected_operand_with_records<'source>(
        &'source self,
        owner: SymbolHandle,
        call: crate::source_state::references::StaticArgumentCall<'source>,
        operation_records: Option<&crate::source_state::type_identity::OperationRecordTable>,
    ) -> Result<
        (
            std::borrow::Cow<'source, crate::source_state::expression::StaticMachineArgument>,
            SymbolHandle,
        ),
        String,
    > {
        use crate::source_state::expression::StaticMachineArgument;
        use crate::source_state::references::StaticArgumentCall;
        let (dispatch, receiver) = match call {
            StaticArgumentCall::Expression(_, call) => (
                call.static_requirement_dispatch.as_ref(),
                call.receiver.is_valid().then_some(call.receiver),
            ),
            StaticArgumentCall::Statement(call) => {
                (call.static_requirement_dispatch.as_ref(), None)
            }
        };
        let lexical_owner = call.lexical_owner(self);
        let owner = if lexical_owner.is_valid() {
            lexical_owner
        } else {
            owner
        };
        if !self.symbols.symbols().nodes().is_valid(owner) {
            return Err("selected call lost its supplying declaration".into());
        }
        if let Some(dispatch) = dispatch {
            let (operand, supplying) =
                self.selected_implementation_operand(owner, dispatch.evidence_parameter)?;
            self.static_operand_region_supplier_with_records(
                operand,
                supplying,
                operation_records,
            )?;
            return Ok((std::borrow::Cow::Borrowed(operand), supplying));
        }
        let member = self
            .source_conformance_call_member(owner, call)?
            .ok_or("selected call lost its exact named requirement row")?;
        let namespace = member.implementation.symbol;
        let mut supplier = owner;
        let operand = if let StaticArgumentCall::Expression(_, call) = call
            && call.requirement_application.is_valid()
        {
            let mut operand =
                self.static_operand_from_type_reference(call.requirement_application)?;
            operand.type_reference = call.requirement_application;
            std::borrow::Cow::Owned(operand)
        } else if let Some(receiver) = receiver {
            let path = self
                .expression_table
                .name_path_node(receiver)
                .ok_or("selected call lost its named receiver")?;
            if path.static_application.is_valid() {
                std::borrow::Cow::Borrowed(
                    self.expression_table
                        .static_member(path.static_application)
                        .ok_or("selected call has a stale receiver application")?,
                )
            } else {
                std::borrow::Cow::Owned(self.declaration_operand_from_expression(receiver)?)
            }
        } else if !member.implementation.type_parameters.is_empty() {
            let caller = self
                .machine_by_own_or_state_symbol(owner)
                .ok_or("lexical call lost its source caller")?;
            let selection = self
                .enclosing_map_capture(caller.symbol)?
                .ok_or("lexical call lost its closed map application")?;
            let closed = &selection.conformance_application;
            if !closed.lifetime_arguments.is_empty() {
                return Err("lexical map capture needs its lifetime arguments".into());
            }
            supplier = self
                .static_machine_application(selection.binding_application())
                .lexical_owner;
            std::borrow::Cow::Owned(StaticMachineArgument {
                symbol: closed.declaration,
                application: Some(Box::new(
                    crate::source_state::expression::StaticSymbolApplication {
                        member: Default::default(),
                        lifetime_arguments: Box::new([]),
                        arguments: closed.arguments.clone(),
                    },
                )),
                ..Default::default()
            })
        } else if !member.implementation.lifetime_parameters.is_empty() {
            let caller = self
                .machine_by_own_or_state_symbol(owner)
                .ok_or("lexical call lost its source caller")?;
            let mut scope = caller.symbol;
            let mut visited_inline = [scope; 4];
            let mut visited_inline_len = 0usize;
            let mut visited_overflow: Vec<SymbolHandle> = Vec::new();
            let mut enclosing = None;
            while scope.is_valid()
                && !visited_inline[..visited_inline_len].contains(&scope)
                && !visited_overflow.contains(&scope)
            {
                if visited_inline_len < visited_inline.len() {
                    visited_inline[visited_inline_len] = scope;
                    visited_inline_len += 1;
                } else {
                    visited_overflow.push(scope);
                }
                if let Some((implementation, _)) = self.owned_conformance_realization(scope) {
                    enclosing = Some(implementation);
                    break;
                }
                scope = self.declaration_scope_parent(scope);
            }
            let Some(enclosing) =
                enclosing.filter(|implementation| implementation.symbol == namespace)
            else {
                return Err("selected call receiver lost its complete lifetime tuple".into());
            };
            supplier = enclosing.symbol;
            let lifetime_arguments = enclosing.lifetime_parameters.to_vec().into_boxed_slice();
            std::borrow::Cow::Owned(StaticMachineArgument {
                symbol: namespace,
                application: Some(Box::new(
                    crate::source_state::expression::StaticSymbolApplication {
                        member: Default::default(),
                        lifetime_arguments,
                        arguments: Box::new([]),
                    },
                )),
                ..Default::default()
            })
        } else {
            std::borrow::Cow::Owned(StaticMachineArgument {
                symbol: namespace,
                ..Default::default()
            })
        };
        if operand.symbol != namespace {
            return Err("selected call receiver changed its retained implementation".into());
        }
        let conformance = self
            .conformance_by_symbol(namespace)
            .ok_or("selected call receiver lost its implementation declaration")?;
        let (actual_arguments, actual_lifetimes, has_member) =
            operand
                .application
                .as_ref()
                .map_or((0, 0, false), |application| {
                    (
                        application.arguments.len(),
                        application.lifetime_arguments.len(),
                        application.member.is_valid(),
                    )
                });
        if operand.const_literal.is_some()
            || operand.evidence_projection.is_some()
            || has_member
            || actual_arguments != self.conformance_type_parameters(conformance).len()
            || actual_lifetimes != conformance.lifetime_parameters.len()
        {
            return Err("selected call receiver lost its complete implementation tuple".into());
        }
        let supplier = self.static_operand_region_supplier_with_records(
            &operand,
            supplier,
            operation_records,
        )?;
        Ok((operand, supplier))
    }

    /// Find the original record argument used by this call. An alias must
    /// name the same canonical value and complete schema.
    pub fn source_call_record_operand(
        &self,
        owner: SymbolHandle,
        call: crate::source_state::references::StaticArgumentCall<'_>,
        selected: &crate::source_state::expression::StaticMachineArgument,
        selected_supplier: SymbolHandle,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<Option<SelectedRecordCallOperand>, String> {
        self.source_call_record_operand_with_records(
            owner,
            call,
            selected,
            selected_supplier,
            exact_toolchain_sources,
            None,
        )
    }

    pub fn source_call_record_operand_with_records(
        &self,
        owner: SymbolHandle,
        call: crate::source_state::references::StaticArgumentCall<'_>,
        selected: &crate::source_state::expression::StaticMachineArgument,
        selected_supplier: SymbolHandle,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        operation_records: Option<&crate::source_state::type_identity::OperationRecordTable>,
    ) -> Result<Option<SelectedRecordCallOperand>, String> {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        use crate::source_state::type_identity::{
            DeclaredStaticOperandIdentityRequest, IndexIdentityArgument, OperationRecordTable,
        };

        let application = call.application();
        if !application.is_valid() {
            return Ok(None);
        }
        if !self
            .expression_table
            .static_machine_application_is_valid(application)
        {
            return Err("selected record call has a stale source application".into());
        }
        let Some((parameter, _)) = self.static_record_source_receiver(application)? else {
            return Ok(None);
        };
        let local_records;
        let records = match operation_records {
            Some(records) => records,
            None => {
                local_records = OperationRecordTable::new();
                &local_records
            }
        };
        let identity = |operand: &crate::source_state::expression::StaticMachineArgument,
                        supplier,
                        lifetime_binders: &[(
            crate::source_state::type_identity::LifetimeParameterIdentity,
            usize,
        )]| {
            self.declared_static_operand_identity_with_records(
                DeclaredStaticOperandIdentityRequest {
                    operand: IndexIdentityArgument::StaticArgument(operand),
                    lexical_owner: supplier,
                    binders: &[],
                    lifetime_binders,
                    exact_toolchain_sources,
                },
                Some(records),
            )
            .and_then(|identity| self.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or("selected record operand has no complete canonical identity")
        };
        for frame in self.enclosing_invocation_frames(owner)? {
            let mut bindings = frame
                .bindings
                .iter()
                .filter(|binding| binding.parameter == parameter);
            let Some(binding) = bindings.next() else {
                continue;
            };
            if bindings.next().is_some() {
                return Err("selected record has repeated source operand bindings".into());
            }
            let StaticMachineBindingValue::Const(reference) = binding.value else {
                return Err("selected record was not supplied as its declared Const value".into());
            };
            let actual = self.static_operand_from_type_reference(reference)?;
            let (schema, same_operand) =
                if let crate::source_state::types::TypeReferenceNode::Generic {
                    base_symbol, ..
                } = self.type_reference_table.type_reference(reference)
                    && self.conformance_by_symbol(*base_symbol).is_some()
                {
                    let actual_schema =
                    crate::source_state::trait_definition::AppliedTraitScope::from_conformance_type_reference(
                        self,
                        reference,
                        frame.argument_owner,
                    )
                    .ok_or("selected record lost its named schema construction")?;
                    let schema = self
                        .static_record_schema_in_frame(&frame, parameter, Some(&actual_schema))?
                        .ok_or("selected record receiver has no exact declared schema")?;
                    if actual_schema
                        .matched_schema_scope(self, &schema, true)
                        .is_none()
                    {
                        return Err(
                            "selected record has another declared schema application".into()
                        );
                    }
                    let region_map = if selected_supplier != frame.argument_owner {
                        self.specialization_type_argument_regions(
                            frame.instance,
                            frame.application,
                        )?
                    } else {
                        Vec::new()
                    };
                    let mut actual_lifetime_binders = Vec::with_capacity(region_map.len());
                    let mut selected_lifetime_binders = Vec::with_capacity(region_map.len());
                    for (formal, actual_region) in region_map {
                        let index = if let Some(existing) = actual_lifetime_binders
                            .iter()
                            .position(|(region, _)| *region == actual_region)
                        {
                            existing
                        } else {
                            let next = actual_lifetime_binders.len();
                            actual_lifetime_binders.push((actual_region, next));
                            next
                        };
                        selected_lifetime_binders.push((formal, index));
                    }
                    // A record forwarded through a generic machine keeps the
                    // lifetimes of the caller that wrote it (`Write<'value>` in
                    // `first`, reaching `observe` through `agree`), and the
                    // region map names that caller's regions.
                    let written_owner = self.type_reference_table.operand_lifetime_owner(reference);
                    let actual_supplier = if written_owner.is_valid() {
                        written_owner
                    } else {
                        frame.argument_owner
                    };
                    let same = identity(&actual, actual_supplier, &actual_lifetime_binders)?
                        == identity(selected, selected_supplier, &selected_lifetime_binders)?;
                    (schema, same)
                } else {
                    let schema = self
                        .static_record_schema_in_frame(&frame, parameter, None)?
                        .ok_or("selected record receiver has no exact declared schema")?;
                    let (actual_target, actual_schema, _) = self
                        .resolve_static_record_target(actual.symbol, &schema, true)
                        .map_err(|_| "selected record lost its named schema construction")?;
                    if actual_schema
                        .matched_schema_scope(self, &schema, true)
                        .is_none()
                    {
                        return Err(
                            "selected record has another declared schema application".into()
                        );
                    }
                    let same = if let Ok((selected_target, selected_schema, _)) =
                        self.resolve_static_record_target(selected.symbol, &schema, true)
                        && schema.same_application(self, &selected_schema)
                    {
                        actual_target == selected_target
                            || self
                                .canonical_static_record_target_value_with_records(
                                    actual_target,
                                    exact_toolchain_sources,
                                    Some(records),
                                )
                                .ok()
                                .and_then(|value| value.index_identity())
                                == self
                                    .canonical_static_record_target_value_with_records(
                                        selected_target,
                                        exact_toolchain_sources,
                                        Some(records),
                                    )
                                    .ok()
                                    .and_then(|value| value.index_identity())
                    } else {
                        identity(&actual, frame.argument_owner, &[])?
                            == identity(selected, selected_supplier, &[])?
                    };
                    (schema, same)
                };
            if !same_operand {
                return Err("selected record differs from its exact supplying operand".into());
            }
            let application = schema
                .portable_application_identity(self)
                .and_then(|identity| self.type_identity_text(identity))
                .filter(|identity| !identity.is_empty())
                .ok_or("selected record schema lost its application identity")?;
            return Ok(Some(SelectedRecordCallOperand {
                operand: actual,
                supplier: frame.argument_owner,
                parameter,
                application,
            }));
        }
        Err("selected record receiver has no exact retained supplying application".into())
    }

    pub fn source_call_declaration<'source>(
        &'source self,
        owner: SymbolHandle,
        call: crate::source_state::references::StaticArgumentCall<'_>,
    ) -> Result<CallableDeclaration<'source>, String> {
        for application in call.applications() {
            if !self
                .expression_table
                .static_machine_application_is_valid(application)
            {
                return Err("callable declaration has a stale source application".into());
            }
        }
        let (target, dispatch) = match call {
            crate::source_state::references::StaticArgumentCall::Expression(_, call) => (
                call.target_symbol,
                call.static_requirement_dispatch.is_some(),
            ),
            crate::source_state::references::StaticArgumentCall::Statement(call) => (
                call.target_symbol,
                call.static_requirement_dispatch.is_some(),
            ),
        };
        if !self.symbols.symbols().nodes().is_valid(target) {
            return Err("source call has a stale callable declaration".into());
        }
        if dispatch || self.trait_machine_signature(target).is_some() {
            return self
                .source_call_requirement_signature(owner, call)
                .map(CallableDeclaration::Signature);
        }
        let machine = self
            .machine_by_symbol(target)
            .or_else(|| self.machine_holding_state(target))
            .ok_or("source call has no retained callable declaration")?;
        let Some([state]) = self.machine_states(machine).as_array() else {
            return Err("source call has no unique declared entry state".into());
        };
        if target != machine.symbol && target != state.symbol {
            return Err("source call does not name its declared entry state".into());
        }
        Ok(CallableDeclaration::Machine(machine.symbol))
    }
}

#[derive(Clone, Copy)]
pub struct CallableSignatureShape<'a> {
    pub generic_arity: usize,
    pub parameters: arena::RootRows<'a, StateParameter>,
    pub return_type: TypeReferenceHandle,
}

pub use semantic_vocabulary::CallableShapeMismatch;

/// Preserve declaration order and distinguish a known mismatch from a failed
/// type-identity query. A missing identity is not evidence of a source error.
pub fn compare_callable_signature_shapes<Error>(
    required: CallableSignatureShape<'_>,
    actual: CallableSignatureShape<'_>,
    mut types_match: impl FnMut(TypeReferenceHandle, TypeReferenceHandle) -> Result<bool, Error>,
) -> Result<Vec<CallableShapeMismatch>, Error> {
    if required.generic_arity != actual.generic_arity {
        return Ok(vec![CallableShapeMismatch::GenericArity {
            required: required.generic_arity,
            actual: actual.generic_arity,
        }]);
    }
    if required.parameters.len() != actual.parameters.len() {
        return Ok(vec![CallableShapeMismatch::ParameterArity {
            required: required.parameters.len(),
            actual: actual.parameters.len(),
        }]);
    }
    let mut mismatches = Vec::new();
    for (position, (required, actual)) in required
        .parameters
        .iter()
        .zip(actual.parameters)
        .enumerate()
    {
        if required.is_mutable != actual.is_mutable
            || required.is_const != actual.is_const
            || required.relevance != actual.relevance
        {
            mismatches.push(CallableShapeMismatch::ParameterMode { position });
            continue;
        }
        if !types_match(actual.type_reference, required.type_reference)? {
            mismatches.push(CallableShapeMismatch::ParameterType { position });
        }
    }
    if !types_match(actual.return_type, required.return_type)? {
        mismatches.push(CallableShapeMismatch::ReturnType);
    }
    Ok(mismatches)
}

/// A checked signature normalization uses one elision scope for all formals
/// and the result. Independent per-type identities lose that relationship.
struct CallbackSignatureIdentity<'source> {
    signature: (SymbolHandle, SymbolHandle),
    lifetime_owners: Vec<(SymbolHandle, usize)>,
    parameters: arena::RootRows<'source, StateParameter>,
    result: TypeReferenceHandle,
    binders: Vec<(SymbolHandle, String)>,
    substitutions: &'source [(SymbolHandle, TypeReferenceHandle)],
}

impl CallbackSignatureIdentity<'_> {
    fn types(
        &self,
        program: &crate::source_state::TypedTrees,
        projection: Option<
            &dyn Fn(
                crate::source_state::type_identity::identity_context::SignatureRegion,
            )
                -> crate::source_state::type_identity::identity_context::SignatureRegion,
        >,
    ) -> Result<(Vec<String>, String), &'static str> {
        program
            .signature_types(
                crate::source_state::type_identity::identity_context::SignatureTypeIdentityContext {
                    binders: self.binders.clone(),
                    signature: self.signature,
                    lifetime_owners: &self.lifetime_owners,
                    substitutions: self.substitutions,
                    region_projection: projection,
                },
                self.parameters,
                self.result,
            )
            .map(|(parameters, result, _)| (parameters, result))
            .ok_or("a callable signature has no complete lifetime/type identity")
    }

    fn into_types(
        self,
        program: &crate::source_state::TypedTrees,
        projection: Option<
            &dyn Fn(
                crate::source_state::type_identity::identity_context::SignatureRegion,
            )
                -> crate::source_state::type_identity::identity_context::SignatureRegion,
        >,
    ) -> Result<(Vec<String>, String), &'static str> {
        program
            .signature_types(
                crate::source_state::type_identity::identity_context::SignatureTypeIdentityContext {
                    binders: self.binders,
                    signature: self.signature,
                    lifetime_owners: &self.lifetime_owners,
                    substitutions: self.substitutions,
                    region_projection: projection,
                },
                self.parameters,
                self.result,
            )
            .map(|(parameters, result, _)| (parameters, result))
            .ok_or("a callable signature has no complete lifetime/type identity")
    }
}

impl crate::source_state::TypedTrees {
    /// Compare the complete published type interface after enclosing type
    /// substitutions. Only the callback's own lifetimes may instantiate; the
    /// binder's regions and every captured region remain fixed. This establishes
    /// type correspondence, not proof of the callback's contracts or loans.
    pub fn compare_callback_signature_types(
        &self,
        required: &crate::source_state::signature::StateSignature,
        supplied: &crate::source_state::machine::Machine,
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        corresponding_parameters: &[(SymbolHandle, SymbolHandle)],
    ) -> Result<Vec<CallableShapeMismatch>, &'static str> {
        use crate::source_state::type_identity::identity_context::SignatureRegion;
        use std::cell::{Cell, RefCell};

        let symbols = self.symbols.symbols().nodes();
        if !symbols.is_valid(required.symbol)
            || !symbols.is_valid(supplied.symbol)
            || substitutions.iter().any(|(parameter, actual)| {
                !symbols.is_valid(*parameter) || !self.contains_type_reference(*actual)
            })
            || corresponding_parameters.iter().any(|(required, supplied)| {
                !symbols.is_valid(*required) || !symbols.is_valid(*supplied)
            })
        {
            return Err("a callable signature has a stale declaration or type argument");
        }
        let entry = self
            .machine_states(supplied)
            .first()
            .ok_or("the callback has no entry")?;
        let required_parameters = self.state_signature_parameters(required);
        let supplied_parameters = self.state_parameters(entry);
        if required_parameters.len() != supplied_parameters.len() {
            return Ok(vec![CallableShapeMismatch::ParameterArity {
                required: required_parameters.len(),
                actual: supplied_parameters.len(),
            }]);
        }
        let modes = required_parameters
            .iter()
            .zip(supplied_parameters)
            .enumerate()
            .filter(|(_, (required, supplied))| {
                required.is_mutable != supplied.is_mutable
                    || required.is_const != supplied.is_const
                    || required.relevance != supplied.relevance
            })
            .map(|(position, _)| CallableShapeMismatch::ParameterMode { position })
            .collect::<Vec<_>>();
        if !modes.is_empty() {
            return Ok(modes);
        }
        let (required_binders, supplied_binders) = if corresponding_parameters.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            let mut req_binders = Vec::with_capacity(corresponding_parameters.len());
            let mut sup_binders = Vec::with_capacity(corresponding_parameters.len());
            for (position, &(binder, callback)) in corresponding_parameters.iter().enumerate() {
                let label = format!("$T{position}");
                req_binders.push((binder, label.clone()));
                sup_binders.push((callback, label));
            }
            (req_binders, sup_binders)
        };
        let supplied_owner = self.lifetime_declaration_owner(supplied.symbol);
        let supplied_lifetimes =
            crate::source_state::type_identity::declaration_lifetime_parameters(
                self,
                supplied_owner,
            )
            .ok_or("the callback lost its lifetime declaration")?;
        let required_identity = CallbackSignatureIdentity {
            signature: (required.symbol, required.symbol),
            lifetime_owners: vec![(
                self.lifetime_declaration_owner(required.symbol),
                required.lifetime_parameters.len(),
            )],
            parameters: required_parameters,
            result: required.return_type,
            binders: required_binders,
            substitutions,
        };
        let mut supplied_lifetime_owners = Vec::with_capacity(2);
        if let Some((conformance, _)) = self.owned_conformance_realization(supplied.symbol)
            && !conformance.lifetime_parameters.is_empty()
        {
            supplied_lifetime_owners
                .push((conformance.symbol, conformance.lifetime_parameters.len()));
        }
        supplied_lifetime_owners.push((
            supplied.symbol,
            supplied
                .lifetime_parameters
                .len()
                .max(supplied_lifetimes.len()),
        ));
        let supplied_identity = CallbackSignatureIdentity {
            signature: (supplied.symbol, entry.symbol),
            lifetime_owners: supplied_lifetime_owners,
            parameters: supplied_parameters,
            result: entry.return_type,
            binders: supplied_binders,
            substitutions: &[],
        };
        let mismatches = |required: &(Vec<String>, String), supplied: &(Vec<String>, String)| {
            required
                .0
                .iter()
                .zip(&supplied.0)
                .enumerate()
                .filter(|(_, (required, supplied))| required != supplied)
                .map(|(position, _)| CallableShapeMismatch::ParameterType { position })
                .chain((required.1 != supplied.1).then_some(CallableShapeMismatch::ReturnType))
                .collect::<Vec<_>>()
        };
        // Region projection proposes an instantiation without changing the type
        // normalizer's treatment of nominal types, domains or const arguments.
        // The final complete comparison below is the authority: discovery order
        // alone must never establish correspondence, particularly when domain
        // constraints normalize into a different order.
        let required_regions = RefCell::new(Vec::new());
        let supplied_regions = RefCell::new(Vec::new());
        let erase_required = |region| {
            required_regions.borrow_mut().push(region);
            SignatureRegion::Bound(0)
        };
        let erase_supplied = |region| {
            supplied_regions.borrow_mut().push(region);
            SignatureRegion::Bound(0)
        };
        let required_shape = required_identity.types(self, Some(&erase_required))?;
        let supplied_shape = supplied_identity.types(self, Some(&erase_supplied))?;
        let shape_mismatches = mismatches(&required_shape, &supplied_shape);
        if !shape_mismatches.is_empty() {
            return Ok(shape_mismatches);
        }
        let required_regions = required_regions.into_inner();
        let supplied_regions = supplied_regions.into_inner();
        if required_regions.is_empty() && supplied_regions.is_empty() {
            return Ok(Vec::new());
        }
        if required_regions.len() != supplied_regions.len() {
            return Err("the callable signatures have no complete region correspondence");
        }
        let bound_count = supplied_regions
            .iter()
            .filter_map(|region| match region {
                SignatureRegion::Bound(ordinal) => Some(*ordinal + 1),
                SignatureRegion::Captured(_) | SignatureRegion::Argument { .. } => None,
            })
            .max()
            .unwrap_or(0);
        let mut bindings = vec![None; bound_count];
        for (required, supplied) in required_regions.into_iter().zip(supplied_regions) {
            if let SignatureRegion::Bound(ordinal) = supplied {
                bindings[ordinal].get_or_insert(required);
            }
        }
        let complete = Cell::new(true);
        let instantiate = |region| match region {
            SignatureRegion::Bound(ordinal) => match bindings.get(ordinal).copied().flatten() {
                Some(required) => required,
                None => {
                    complete.set(false);
                    region
                }
            },
            SignatureRegion::Captured(_) | SignatureRegion::Argument { .. } => region,
        };
        let required_types = required_identity.into_types(self, None)?;
        let supplied_types = supplied_identity.into_types(self, Some(&instantiate))?;
        if !complete.get() {
            return Err("a callback lifetime has no complete instantiation");
        }
        Ok(mismatches(&required_types, &supplied_types))
    }
}

#[cfg(test)]
mod invocation_lifetime_tests {
    use super::CallableDeclaration;
    use crate::source_state::type_identity::LifetimeParameterIdentity as Region;
    use crate::source_state::{
        TypedTrees, machine::Machine, name::Identifier, types::TypeReferenceNode,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn invocation_inputs_rebind_exact_nested_regions_and_preserve_foreign_owners() {
        let mut symbols = SymbolTableBuilder::default();
        let source = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("source"));
        let caller = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("caller"));
        let foreign = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("foreign"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let telescope = vec![Identifier::from("items"), Identifier::from("bytes")];
        program.push_machine(Machine {
            symbol: source,
            lifetime_parameters: telescope.clone(),
            ..Default::default()
        });
        program.push_machine(Machine {
            symbol: foreign,
            lifetime_parameters: vec![Identifier::from("bytes")],
            ..Default::default()
        });
        let caller = Machine {
            symbol: caller,
            lifetime_parameters: telescope,
            ..Default::default()
        };
        program.push_machine(caller.clone());
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let inner = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: unit,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::from("bytes")),
            });
        let sequence = program
            .type_reference_table
            .insert(TypeReferenceNode::Slice {
                element_type: inner,
            });
        let outer = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: sequence,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::from("items")),
            });
        for (reference, ordinal) in [(outer, 0), (inner, 1)] {
            program
                .type_reference_table
                .retain_operand_lifetime_owner(reference, source)
                .unwrap();
            program
                .type_reference_table
                .retain_operand_lifetimes(
                    reference,
                    [Region {
                        declaration: source,
                        ordinal,
                    }],
                )
                .unwrap();
        }
        for foreign_inner in [false, true] {
            if foreign_inner {
                program
                    .type_reference_table
                    .retain_operand_lifetimes(
                        inner,
                        [Region {
                            declaration: foreign,
                            ordinal: 0,
                        }],
                    )
                    .unwrap();
            }
            let mut actual_caller = caller.clone();
            let (copied, _) = program
                .instantiate_invocation_signature(
                    &[outer],
                    unit,
                    &[],
                    CallableDeclaration::Machine(source),
                    &mut actual_caller,
                )
                .unwrap();
            let copied = copied[0];
            assert_eq!(
                program.type_reference_table.operand_lifetimes(copied),
                &[Region {
                    declaration: caller.symbol,
                    ordinal: 0
                }]
            );
            let TypeReferenceNode::Reference { referee, .. } =
                program.type_reference_table.type_reference(copied)
            else {
                panic!("outer reference")
            };
            let TypeReferenceNode::Slice { element_type } =
                program.type_reference_table.type_reference(*referee)
            else {
                panic!("nested slice")
            };
            assert_eq!(
                program
                    .type_reference_table
                    .operand_lifetimes(*element_type),
                &[Region {
                    declaration: if foreign_inner {
                        foreign
                    } else {
                        caller.symbol
                    },
                    ordinal: usize::from(!foreign_inner),
                }]
            );
            assert_eq!(
                program.type_reference_table.operand_lifetimes(outer),
                &[Region {
                    declaration: source,
                    ordinal: 0
                }]
            );
        }
        let mut incomplete = caller.clone();
        incomplete.lifetime_parameters.pop();
        assert_eq!(
            program
                .instantiate_invocation_signature(
                    &[outer],
                    unit,
                    &[],
                    CallableDeclaration::Machine(source),
                    &mut incomplete,
                )
                .unwrap_err(),
            "generated caller has a different lifetime telescope"
        );
    }

    #[test]
    fn invocation_data_members_use_the_enclosing_application_region_order() {
        let mut symbols = SymbolTableBuilder::default();
        let data = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Envelope"));
        let caller = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("caller"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        program.push_data_definition(crate::source_state::data::DataDefinition {
            symbol: data,
            name: Identifier::from("Envelope"),
            lifetime_parameters: vec![Identifier::from("stored"), Identifier::from("backing")],
            ..Default::default()
        });
        program.push_machine(Machine {
            symbol: caller,
            lifetime_parameters: vec![Identifier::from("bytes"), Identifier::from("items")],
            ..Default::default()
        });
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let inner = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: unit,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::from("backing")),
            });
        let slice = program
            .type_reference_table
            .insert(TypeReferenceNode::Slice {
                element_type: inner,
            });
        let outer = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: slice,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::from("stored")),
            });
        for (reference, ordinal) in [(outer, 0), (inner, 1)] {
            program
                .type_reference_table
                .retain_operand_lifetime_owner(reference, data)
                .unwrap();
            program
                .type_reference_table
                .retain_operand_lifetimes(
                    reference,
                    [Region {
                        declaration: data,
                        ordinal,
                    }],
                )
                .unwrap();
        }
        let application = program
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: data,
                base_name: Identifier::from("Envelope"),
                lifetime_arguments: vec![Identifier::from("items"), Identifier::from("bytes")],
                arguments: Default::default(),
            });
        let actual = [
            Region {
                declaration: caller,
                ordinal: 1,
            },
            Region {
                declaration: caller,
                ordinal: 0,
            },
        ];
        program
            .type_reference_table
            .retain_operand_lifetime_owner(application, caller)
            .unwrap();
        program
            .type_reference_table
            .retain_operand_lifetimes(application, actual)
            .unwrap();
        let applied = program
            .instantiate_data_member_type(outer, application)
            .unwrap();
        assert_eq!(
            program.type_reference_table.operand_lifetimes(applied),
            &actual[..1]
        );
        let TypeReferenceNode::Reference { referee, .. } = program.type_reference_node(applied)
        else {
            panic!("outer view")
        };
        let TypeReferenceNode::Slice { element_type } = program.type_reference_node(*referee)
        else {
            panic!("typed sequence")
        };
        assert_eq!(
            program
                .type_reference_table
                .operand_lifetimes(*element_type),
            &actual[1..]
        );
        assert_eq!(
            program.type_reference_table.operand_lifetimes(outer),
            &[Region {
                declaration: data,
                ordinal: 0,
            }]
        );
    }

    #[test]
    fn invocation_elision_closes_the_input_tuple_before_relating_its_result() {
        let mut symbols = SymbolTableBuilder::default();
        let data = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Holder"));
        let source = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("source"));
        let caller = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("caller"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        program.push_data_definition(crate::source_state::data::DataDefinition {
            symbol: data,
            name: Identifier::from("Holder"),
            lifetime_parameters: vec![Identifier::from("storage")],
            ..Default::default()
        });
        program.push_machine(Machine {
            symbol: source,
            lifetime_parameters: vec![Identifier::from("unused")],
            ..Default::default()
        });
        let mut caller = Machine {
            symbol: caller,
            lifetime_parameters: vec![Identifier::from("unused")],
            ..Default::default()
        };
        program.push_machine(caller.clone());
        let nominal = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: data,
                name: Identifier::from("Holder"),
            });
        let (inputs, result) = program
            .instantiate_invocation_signature(
                &[nominal],
                nominal,
                &[],
                CallableDeclaration::Machine(source),
                &mut caller,
            )
            .unwrap();
        assert_eq!(caller.lifetime_parameters.len(), 2);
        let expected = [Region {
            declaration: caller.symbol,
            ordinal: 1,
        }];
        for reference in [inputs[0], result] {
            assert_eq!(
                program.type_reference_table.operand_lifetimes(reference),
                &expected
            );
            let TypeReferenceNode::Generic {
                lifetime_arguments, ..
            } = program.type_reference_node(reference)
            else {
                panic!("closed nominal input")
            };
            assert_eq!(lifetime_arguments, &caller.lifetime_parameters[1..]);
        }
        program
            .type_reference_table
            .retain_operand_lifetimes(inputs[0], [Region::default()])
            .unwrap();
        assert!(
            program
                .instantiate_data_member_type(nominal, inputs[0])
                .is_err(),
            "a retained incomplete elision cannot revive a data binder by spelling"
        );
    }
}

#[cfg(test)]
mod callback_signature_tests {
    use super::CallableShapeMismatch;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::DataDefinition;
    use crate::source_state::machine::Machine;
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::{StateParameter, StateSignature};
    use crate::source_state::state::State;
    use crate::source_state::type_identity::LifetimeParameterIdentity;
    use crate::source_state::types::{
        FixedArrayLength, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

    struct Fixture {
        program: TypedTrees,
        required: SymbolHandle,
        callback: SymbolHandle,
        captured: SymbolHandle,
        parameter: SymbolHandle,
        carrier: SymbolHandle,
        unit: TypeReferenceHandle,
    }

    impl Fixture {
        fn new(callback_lifetimes: &[&str]) -> Self {
            let mut symbols = SymbolTableBuilder::default();
            let required =
                symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("required"));
            let callback =
                symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("callback"));
            let captured =
                symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("captured"));
            let parameter =
                symbols.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("T"));
            let carrier = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Carrier"));
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
            for (symbol, names) in [
                (required, &["first", "second"][..]),
                (callback, callback_lifetimes),
                (captured, &["first", "second"][..]),
            ] {
                let mut machine = Machine {
                    symbol,
                    name: Identifier::generated(program.symbols.name(symbol)),
                    lifetime_parameters: names.iter().map(|name| Identifier::from(*name)).collect(),
                    ..Default::default()
                };
                program.push_machine_state(
                    &mut machine,
                    State {
                        symbol,
                        return_type: unit,
                        ..Default::default()
                    },
                );
                program.push_machine(machine);
            }
            program.push_data_definition(DataDefinition {
                symbol: carrier,
                name: Identifier::from("Carrier"),
                lifetime_parameters: vec![Identifier::from("storage")],
                ..Default::default()
            });
            Self {
                program,
                required,
                callback,
                captured,
                parameter,
                carrier,
                unit,
            }
        }

        fn reference(&mut self, tag: Option<&str>) -> TypeReferenceHandle {
            self.program
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: self.unit,
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: tag.map(Identifier::from),
                })
        }

        fn carrier(&mut self, tag: &str) -> TypeReferenceHandle {
            self.program
                .type_reference_table
                .insert(TypeReferenceNode::Generic {
                    base_symbol: self.carrier,
                    base_name: Identifier::from("Carrier"),
                    lifetime_arguments: vec![Identifier::from(tag)],
                    arguments: Default::default(),
                })
        }

        fn check(
            &mut self,
            required: &[TypeReferenceHandle],
            supplied: &[TypeReferenceHandle],
            result: (TypeReferenceHandle, TypeReferenceHandle),
            substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        ) -> Result<Vec<CallableShapeMismatch>, &'static str> {
            let parameters = |references: &[TypeReferenceHandle]| {
                references
                    .iter()
                    .enumerate()
                    .map(|(position, reference)| StateParameter {
                        name: Identifier::generated(format!("value{position}")),
                        type_reference: *reference,
                        ..Default::default()
                    })
                    .collect::<Vec<_>>()
            };
            let required = StateSignature {
                symbol: self.required,
                parameters: self
                    .program
                    .state_parameters
                    .insert_many(parameters(required)),
                return_type: result.0,
                ..Default::default()
            };
            let mut callback = self
                .program
                .machine_by_symbol(self.callback)
                .unwrap()
                .clone();
            callback.states = Default::default();
            let state = State {
                symbol: self.callback,
                parameters: self
                    .program
                    .state_parameters
                    .insert_many(parameters(supplied)),
                return_type: result.1,
                ..Default::default()
            };
            self.program.push_machine_state(&mut callback, state);
            self.program
                .compare_callback_signature_types(&required, &callback, substitutions, &[])
        }
    }

    #[test]
    fn callback_elision_instantiates_to_named_outer_regions() {
        let mut fixture = Fixture::new(&[]);
        let named = fixture.reference(Some("first"));
        let elided = fixture.reference(None);
        let unit = fixture.unit;
        assert!(
            fixture
                .check(&[named, elided], &[elided, elided], (unit, unit), &[])
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn callback_lifetime_cannot_identify_independent_required_inputs() {
        let mut fixture = Fixture::new(&["renamed"]);
        let first = fixture.reference(Some("first"));
        let second = fixture.reference(Some("second"));
        let renamed = fixture.reference(Some("renamed"));
        let unit = fixture.unit;
        assert_eq!(
            fixture
                .check(&[first, second], &[renamed, renamed], (unit, unit), &[])
                .unwrap(),
            vec![CallableShapeMismatch::ParameterType { position: 1 }]
        );
        assert!(
            fixture
                .check(&[first, first], &[renamed, renamed], (unit, unit), &[])
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn callback_result_keeps_its_input_relationship() {
        let mut fixture = Fixture::new(&["left", "right"]);
        let first = fixture.reference(Some("first"));
        let second = fixture.reference(Some("second"));
        let left = fixture.reference(Some("left"));
        let right = fixture.reference(Some("right"));
        assert!(
            fixture
                .check(&[first, second], &[left, right], (first, left), &[])
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            fixture
                .check(&[first, second], &[left, right], (first, right), &[])
                .unwrap(),
            vec![CallableShapeMismatch::ReturnType]
        );
    }

    #[test]
    fn callback_elided_result_uses_the_complete_input_tuple() {
        let mut fixture = Fixture::new(&[]);
        let first = fixture.reference(Some("first"));
        let elided = fixture.reference(None);
        assert!(
            fixture
                .check(&[first], &[elided], (first, elided), &[])
                .unwrap()
                .is_empty()
        );
        assert!(
            fixture
                .check(&[first, first], &[elided, elided], (first, elided), &[])
                .is_err(),
            "ambiguous output elision must not select the first input"
        );
    }

    #[test]
    fn an_unused_binder_does_not_change_an_elided_callback_result() {
        let mut fixture = Fixture::new(&["unused", "source"]);
        let required = fixture.reference(Some("first"));
        let supplied = fixture.reference(Some("source"));
        let elided = fixture.reference(None);
        assert!(
            fixture
                .check(
                    &[required, required],
                    &[supplied, supplied],
                    (required, elided),
                    &[]
                )
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn callback_captures_keep_declaration_identity_despite_equal_spelling() {
        let mut fixture = Fixture::new(&[]);
        let required = fixture.reference(Some("first"));
        let captured = fixture.reference(Some("first"));
        fixture
            .program
            .type_reference_table
            .retain_operand_lifetime_owner(captured, fixture.captured)
            .unwrap();
        fixture
            .program
            .type_reference_table
            .retain_operand_lifetimes(
                captured,
                [LifetimeParameterIdentity {
                    declaration: fixture.captured,
                    ordinal: 0,
                }],
            )
            .unwrap();
        let unit = fixture.unit;
        assert_eq!(
            fixture
                .check(&[required], &[captured], (unit, unit), &[])
                .unwrap(),
            vec![CallableShapeMismatch::ParameterType { position: 0 }]
        );
        assert!(
            fixture
                .check(&[captured], &[captured], (unit, unit), &[])
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn callback_substitution_preserves_nested_carrier_regions() {
        let mut fixture = Fixture::new(&["first"]);
        let context = fixture.carrier("first");
        fixture
            .program
            .type_reference_table
            .retain_operand_lifetime_owner(context, fixture.captured)
            .unwrap();
        fixture
            .program
            .type_reference_table
            .retain_operand_lifetimes(
                context,
                [LifetimeParameterIdentity {
                    declaration: fixture.captured,
                    ordinal: 0,
                }],
            )
            .unwrap();
        let parameter = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: fixture.parameter,
                name: Identifier::from("T"),
            });
        let wrong = fixture.carrier("first");
        let unit = fixture.unit;
        let bindings = [(fixture.parameter, context)];
        assert!(
            fixture
                .check(&[parameter], &[context], (unit, unit), &bindings)
                .unwrap()
                .is_empty()
        );
        assert!(
            fixture
                .check(&[parameter], &[wrong], (unit, unit), &bindings)
                .unwrap()
                .is_empty(),
            "the callback may instantiate its own lifetime to the captured context region"
        );
        fixture
            .program
            .type_reference_table
            .retain_operand_lifetime_owner(wrong, fixture.required)
            .unwrap();
        fixture
            .program
            .type_reference_table
            .retain_operand_lifetimes(
                wrong,
                [LifetimeParameterIdentity {
                    declaration: fixture.required,
                    ordinal: 0,
                }],
            )
            .unwrap();
        assert_eq!(
            fixture
                .check(&[parameter], &[wrong], (unit, unit), &bindings)
                .unwrap(),
            vec![CallableShapeMismatch::ParameterType { position: 0 }]
        );
    }

    #[test]
    fn callback_generic_results_and_arrays_apply_enclosing_type_arguments() {
        let mut fixture = Fixture::new(&[]);
        let parameter = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: fixture.parameter,
                name: Identifier::from("T"),
            });
        let array = |fixture: &mut Fixture, element_type, length| {
            fixture
                .program
                .type_reference_table
                .insert(TypeReferenceNode::FixedArray {
                    element_type,
                    length: FixedArrayLength::Literal(length),
                })
        };
        let required = array(&mut fixture, parameter, 3);
        let unit = fixture.unit;
        let actual = array(&mut fixture, unit, 3);
        let wrong = array(&mut fixture, unit, 4);
        let arguments = fixture
            .program
            .type_reference_table
            .insert_type_reference_handles([required]);
        let required = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: fixture.carrier,
                base_name: Identifier::from("Carrier"),
                lifetime_arguments: vec![Identifier::from("first")],
                arguments,
            });
        let arguments = fixture
            .program
            .type_reference_table
            .insert_type_reference_handles([actual]);
        let actual = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: fixture.carrier,
                base_name: Identifier::from("Carrier"),
                lifetime_arguments: vec![Identifier::from("first")],
                arguments,
            });
        let arguments = fixture
            .program
            .type_reference_table
            .insert_type_reference_handles([wrong]);
        let wrong = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: fixture.carrier,
                base_name: Identifier::from("Carrier"),
                lifetime_arguments: vec![Identifier::from("first")],
                arguments,
            });
        let bindings = [(fixture.parameter, unit)];
        // These are the same captured region rather than a callback-owned tag.
        for reference in [required, actual, wrong] {
            fixture
                .program
                .type_reference_table
                .retain_operand_lifetime_owner(reference, fixture.required)
                .unwrap();
            fixture
                .program
                .type_reference_table
                .retain_operand_lifetimes(
                    reference,
                    [LifetimeParameterIdentity {
                        declaration: fixture.required,
                        ordinal: 0,
                    }],
                )
                .unwrap();
        }
        assert!(
            fixture
                .check(&[], &[], (required, actual), &bindings)
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            fixture
                .check(&[], &[], (required, wrong), &bindings)
                .unwrap(),
            vec![CallableShapeMismatch::ReturnType]
        );
    }

    #[test]
    fn callback_type_actuals_keep_caller_parameters_under_simultaneous_substitution() {
        let mut fixture = Fixture::new(&[]);
        let parameter = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: fixture.parameter,
                name: Identifier::from("T"),
            });
        let actual = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::FixedArray {
                element_type: parameter,
                length: FixedArrayLength::Literal(3),
            });
        let unit = fixture.unit;
        let bindings = [(fixture.parameter, actual)];
        assert!(
            fixture
                .check(&[parameter], &[actual], (unit, unit), &bindings)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn callback_substitution_refuses_an_invalid_type_argument() {
        let mut fixture = Fixture::new(&[]);
        let parameter = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: fixture.parameter,
                name: Identifier::from("T"),
            });
        let unit = fixture.unit;
        let bindings = [(fixture.parameter, TypeReferenceHandle::invalid())];
        assert!(
            fixture
                .check(&[parameter], &[unit], (unit, unit), &bindings)
                .is_err()
        );
    }

    #[test]
    fn callback_substitution_refuses_a_region_without_its_supplier() {
        let mut fixture = Fixture::new(&["first"]);
        let unowned = fixture.carrier("first");
        let parameter = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: fixture.parameter,
                name: Identifier::from("T"),
            });
        let unit = fixture.unit;
        let bindings = [(fixture.parameter, unowned)];
        assert!(
            fixture
                .check(&[parameter], &[unowned], (unit, unit), &bindings)
                .is_err()
        );
    }

    #[test]
    fn callback_substitution_keeps_omitted_context_regions_rigid_and_correlated() {
        let mut fixture = Fixture::new(&["outer", "inner"]);
        let context = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: fixture.carrier,
                base_name: Identifier::from("Carrier"),
                lifetime_arguments: Vec::new(),
                arguments: Default::default(),
            });
        let parameter = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: fixture.parameter,
                name: Identifier::from("T"),
            });
        let required = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: parameter,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
        let inner = fixture.carrier("inner");
        let outer = fixture.carrier("outer");
        let supplied = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: inner,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: Some(Identifier::from("outer")),
            });
        let bindings = [(fixture.parameter, context)];
        assert!(
            fixture
                .check(&[required], &[supplied], (parameter, inner), &bindings)
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            fixture
                .check(&[required], &[supplied], (parameter, outer), &bindings)
                .unwrap(),
            vec![CallableShapeMismatch::ReturnType]
        );
        let unit = fixture.unit;
        let stronger = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: outer,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: Some(Identifier::from("outer")),
            });
        assert_eq!(
            fixture
                .check(&[required], &[stronger], (unit, unit), &bindings)
                .unwrap(),
            vec![CallableShapeMismatch::ParameterType { position: 0 }]
        );
        let captured = fixture.carrier("first");
        fixture
            .program
            .type_reference_table
            .retain_operand_lifetime_owner(captured, fixture.required)
            .unwrap();
        fixture
            .program
            .type_reference_table
            .retain_operand_lifetimes(
                captured,
                [LifetimeParameterIdentity {
                    declaration: fixture.required,
                    ordinal: 0,
                }],
            )
            .unwrap();
        let captured = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: captured,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: Some(Identifier::from("outer")),
            });
        assert_eq!(
            fixture
                .check(&[required], &[captured], (unit, unit), &bindings)
                .unwrap(),
            vec![CallableShapeMismatch::ParameterType { position: 0 }]
        );
    }

    #[test]
    fn callback_identity_keeps_domains_and_reference_access() {
        let mut fixture = Fixture::new(&[]);
        let shared = fixture.reference(None);
        let mutable = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: fixture.unit,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
        let constraints =
            fixture
                .program
                .type_reference_table
                .insert_constraints([TypeConstraintNode::Domain(
                    crate::source_state::types::DomainConstraint {
                        name: Identifier::from("Finite"),
                        subject: crate::source_state::types::DomainConstraintSubject::Value(
                            crate::source_state::types::ValueDomain::Finite,
                        ),
                        ..Default::default()
                    },
                )]);
        let qualified =
            fixture
                .program
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: shared,
                    constraints,
                });
        let unit = fixture.unit;
        assert_eq!(
            fixture
                .check(&[shared], &[mutable], (unit, unit), &[])
                .unwrap(),
            vec![CallableShapeMismatch::ParameterType { position: 0 }]
        );
        assert_eq!(
            fixture
                .check(&[shared], &[qualified], (unit, unit), &[])
                .unwrap(),
            vec![CallableShapeMismatch::ParameterType { position: 0 }]
        );
    }
}
