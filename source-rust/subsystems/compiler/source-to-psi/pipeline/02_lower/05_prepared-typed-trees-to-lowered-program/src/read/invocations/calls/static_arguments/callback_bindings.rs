//! Bind a supplied static callback to its declared requirement and source occurrence.
//! A generic checking frame may inspect a selection authored by a different machine.
use crate::read::refuse_at;
use terminal_check_tables::{Construct, Refusal, RefusalReason, RefusalSite};

use super::{
    AuthoredDeclarationSelectionOccurrenceId, CallTarget, Checked, Expression, ExpressionKind,
    MachineId, Program, Signature, StaticMachineArgument, StaticMachineTarget, SymbolHandle,
    SymbolKind, Unserved,
};

pub(super) fn identity(machine: MachineId, detail: impl Into<String>) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

struct RequiredCallback<'a> {
    parameter: SymbolHandle,
    source: &'a crate::source_state::signature::StateSignature,
    signature: Signature,
}

struct AppliedCallback {
    machine: MachineId,
    callbacks: Vec<terminal_psi::static_reach::StaticReachArgument>,
    captured: Vec<semantic_vocabulary::ScalarType>,
}

struct CallbackConformance {
    selected: MachineId,
    arguments: Vec<terminal_psi::static_reach::StaticReachArgument>,
    ordinal: u32,
}

impl Program<'_> {
    /// A call through a callable parameter is selected by the enclosing
    /// specialization. The authored call still names the parameter itself.
    pub(in crate::read) fn static_machine_target(
        &self,
        id: MachineId,
        target: SymbolHandle,
        binder: SymbolHandle,
    ) -> Checked<(SymbolHandle, Option<StaticMachineTarget>)> {
        if !binder.is_valid() {
            return Ok((target, None));
        }
        let foreign = |what| identity(id, what);
        let owner = self
            .symbols
            .get(id)
            .ok_or_else(|| foreign("static call has no owner"))?;
        let (position, argument) = self
            .typed
            .static_machine_binding(*owner, binder, target)
            .map_err(foreign)?
            .ok_or_else(|| foreign("static call target is not selected by its binder"))?;
        let occurrence = self.static_argument_selection(id, argument)?;
        Ok((
            binder,
            Some(StaticMachineTarget {
                binder,
                position,
                target,
                occurrence,
            }),
        ))
    }

    pub(in crate::read) fn static_argument_selections(
        &self,
        id: MachineId,
        argument: &StaticMachineArgument,
    ) -> Checked<()> {
        if self
            .typed
            .symbols
            .symbols()
            .nodes()
            .is_valid(argument.symbol)
        {
            match self.typed.symbols.get(argument.symbol).kind {
                SymbolKind::Machine | SymbolKind::State => {
                    self.static_argument_selection(id, argument)?;
                }
                SymbolKind::Conformance => {
                    self.static_conformance_selection(id, argument, argument.symbol)?;
                }
                _ => {}
            }
        }
        if let Some(application) = &argument.application {
            for argument in &application.arguments {
                self.static_argument_selections(id, argument)?;
            }
            if application.member.is_valid() {
                let member = self
                    .typed
                    .expression_table
                    .static_member(application.member)
                    .ok_or_else(|| identity(id, "static argument lost its selected member"))?;
                self.static_argument_selections(id, member)?;
            }
        }
        Ok(())
    }

    /// Verify a static conformance argument's authored selection and check that
    /// the package that authored the selection can see `expected`.
    pub(in crate::read) fn static_conformance_selection(
        &self,
        id: MachineId,
        argument: &StaticMachineArgument,
        expected: SymbolHandle,
    ) -> Checked<AuthoredDeclarationSelectionOccurrenceId> {
        let foreign = |what| identity(id, what);
        let conformance = self
            .typed
            .conformance_by_symbol(expected)
            .ok_or_else(|| foreign("static conformance argument lost its declaration"))?;
        let selection = argument
            .authored_selection
            .and_then(|occurrence| self.typed.authored_declaration_selections().get(occurrence))
            .ok_or_else(|| foreign("static conformance argument lost its authored selection"))?;
        use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
        let changed = || foreign("static conformance argument changed its authored selection");
        let selected = selection
            .target()
            .as_resolved()
            .map(|resolved| resolved.selected_symbol())
            .filter(|symbol| self.typed.symbols.symbols().nodes().is_valid(*symbol))
            .ok_or_else(changed)?;
        if !matches!(
            selection.kind(),
            Kind::Conformance | Kind::StaticArgument | Kind::InstalledStaticArgument
        ) {
            return Err(changed());
        }
        // Specialization closes the implementation's arguments, but the selection
        // still names the declaration the caller used to construct it.
        let is_public = if selected == expected {
            conformance.is_public
        } else if argument.symbol == expected
            && self.typed.symbols.get(expected).generated_from == selected
        {
            self.typed
                .conformance_by_symbol(selected)
                .ok_or_else(changed)?
                .is_public
        } else if selected == argument.symbol
            && self.typed.symbols.get(selected).kind == SymbolKind::Const
        {
            self.typed
                .const_declarations()
                .iter()
                .find(|constant| constant.symbol == selected)
                .ok_or_else(changed)?
                .is_public
        } else {
            return Err(changed());
        };
        let selection_source = selection.source_span();
        let file = self
            .typed
            .symbols
            .source_file(selection_source)
            .ok_or_else(|| foreign("static conformance selection has no source file"))?;
        if selection_source.span.start >= selection_source.span.end
            || file
                .source
                .get(selection_source.span.start..selection_source.span.end)
                .is_none()
        {
            return Err(foreign(
                "static conformance selection has no authored source coordinate",
            ));
        }
        self.visible_declaration_from(id, selected, is_public, Some(*selection))?;
        Ok(selection.occurrence_id())
    }

    fn static_argument_selection(
        &self,
        id: MachineId,
        argument: &StaticMachineArgument,
    ) -> Checked<AuthoredDeclarationSelectionOccurrenceId> {
        let foreign = |what| identity(id, what);
        let selection = argument
            .authored_selection
            .and_then(|occurrence| self.typed.authored_declaration_selections().get(occurrence))
            .ok_or_else(|| foreign("static call argument lost its authored selection"))?;
        use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
        if !matches!(
            selection.kind(),
            Kind::StaticArgument | Kind::InstalledStaticArgument
        ) || selection.target().as_resolved().is_none_or(|selected| {
            let selected = selected.selected_symbol();
            if !self.typed.symbols.symbols().nodes().is_valid(selected) {
                return true;
            }
            if selected == argument.symbol || self.instantiates_callable(argument.symbol, selected)
            {
                return false;
            }
            let argument_machine = self.entered_machine(argument.symbol);
            self.entered_machine(selected) != argument_machine
                && !self
                    .typed
                    .named_bound_callable_selection(selected)
                    .ok()
                    .flatten()
                    .is_some_and(|bound| {
                        bound.selected.symbol == argument.symbol
                            || self.entered_machine(bound.selected.symbol) == argument_machine
                    })
        }) {
            return Err(foreign(
                "static call argument changed its authored selection",
            ));
        }
        let selection_source = selection.source_span();
        let file = self
            .typed
            .symbols
            .source_file(selection_source)
            .ok_or_else(|| foreign("static call selection has no source file"))?;
        if selection_source.span.start >= selection_source.span.end
            || file
                .source
                .get(selection_source.span.start..selection_source.span.end)
                .is_none()
        {
            return Err(foreign(
                "static call selection has no authored source coordinate",
            ));
        }
        let target = if self
            .typed
            .trait_machine_signature(argument.symbol)
            .is_some()
        {
            argument.symbol
        } else {
            self.call_target_symbol(id, argument.symbol)?
        };
        self.visible_to_from(id, target, Some(*selection))?;
        Ok(selection.occurrence_id())
    }

    pub(in crate::read) fn forwarded_machine_binders(
        &self,
        id: MachineId,
        target: SymbolHandle,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Checked<Vec<(u32, u32)>> {
        let Some(&owner) = self.symbols.get(id) else {
            return Ok(Vec::new());
        };
        let foreign = |what| identity(id, what);
        if application.is_valid() {
            let forwarded = &self
                .typed
                .expression_table
                .static_machine_application(application)
                .forwarded_machine_binders;
            if !forwarded.is_empty() {
                let arguments = self
                    .typed
                    .expression_table
                    .static_machine_application_arguments(application);
                let mut pairs = Vec::with_capacity(forwarded.len());
                for &(callee_position, binder) in forwarded.iter() {
                    let Some(argument) = arguments.get(callee_position as usize) else {
                        continue;
                    };
                    if let Some(caller_position) = self
                        .typed
                        .static_machine_binding_position(owner, binder, argument.symbol)
                        .map_err(foreign)?
                    {
                        pairs.push((callee_position, caller_position));
                    }
                }
                pairs.sort_unstable_by_key(|&(callee_pos, _)| callee_pos);
                pairs.dedup_by_key(|(callee_pos, _)| *callee_pos);
                return Ok(pairs);
            }
        }
        if !target.is_valid() {
            return Ok(Vec::new());
        }
        let target_machine = self
            .typed
            .machine_by_own_or_state_symbol(target)
            .map_or(target, |machine| machine.symbol);
        let (Ok(Some(caller_instance)), Ok(Some(callee_instance))) = (
            self.typed.machine_instantiation(owner),
            self.typed.machine_instantiation(target_machine),
        ) else {
            return Ok(Vec::new());
        };
        if caller_instance.binding_application() != callee_instance.binding_application() {
            return Ok(Vec::new());
        }
        let bindings = self
            .typed
            .expression_table
            .static_machine_application_bindings(caller_instance.binding_application());
        let pairs = bindings
            .iter()
            .enumerate()
            .filter_map(|(position, binding)| {
                matches!(
                    binding.value,
                    crate::source_state::static_applications::StaticMachineBindingValue::Machine(_)
                )
                .then(|| u32::try_from(position).ok().map(|pos| (pos, pos)))
                .flatten()
            })
            .collect();
        Ok(pairs)
    }

    pub(in crate::read) fn retain_static_reach(
        &self,
        id: MachineId,
        mut call: Expression,
        binding: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        if let Some(binding) = binding {
            let ExpressionKind::Call {
                callee: CallTarget::Machine(_),
                static_reach_binding,
                ..
            } = &mut call.kind
            else {
                return Err(identity(
                    id,
                    "static callback did not retain its exact machine invocation",
                ));
            };
            *static_reach_binding = Some(binding.position);
        }
        Ok(call)
    }

    pub(in crate::read) fn retain_forwarded_binders(
        &self,
        id: MachineId,
        mut call: Expression,
        forwarded: Vec<(u32, u32)>,
    ) -> Checked<Expression> {
        if !forwarded.is_empty() {
            match &mut call.kind {
                ExpressionKind::Call {
                    callee: CallTarget::Machine(_),
                    forwarded_binders,
                    ..
                } => {
                    *forwarded_binders = forwarded;
                }
                ExpressionKind::Call {
                    callee: CallTarget::Boundary { .. },
                    ..
                } => {}
                _ => {
                    return Err(identity(
                        id,
                        "forwarded callback did not retain its exact machine invocation",
                    ));
                }
            }
        }
        Ok(call)
    }

    pub(super) fn callable_application_arguments(
        &mut self,
        caller: MachineId,
        callee: MachineId,
        lexical_owner: SymbolHandle,
        arguments: &[(SymbolHandle, &StaticMachineArgument)],
    ) -> Checked<Vec<terminal_psi::static_reach::StaticReachArgument>> {
        if arguments.is_empty() {
            return Ok(Vec::new());
        }
        let mut bindings = Vec::with_capacity(arguments.len());
        let mut callee_scopes = None;
        for &(parameter, argument) in arguments {
            let required = self
                .typed
                .retained_static_machine_contract(parameter)
                .ok_or_else(|| identity(caller, "callable argument lost its originating contract"))?
                .signature();
            let (mut scope, mut source_scope) = match callee_scopes.take() {
                Some(scopes) => scopes,
                None => {
                    let row = self.machine_context(callee).ok_or_else(|| {
                        identity(caller, "callable argument lost its receiving type scope")
                    })?;
                    (row.scope.clone(), row.source_scope.clone())
                }
            };
            let outer = std::mem::replace(&mut self.scope, scope);
            let outer_source = std::mem::replace(&mut self.source_scope, source_scope);
            let read = self.binder_requirement(parameter, required, &[]);
            source_scope = std::mem::replace(&mut self.source_scope, outer_source);
            scope = std::mem::replace(&mut self.scope, outer);
            callee_scopes = Some((scope, source_scope));
            let requirement = read?;
            let signature = self.machine_signature(requirement)?.clone();
            let checked = self.callback_conformance(
                caller,
                RequiredCallback {
                    parameter,
                    source: required,
                    signature,
                },
                argument,
                lexical_owner,
            )?;
            let position = self.static_reach_parameter(callee, parameter, requirement)?;
            bindings.push(terminal_psi::static_reach::StaticReachArgument {
                parameter: position,
                requirement,
                selected: checked.selected,
                arguments: checked.arguments,
                conformance: checked.ordinal,
            });
        }
        Ok(bindings)
    }

    /// Bind each supplied static record argument to its callee requirement
    /// members so open-reach trait requirements substitute at the call site.
    pub(super) fn record_application_arguments(
        &mut self,
        caller: MachineId,
        callee: MachineId,
        records: &[(
            SymbolHandle,
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )],
    ) -> Checked<Vec<terminal_psi::static_reach::StaticReachArgument>> {
        if records.is_empty() {
            return Ok(Vec::new());
        }
        let mut bindings = Vec::new();
        let mut callee_scopes = None;
        for &(parameter, operand, actual_ref) in records {
            let Some(record) = self.record_parameter(parameter) else {
                return Err(identity(
                    caller,
                    "record argument lost its receiving schema binding",
                ));
            };
            let members: Vec<_> = record
                .account
                .members
                .iter()
                .zip(record.signatures.iter())
                .map(|(member, signature)| {
                    (
                        member.requirement,
                        member.application.clone(),
                        signature.clone(),
                    )
                })
                .collect();
            let (mut callee_scope, mut callee_source_scope, mut callee_const_scope) =
                match callee_scopes.take() {
                    Some(scopes) => scopes,
                    None => {
                        let row = self.machine_context(callee).ok_or_else(|| {
                            identity(caller, "record argument lost its receiving type scope")
                        })?;
                        (
                            row.scope.clone(),
                            row.source_scope.clone(),
                            row.const_scope.clone(),
                        )
                    }
                };
            bindings.reserve(members.len());
            for (member_pos, (req_symbol, member_application, member_sig)) in
                members.into_iter().enumerate()
            {
                let outer_scope = std::mem::replace(&mut self.scope, callee_scope);
                let outer_source = std::mem::replace(&mut self.source_scope, callee_source_scope);
                let outer_const = std::mem::replace(&mut self.const_scope, callee_const_scope);
                let read = self.record_requirement(parameter, member_pos, &member_sig, &[]);
                callee_const_scope = std::mem::replace(&mut self.const_scope, outer_const);
                callee_source_scope = std::mem::replace(&mut self.source_scope, outer_source);
                callee_scope = std::mem::replace(&mut self.scope, outer_scope);
                let requirement = read?;
                let signature = self.machine_signature(requirement)?.clone();
                let (selected, implementation) = if let Some(caller_record) =
                    self.record_parameter(operand)
                {
                    let caller_pos = caller_record
                        .account
                        .members
                        .iter()
                        .position(|member| member.requirement == req_symbol)
                        .ok_or_else(|| {
                            identity(
                                caller,
                                "forwarded record argument lost its matching requirement",
                            )
                        })?;
                    let caller_sig = caller_record.signatures[caller_pos].clone();
                    let caller_req =
                        self.record_requirement(operand, caller_pos, &caller_sig, &[])?;
                    let caller_position =
                        self.static_reach_parameter(caller, operand, caller_req)?;
                    (
                        caller_req,
                        crate::callables::static_contracts::SourceImplementation::Parameter(
                            terminal_psi::static_reach::StaticReachParameter {
                                owner: caller,
                                parameter: caller_position,
                                requirement: caller_req,
                            },
                        ),
                    )
                } else {
                    let conformance =
                        self.typed.conformance_by_symbol(operand).ok_or_else(|| {
                            identity(caller, "record argument has no conformance declaration")
                        })?;
                    let realization = conformance
                        .rows
                        .iter()
                        .find(|row| row.requirement == req_symbol)
                        .map(|row| row.realization_machine)
                        .ok_or_else(|| {
                            identity(
                                caller,
                                "record conformance lost its requirement realization",
                            )
                        })?;
                    let selected = if self
                        .typed
                        .conformance_type_parameters(conformance)
                        .is_empty()
                    {
                        self.machine(realization)?
                    } else {
                        let crate::source_state::types::TypeReferenceNode::Generic {
                            arguments,
                            ..
                        } = self.typed.type_reference_table.type_reference(actual_ref)
                        else {
                            return Err(identity(
                                caller,
                                "generic record conformance lost its applied arguments",
                            ));
                        };
                        let arguments = self
                            .typed
                            .type_reference_table
                            .type_reference_handles(*arguments);
                        self.application(
                            caller,
                            realization,
                            super::ApplicationTypes::SelectedMap(Some(arguments)),
                        )?
                    };
                    self.fixed_contracts
                        .push(crate::read::FixedContract::Interface(selected));
                    (
                        selected,
                        crate::callables::static_contracts::SourceImplementation::Machine(selected),
                    )
                };
                let is_boundary = self
                    .typed
                    .trait_machine_signature(req_symbol)
                    .is_some_and(|(owner, _)| owner.is_boundary);
                let envelope = self.static_envelope(caller, &member_sig, is_boundary)?;
                let conformance = u32::try_from(self.static_contracts.conformances.len())
                    .map_err(|_| identity(caller, "too many record conformance questions"))?;
                self.static_contracts.conformances.push(
                    crate::callables::static_contracts::SourceConformance {
                        declaration: member_sig.symbol,
                        requirement: member_sig.symbol,
                        application: member_application,
                        implementation,
                        captured_scalars: Vec::new(),
                        signature,
                        envelope,
                        provider: None,
                    },
                );
                let position = self.static_reach_parameter(callee, parameter, requirement)?;
                bindings.push(terminal_psi::static_reach::StaticReachArgument {
                    parameter: position,
                    requirement,
                    selected,
                    arguments: Vec::new(),
                    conformance,
                });
            }
            callee_scopes = Some((callee_scope, callee_source_scope, callee_const_scope));
        }
        Ok(bindings)
    }

    /// A closed application must still prove the contracts of the records and callbacks it selects.
    pub(in crate::read) fn closed_argument_requirements(
        &mut self,
        caller: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<()> {
        let foreign = |what| identity(caller, what);
        let Some(crate::source_state::MachineInstantiation::Specialization(receipt)) =
            self.typed.machine_instantiation(symbol).map_err(foreign)?
        else {
            return Ok(());
        };
        self.typed
            .specialization_binding_declaration(receipt)
            .map_err(foreign)?;
        let application = receipt.binding_application;
        let invocation = self
            .typed
            .expression_table
            .static_machine_application(application);
        let lexical_owner = invocation.lexical_owner;
        for (selected, bound) in self
            .typed
            .refined_record_arguments(receipt)
            .map_err(|reason| identity(caller, reason))?
        {
            self.selected_record_bound(caller, selected, &bound)?;
        }
        let contracts = self
            .typed
            .static_callback_requirements(application)
            .map_err(foreign)?;
        for contract in contracts {
            let has_own_static_parameters = self
                .typed
                .state_signature_type_parameters(contract.required)
                .iter()
                .any(|parameter| match parameter.kind {
                    crate::source_state::data::TypeParameterKind::Type => !self
                        .scope
                        .iter()
                        .any(|(binder, _)| *binder == parameter.symbol),
                    crate::source_state::data::TypeParameterKind::Const { .. }
                    | crate::source_state::data::TypeParameterKind::Value { .. } => true,
                    _ => false,
                });
            if has_own_static_parameters {
                self.static_argument_selection(caller, contract.argument)?;
                let witness = crate::CallbackWitness {
                    parameter: contract.parameter,
                    application,
                    lexical_owner,
                    requirement_target: None,
                };
                if !self.callback_witnesses.contains(&witness) {
                    self.callback_witnesses.push(witness);
                }
                continue;
            }
            let signature = self.callback_requirement_signature(caller, contract.required)?;
            self.callback_conformance(
                caller,
                RequiredCallback {
                    parameter: contract.parameter,
                    source: contract.required,
                    signature,
                },
                contract.argument,
                lexical_owner,
            )?;
        }
        Ok(())
    }

    /// Check a polymorphic callback (`Visitor = machine<T>(item: T) -> T`)
    /// supplied with a generic machine (`id<U>(item: U) -> U`) in its own
    /// rigid check form, so every type parameter gets a shared rigid storage
    /// carrier without introducing type-parameter storage into a closed
    /// executable closure.
    pub(crate) fn polymorphic_callback_witness(
        &mut self,
        witness: crate::CallbackWitness,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        let caller = MachineId::new(1).expect("1 is nonzero");
        let foreign = |what| identity(caller, what);
        let (required_signature, argument) = if let Some(target) = witness.requirement_target {
            let closed = self
                .typed
                .closed_requirement_application(target)
                .ok_or_else(|| foreign("polymorphic callback witness lost its requirement"))?;
            let actuals = self
                .typed
                .expression_table
                .static_machine_application_bindings(witness.application);
            let (formal, actual) = closed
                .invocation_contract_parameters
                .iter()
                .zip(actuals)
                .find(|(_, actual)| actual.parameter == witness.parameter)
                .ok_or_else(|| foreign("polymorphic callback witness lost its binding"))?;
            let TypeParameterKind::Machine { contract } = &formal.kind else {
                return Err(foreign(
                    "polymorphic callback witness parameter is not a machine",
                ));
            };
            let crate::source_state::static_applications::StaticMachineBindingValue::Machine(
                selected,
            ) = &actual.value
            else {
                return Err(foreign(
                    "polymorphic callback witness has no selected machine",
                ));
            };
            let required = self
                .typed
                .machine_parameter_contract_view(contract)
                .ok_or_else(|| foreign("polymorphic callback witness lost its contract"))?
                .signature();
            (required, selected)
        } else {
            let contracts = self
                .typed
                .static_callback_requirements(witness.application)
                .map_err(foreign)?;
            let contract = contracts
                .into_iter()
                .find(|contract| contract.parameter == witness.parameter)
                .ok_or_else(|| foreign("polymorphic callback witness lost its contract"))?;
            (contract.required, contract.argument)
        };
        let required_parameters = self
            .typed
            .state_signature_type_parameters(required_signature);
        let required_type_positions: Vec<(u32, SymbolHandle)> = required_parameters
            .iter()
            .enumerate()
            .filter(|(_, parameter)| parameter.kind == TypeParameterKind::Type)
            .map(|(position, parameter)| (position as u32, parameter.symbol))
            .collect();
        let has_value_parameters = required_parameters.iter().any(|parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
            )
        });
        if required_type_positions.is_empty() && !has_value_parameters {
            let signature = self.callback_requirement_signature(caller, required_signature)?;
            self.callback_conformance(
                caller,
                RequiredCallback {
                    parameter: witness.parameter,
                    source: required_signature,
                    signature,
                },
                argument,
                witness.lexical_owner,
            )?;
            return Ok(());
        }
        self.scope = crate::read::type_parameters::rigid_type_scope(required_parameters.iter());
        self.generic_binders
            .extend(required_parameters.iter().map(|parameter| parameter.symbol));
        std::sync::Arc::make_mut(&mut self.source_scope)
            .rigid_parameters
            .extend(required_parameters.iter().map(|parameter| parameter.symbol));
        let (signature, _) = self.applied_requirement_signature(
            caller,
            required_signature,
            crate::read::machine::RequirementValues::Rigid,
        )?;
        self.polymorphic_callback_conformance(
            caller,
            RequiredCallback {
                parameter: witness.parameter,
                source: required_signature,
                signature,
            },
            argument,
            witness.lexical_owner,
            &required_type_positions,
        )?;
        Ok(())
    }

    fn polymorphic_callback_conformance(
        &mut self,
        caller: MachineId,
        required: RequiredCallback<'_>,
        argument: &StaticMachineArgument,
        lexical_owner: SymbolHandle,
        required_type_positions: &[(u32, SymbolHandle)],
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        let RequiredCallback {
            parameter,
            source: required,
            signature,
        } = required;
        let foreign = |reason| identity(caller, reason);
        let supplier = self
            .typed
            .static_operand_region_supplier(argument, lexical_owner)
            .map_err(foreign)?;
        self.static_argument_selection(caller, argument)?;
        let target = self
            .entered_machine(argument.symbol)
            .ok_or_else(|| foreign("supplied callable has no declared machine body"))?;
        let machine = self
            .typed
            .machine_by_symbol(target)
            .ok_or_else(|| foreign("supplied callable has no machine declaration"))?;
        let supplied_type_parameters: Vec<SymbolHandle> = self
            .typed
            .machine_type_parameters(machine)
            .iter()
            .filter(|parameter| parameter.kind == TypeParameterKind::Type)
            .map(|parameter| parameter.symbol)
            .collect();
        if supplied_type_parameters.len() != required_type_positions.len() {
            let source = argument
                .authored_selection
                .and_then(|occurrence| self.typed.authored_declaration_selections().get(occurrence))
                .map(|selection| crate::SourceOrigin::of(selection.source_span()))
                .unwrap_or(crate::SourceOrigin::Unpositioned(
                    crate::Unpositioned::SpanAbsent,
                ));
            return Err(crate::reject(
                caller,
                source,
                "supplied polymorphic callable has a different type parameter count",
            ));
        }
        let mut types = Vec::with_capacity(required_type_positions.len());
        let mut type_sources = Vec::with_capacity(required_type_positions.len());
        for (&(ordinal, _), &supplied_param) in required_type_positions
            .iter()
            .zip(&supplied_type_parameters)
        {
            if let Some(known) = self
                .rigid_storage
                .get(ordinal as usize)
                .and_then(Option::as_ref)
            {
                types.push(crate::body::ValueType::record(known.storage));
                type_sources.push((supplied_param, known.reference));
            } else {
                types.push(crate::body::ValueType::Rigid(
                    terminal_check_tables::values::RigidType(ordinal),
                ));
            }
        }
        let body = self.application(
            caller,
            target,
            super::ApplicationTypes::Machine(types, type_sources),
        )?;
        self.fixed_contracts
            .push(crate::read::FixedContract::Interface(body));
        let application = self
            .typed
            .static_operand_identity(
                crate::source_state::type_identity::StaticOperandIdentityRequest {
                    operand:
                        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            argument,
                        ),
                    lexical_owner: supplier,
                    substitutions: &[],
                },
            )
            .and_then(|identity| self.typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| foreign("callable argument lost its exact application identity"))?;
        let is_boundary = self
            .typed
            .trait_machine_signature(required.symbol)
            .is_some_and(|(owner, _)| owner.is_boundary);
        let envelope = self.static_envelope(caller, required, is_boundary)?;
        self.static_contracts.conformances.push(
            crate::callables::static_contracts::SourceConformance {
                declaration: parameter,
                requirement: required.symbol,
                application,
                implementation: crate::callables::static_contracts::SourceImplementation::Machine(
                    body,
                ),
                captured_scalars: Vec::new(),
                signature,
                envelope,
                provider: None,
            },
        );
        Ok(())
    }

    /// Boundary requirements that are realized by selected providers pass
    /// through ordinary provider resolution and admission.
    pub(super) fn require_ordinary_boundary_call(
        &self,
        _caller: MachineId,
        _requirement: SymbolHandle,
    ) -> Checked<()> {
        Ok(())
    }

    /// The selected requirement owns the substituted callback headers. Every
    /// invocation supplies its own callback selection, even when another call
    /// interned the same closed requirement first.
    pub(super) fn requirement_callbacks(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Checked<()> {
        use crate::source_state::{
            data::TypeParameterKind, static_applications::StaticMachineBindingValue,
        };
        let Some(closed) = self.typed.closed_requirement_application(target) else {
            return Ok(());
        };
        self.require_ordinary_boundary_call(caller, closed.template)?;
        if !closed
            .invocation_contract_parameters
            .iter()
            .any(|parameter| matches!(parameter.kind, TypeParameterKind::Machine { .. }))
        {
            return Ok(());
        }
        let foreign = |detail| identity(caller, detail);
        self.typed
            .require_closed_requirement_call_application(target, application)
            .map_err(foreign)?;
        let lexical_owner = self
            .typed
            .expression_table
            .static_machine_application(application)
            .lexical_owner;
        let actuals = self
            .typed
            .expression_table
            .static_machine_application_bindings(application);
        for (formal, argument) in closed.invocation_contract_parameters.iter().zip(actuals) {
            let TypeParameterKind::Machine { contract } = &formal.kind else {
                continue;
            };
            let StaticMachineBindingValue::Machine(selected) = &argument.value else {
                return Err(foreign("requirement callback has no selected machine"));
            };
            let required = self
                .typed
                .machine_parameter_contract_view(contract)
                .ok_or_else(|| foreign("requirement callback lost its applied contract"))?
                .signature();
            let has_own_static_parameters = self
                .typed
                .state_signature_type_parameters(required)
                .iter()
                .any(|parameter| match parameter.kind {
                    TypeParameterKind::Type => !self
                        .scope
                        .iter()
                        .any(|(binder, _)| *binder == parameter.symbol),
                    TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => true,
                    _ => false,
                });
            if has_own_static_parameters {
                self.static_argument_selection(caller, selected)?;
                let witness = crate::CallbackWitness {
                    parameter: argument.parameter,
                    application,
                    lexical_owner,
                    requirement_target: Some(target),
                };
                if !self.callback_witnesses.contains(&witness) {
                    self.callback_witnesses.push(witness);
                }
                continue;
            }
            let signature = self.callback_requirement_signature(caller, required)?;
            self.callback_conformance(
                caller,
                RequiredCallback {
                    parameter: argument.parameter,
                    source: required,
                    signature,
                },
                selected,
                lexical_owner,
            )?;
        }
        Ok(())
    }

    fn callback_conformance(
        &mut self,
        caller: MachineId,
        required: RequiredCallback<'_>,
        argument: &StaticMachineArgument,
        lexical_owner: SymbolHandle,
    ) -> Checked<CallbackConformance> {
        let RequiredCallback {
            parameter,
            source: required,
            signature,
        } = required;
        let foreign = |reason| identity(caller, reason);
        let supplier = self
            .typed
            .static_operand_region_supplier(argument, lexical_owner)
            .map_err(foreign)?;
        let (implementation, selection) = if self
            .typed
            .symbols
            .symbols()
            .nodes()
            .is_valid(argument.symbol)
            && self.typed.symbols.get(argument.symbol).kind == SymbolKind::MachineParameter
        {
            if argument.application.is_some() {
                return Err(refuse_at(
                    caller,
                    Unserved::Call("a forwarded callback parameter carries another application"),
                ));
            }
            let supplied = self
                .symbols
                .get(caller)
                .and_then(|owner| self.typed.machine_by_symbol(*owner))
                .and_then(|owner| {
                    self.typed
                        .machine_parameter_signature_in(owner, argument.symbol)
                })
                .ok_or_else(|| {
                    foreign("forwarded callback is outside its caller's lexical context")
                })?;
            let projection = self.binder_requirement(argument.symbol, supplied, &[])?;
            let position = self.static_reach_parameter(caller, argument.symbol, projection)?;
            let parameter = terminal_psi::static_reach::StaticReachParameter {
                owner: caller,
                parameter: position,
                requirement: projection,
            };
            (
                crate::callables::static_contracts::SourceImplementation::Parameter(parameter),
                AppliedCallback {
                    machine: projection,
                    callbacks: Vec::new(),
                    captured: Vec::new(),
                },
            )
        } else {
            self.static_argument_selection(caller, argument)?;
            let selection =
                self.selected_callback_body(caller, required.symbol, argument, supplier)?;
            if let Some(binding) = &argument.requirement_binding
                && binding.trait_arguments.is_empty()
                && self
                    .typed
                    .trait_definition_by_symbol(binding.declaring_trait_symbol)
                    .is_some_and(|trait_def| {
                        trait_def.type_parameters.is_empty()
                            && trait_def.lifetime_parameters.is_empty()
                    })
                && let Some(&implementation) = self.symbols.get(selection.machine)
            {
                let witness = crate::ConformanceWitness {
                    declaring_trait: binding.declaring_trait_symbol,
                    requirement: binding.requirement_symbol,
                    implementation,
                    value_arguments: Vec::new(),
                };
                if !self.conformance_witnesses.contains(&witness) {
                    self.conformance_witnesses.push(witness);
                }
            }
            (
                crate::callables::static_contracts::SourceImplementation::Machine(
                    selection.machine,
                ),
                selection,
            )
        };
        let application = self
            .typed
            .static_operand_identity(
                crate::source_state::type_identity::StaticOperandIdentityRequest {
                    operand:
                        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            argument,
                        ),
                    lexical_owner: supplier,
                    substitutions: &[],
                },
            )
            .and_then(|identity| self.typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| foreign("callable argument lost its exact application identity"))?;
        let is_boundary = self
            .typed
            .trait_machine_signature(required.symbol)
            .is_some_and(|(owner, _)| owner.is_boundary);
        let envelope = self.static_envelope(caller, required, is_boundary)?;
        let conformance = u32::try_from(self.static_contracts.conformances.len())
            .map_err(|_| foreign("too many callback conformance questions"))?;
        self.static_contracts.conformances.push(
            crate::callables::static_contracts::SourceConformance {
                declaration: parameter,
                requirement: required.symbol,
                application,
                implementation,
                captured_scalars: selection.captured,
                signature,
                envelope,
                provider: None,
            },
        );
        Ok(CallbackConformance {
            selected: selection.machine,
            arguments: selection.callbacks,
            ordinal: conformance,
        })
    }

    fn selected_callback_body(
        &mut self,
        caller: MachineId,
        required_symbol: SymbolHandle,
        argument: &StaticMachineArgument,
        supplier: SymbolHandle,
    ) -> Checked<AppliedCallback> {
        let target = self
            .entered_machine(argument.symbol)
            .ok_or_else(|| identity(caller, "supplied callable has no declared machine body"))?;
        let actual = if let Some(applied) = &argument.application {
            if applied.member.is_valid()
                || (!applied.lifetime_arguments.is_empty() && !applied.arguments.is_empty())
            {
                return Err(refuse_at(
                    caller,
                    Unserved::Call(
                        "supplied callable has an unsupported member or lifetime application",
                    ),
                ));
            }
            if applied.arguments.is_empty() {
                self.inherited_application_arguments(caller, target)?
            } else {
                Some(self.application_arguments(
                    caller,
                    supplier,
                    target,
                    argument.authored_machine_application,
                    &applied.arguments,
                )?)
            }
        } else {
            self.inherited_application_arguments(caller, target)?
        };
        let selection = if let Some(actual) = actual {
            let body = self.application(
                caller,
                target,
                super::ApplicationTypes::Machine(actual.types, actual.type_sources),
            )?;
            let nested = self.callable_application_arguments(
                caller,
                body,
                actual.lexical_owner,
                &actual.callables,
            )?;
            let captured = actual
                .values
                .iter()
                .map(|value| match value {
                    crate::read::applications::ValueArgument::Scalar(term) => {
                        Ok(term.scalar_type())
                    }
                    crate::read::applications::ValueArgument::Structural { .. }
                    | crate::read::applications::ValueArgument::StructuralCase { .. }
                    | crate::read::applications::ValueArgument::StructuralExpression { .. } => {
                        Err(refuse_at(
                            caller,
                            Unserved::Call("supplied callable has a structural static input"),
                        ))
                    }
                })
                .collect::<Checked<_>>()?;
            AppliedCallback {
                machine: body,
                callbacks: nested,
                captured,
            }
        } else {
            let machine = if let Some((declaring_trait, _)) =
                self.typed.trait_machine_signature(required_symbol)
                && declaring_trait.is_boundary
            {
                self.provider(target, declaring_trait.symbol, required_symbol)?
            } else {
                self.machine(target)?
            };
            AppliedCallback {
                machine,
                callbacks: Vec::new(),
                captured: Vec::new(),
            }
        };
        self.fixed_contracts
            .push(crate::read::FixedContract::Interface(selection.machine));
        Ok(selection)
    }

    /// The source binder and its full applied requirement travel together.
    /// A shared body can then substitute each call's actual callback without
    /// learning an effect from the current set of callers.
    pub(super) fn static_reach_parameter(
        &mut self,
        owner: MachineId,
        parameter: SymbolHandle,
        requirement: MachineId,
    ) -> Checked<u32> {
        let source = self.machine_symbol(owner)?;
        let position = self
            .static_parameter_position(source, parameter)
            .and_then(|position| u32::try_from(position).ok())
            .ok_or_else(|| identity(owner, "static callback lost its exact parameter position"))?;
        let row = terminal_psi::static_reach::StaticReachParameter {
            owner,
            parameter: position,
            requirement,
        };
        match self.static_reach_parameters.binary_search(&row) {
            Ok(_) => {}
            Err(position) => self.static_reach_parameters.insert(position, row),
        }
        Ok(position)
    }
}
