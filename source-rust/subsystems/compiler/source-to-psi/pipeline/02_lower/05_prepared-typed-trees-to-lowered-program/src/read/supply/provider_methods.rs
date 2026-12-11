//! Match each closed public method to the body that was prepared for its arguments.

use crate::publication::identity as foreign;
use crate::read::Program;
use crate::source_state::machine::Machine;
use crate::source_state::signature::StateSignature;
use crate::source_state::trait_definition::AppliedTraitScope;
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

impl<'program> Program<'program> {
    pub(in crate::read) fn conformance_method_bodies(
        &mut self,
        context: MachineId,
        application: &AppliedTraitScope<'program>,
        required: &'program StateSignature,
        supplied: &'program Machine,
    ) -> Checked<Vec<(&'program StateSignature, &'program Machine)>> {
        let typed = self.typed;
        if required.type_parameters.is_empty() && required.conformance_bounds.is_empty() {
            let header = typed
                .conformance_requirement_header(application, required.symbol)
                .or_else(|| {
                    application
                        .keeps_declared_signatures(typed)
                        .then_some(required)
                })
                .ok_or_else(|| {
                    foreign(context, "conformance lost its prepared requirement header")
                })?;
            return Ok(vec![(header, supplied)]);
        }
        if !self.generic_templates.contains(&supplied.symbol) {
            self.generic_templates.push(supplied.symbol);
        }
        let defect = |reason| foreign(context, reason);
        let mut members = Vec::new();
        for receipt in typed
            .machine_specializations
            .iter()
            .filter(|receipt| receipt.template == supplied.symbol)
        {
            let Some(closed) =
                self.provider_method_requirement(context, receipt.instance, required.symbol)?
            else {
                continue;
            };
            if !typed.requirement_application_matches_contract_scope(closed.symbol, application) {
                return Err(defect(
                    "the selected method belongs to another trait application",
                ));
            }
            let body =
                self.required_machine(context, receipt.instance, "selected method instance")?;
            members.push((closed, body));
        }
        members.sort_unstable_by_key(|(header, _)| {
            (header.symbol.arena_index(), header.symbol.generation())
        });
        if members
            .windows(2)
            .any(|pair| pair[0].0.symbol == pair[1].0.symbol)
        {
            return Err(defect(
                "the selected method has two bodies for the same public arguments",
            ));
        }
        Ok(members)
    }

    /// Read the public header in the implementation's static parameter scope.
    /// Each declaration owns its binder names. Their order and declared bounds
    /// determine which parameter in the body stands for a public parameter.
    pub(in crate::read) fn with_method_parameters<T>(
        &mut self,
        context: MachineId,
        member: &Machine,
        required: &StateSignature,
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        use crate::source_state::data::TypeParameterKind;
        let typed = self.typed;
        let parameters = typed.state_signature_type_parameters(required);
        if !parameters.iter().any(|parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::Type
                    | TypeParameterKind::Const { .. }
                    | TypeParameterKind::Value { .. }
                    | TypeParameterKind::Machine { .. }
                    | TypeParameterKind::Implementation
            )
        }) {
            return read(self);
        }
        let member_type_parameters = typed.machine_type_parameters(member);
        let member_parameters = typed.machine_callable_parameters(member);
        let origin = typed.symbols.symbol_source_span(member.symbol).map_or(
            crate::SourceOrigin::Unpositioned(crate::Unpositioned::ConformanceWitness),
            crate::SourceOrigin::of,
        );
        if parameters.len() != member_parameters.len() {
            return Err(crate::reject(
                context,
                origin,
                "the requirement and its implementation declare different numbers of static parameters",
            ));
        }
        let mut bindings = Vec::new();
        let mut sources = Vec::new();
        let has_type_parameter = parameters
            .iter()
            .any(|parameter| parameter.kind == TypeParameterKind::Type);
        let template_parameters = if has_type_parameter {
            let authored = typed.lifetime_declaration_owner(member.symbol);
            typed
                .closed_requirement_application(required.symbol)
                .map(|closed| closed.template)
                .or_else(|| {
                    typed
                        .owned_conformance_realization(authored)
                        .map(|(_, row)| row.requirement)
                })
                .and_then(|req| typed.trait_machine_signature(req))
                .map(|(_, signature)| typed.state_signature_type_parameters(signature))
        } else {
            None
        };
        for (index, (public, private)) in
            parameters.iter().zip(member_parameters.iter()).enumerate()
        {
            if matches!(
                public.kind,
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
            ) {
                if matches!(
                    private.kind,
                    TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
                ) && let Some(reference) = typed
                    .type_reference_table
                    .find_named_type_reference(private.symbol)
                {
                    sources.push((public.symbol, reference));
                }
                continue;
            }
            if public.kind != TypeParameterKind::Type {
                continue;
            }
            if private.kind != TypeParameterKind::Type
                || crate::source_state::data::type_parameter_demands_stronger_properties(
                    public, private,
                )
            {
                return Err(crate::reject(
                    context,
                    origin,
                    "the method implementation gives a public type parameter a different contract",
                ));
            }
            let value = self
                .scope
                .iter()
                .find_map(|(symbol, ty)| (*symbol == private.symbol).then_some(*ty))
                .ok_or_else(|| foreign(context, "the implementation lost its type parameter"))?;
            bindings.push((public.symbol, value));
            let private_reference = typed
                .type_reference_table
                .find_named_type_reference(private.symbol);
            if let Some(reference) = private_reference {
                sources.push((public.symbol, reference));
            }
            if let Some(template_public) = template_parameters.and_then(|params| params.get(index))
                && template_public.symbol != public.symbol
                && template_public.kind == TypeParameterKind::Type
            {
                bindings.push((template_public.symbol, value));
                if let Some(reference) = private_reference {
                    sources.push((template_public.symbol, reference));
                }
            }
        }
        let outer = self.extended_source_scope(sources);
        let previous = std::mem::replace(&mut self.source_scope, outer);
        let previous_len = self.scope.len();
        self.scope.extend(bindings);
        let result = (|| {
            for (public, private) in parameters.iter().zip(member_parameters.iter()) {
                match (&public.kind, &private.kind) {
                    (
                        TypeParameterKind::Machine { contract: required },
                        TypeParameterKind::Machine { .. },
                    ) => {
                        let Some(TypeParameterKind::Machine {
                            contract: implementation,
                        }) = member_type_parameters
                            .iter()
                            .find(|parameter| parameter.symbol == private.symbol)
                            .map(|parameter| &parameter.kind)
                        else {
                            return Err(foreign(
                                context,
                                "the implementation callback lost its declared contract",
                            ));
                        };
                        self.match_method_callback(
                            context,
                            origin,
                            public.symbol,
                            private.symbol,
                            required,
                            implementation,
                        )?;
                    }
                    (TypeParameterKind::Machine { .. }, _)
                    | (_, TypeParameterKind::Machine { .. }) => {
                        return Err(crate::reject(
                            context,
                            origin,
                            "the method and its requirement disagree on a callable parameter",
                        ));
                    }
                    (TypeParameterKind::Implementation, TypeParameterKind::Implementation) => {
                        let mut public_bounds = required
                            .conformance_bounds
                            .iter()
                            .filter(|bound| bound.binder == public.symbol);
                        let mut private_bounds = member
                            .conformance_bounds
                            .iter()
                            .filter(|bound| bound.binder == private.symbol);
                        let ((Some(public_bound), None), (Some(private_bound), None)) = (
                            (public_bounds.next(), public_bounds.next()),
                            (private_bounds.next(), private_bounds.next()),
                        ) else {
                            return Err(crate::read::unavailable(
                                context,
                                "the method and its requirement need one exact bound per implementation parameter",
                            ));
                        };
                        let mut arguments_match = public_bound.trait_symbol
                            == private_bound.trait_symbol
                            && public_bound.lifetime_arguments == private_bound.lifetime_arguments
                            && public_bound.arguments.len() == private_bound.arguments.len();
                        if arguments_match {
                            for (left, right) in public_bound
                                .arguments
                                .iter()
                                .zip(private_bound.arguments.iter())
                            {
                                if *left != *right
                                    && self.value_type(context, *left)?
                                        != self.value_type(context, *right)?
                                {
                                    arguments_match = false;
                                    break;
                                }
                            }
                        }
                        if !arguments_match {
                            return Err(crate::reject(
                                context,
                                origin,
                                "the method and its requirement disagree on an implementation evidence bound",
                            ));
                        }
                    }
                    (TypeParameterKind::Implementation, _)
                    | (_, TypeParameterKind::Implementation) => {
                        return Err(crate::reject(
                            context,
                            origin,
                            "the method and its requirement disagree on an implementation parameter",
                        ));
                    }
                    _ => {}
                }
            }
            if required.conformance_bounds.len() != member.conformance_bounds.len() {
                return Err(crate::reject(
                    context,
                    origin,
                    "the method and its requirement declare different conformance bounds",
                ));
            }
            read(self)
        })();
        self.scope.truncate(previous_len);
        self.source_scope = previous;
        result
    }

    /// A provider's body can use only the callback contract available to
    /// everyone calling the public requirement, including its effect ceiling.
    /// Callback parameters are contravariant: when the provider asks for a
    /// different contract or envelope with the same calling shape, emit a
    /// static conformance question so Stage 06 proves that the public callback
    /// contract refines the provider's callback contract.
    fn match_method_callback(
        &mut self,
        context: MachineId,
        origin: crate::SourceOrigin,
        public_parameter: SymbolHandle,
        private_parameter: SymbolHandle,
        required: &'program crate::source_state::data::MachineParameterContract,
        implementation: &'program crate::source_state::data::MachineParameterContract,
    ) -> Checked<()> {
        use crate::source_state::data::MachineParameterContract;
        let same_nominal = match (required, implementation) {
            (MachineParameterContract::Structural(_), MachineParameterContract::Structural(_))
            | (
                MachineParameterContract::RequirementIdentity,
                MachineParameterContract::RequirementIdentity,
            ) => true,
            (
                MachineParameterContract::Nominal {
                    receiving_trait: req_receiving,
                    receiving_arguments: req_receiving_args,
                    trait_definition: req_trait,
                    requirement: req_requirement,
                    trait_arguments: req_trait_args,
                    ..
                },
                MachineParameterContract::Nominal {
                    receiving_trait: impl_receiving,
                    receiving_arguments: impl_receiving_args,
                    trait_definition: impl_trait,
                    requirement: impl_requirement,
                    trait_arguments: impl_trait_args,
                    ..
                },
            ) if req_receiving == impl_receiving
                && req_trait == impl_trait
                && req_requirement == impl_requirement
                && req_receiving_args.len() == impl_receiving_args.len()
                && req_trait_args.len() == impl_trait_args.len() =>
            {
                let mut arguments_match = true;
                for (left, right) in req_receiving_args
                    .iter()
                    .chain(req_trait_args.iter())
                    .zip(impl_receiving_args.iter().chain(impl_trait_args.iter()))
                {
                    if *left == *right {
                        continue;
                    }
                    if self.value_type(context, *left)? != self.value_type(context, *right)? {
                        arguments_match = false;
                        break;
                    }
                }
                arguments_match
            }
            _ => false,
        };
        if !same_nominal {
            return Err(crate::reject(
                context,
                origin,
                "the method and its requirement need the same nominal callback selection",
            ));
        }
        let signature = |contract| {
            self.typed
                .machine_parameter_contract_view(contract)
                .map(|view| view.signature())
        };
        let required = signature(required)
            .ok_or_else(|| foreign(context, "the public callback has no checked contract"))?;
        let implementation = signature(implementation).ok_or_else(|| {
            foreign(
                context,
                "the implementation callback has no checked contract",
            )
        })?;
        let has_value_parameters = |sig: &StateSignature| {
            self.typed
                .state_signature_type_parameters(sig)
                .iter()
                .any(|param| {
                    matches!(
                        param.kind,
                        crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                    )
                })
        };
        let public_has_values = has_value_parameters(required);
        let private_has_values = has_value_parameters(implementation);
        let public_values = if public_has_values {
            crate::read::machine::RequirementValues::Rigid
        } else {
            crate::read::machine::RequirementValues::Bound(&[])
        };
        let private_values = if private_has_values {
            crate::read::machine::RequirementValues::Rigid
        } else {
            crate::read::machine::RequirementValues::Bound(&[])
        };
        let (public_signature, _) =
            self.applied_requirement_signature(context, required, public_values)?;
        let (private_signature, _) =
            self.applied_requirement_signature(context, implementation, private_values)?;
        let required_is_boundary = self
            .typed
            .trait_machine_signature(required.symbol)
            .is_some_and(|(owner, _)| owner.is_boundary);
        let implementation_is_boundary = self
            .typed
            .trait_machine_signature(implementation.symbol)
            .is_some_and(|(owner, _)| owner.is_boundary);
        let public_envelope = self.static_envelope(context, required, required_is_boundary)?;
        let private_envelope =
            self.static_envelope(context, implementation, implementation_is_boundary)?;
        if !self.same_signature(
            context,
            &private_signature,
            &public_signature,
            required.symbol,
        )? || public_signature.erased != private_signature.erased
            || public_has_values != private_has_values
            || required.service_reach_is_installation_bound
                != implementation.service_reach_is_installation_bound
        {
            return Err(crate::reject(
                context,
                origin,
                "the method requires a different callback contract from its public requirement",
            ));
        }
        let public_requirement = if public_has_values {
            self.rigid_binder_requirement(public_parameter, required)?
        } else {
            self.binder_requirement(public_parameter, required, &[])?
        };
        let same_behavior = public_signature.operational == private_signature.operational
            && public_signature.membership_requires == private_signature.membership_requires
            && public_signature.membership_ensures == private_signature.membership_ensures
            && public_signature.content_ensures == private_signature.content_ensures
            && public_signature.requires == private_signature.requires
            && public_signature.ensures == private_signature.ensures
            && public_signature.crashes == private_signature.crashes
            && public_signature.reaches == private_signature.reaches
            && public_signature.invokes == private_signature.invokes
            && public_signature.termination == private_signature.termination
            && public_signature.ranking == private_signature.ranking
            && public_envelope == private_envelope;
        if !same_behavior {
            let application = format!(
                "method-callback:{}:{}:{}:{}",
                context.get(),
                public_parameter.arena_index(),
                private_parameter.arena_index(),
                public_requirement.get(),
            );
            let source_impl = crate::callables::static_contracts::SourceImplementation::Requirement(
                public_requirement,
            );
            if !self.static_contracts.conformances.iter().any(|existing| {
                existing.declaration == private_parameter
                    && existing.requirement == implementation.symbol
                    && existing.application == application
                    && existing.implementation == source_impl
            }) {
                self.static_contracts.conformances.push(
                    crate::callables::static_contracts::SourceConformance {
                        declaration: private_parameter,
                        requirement: implementation.symbol,
                        application,
                        implementation: source_impl,
                        captured_scalars: Vec::new(),
                        signature: private_signature,
                        envelope: private_envelope,
                        provider: None,
                    },
                );
            }
        }
        Ok(())
    }

    /// Recover the public arguments used to specialize a selected provider.
    /// The requirement and implementation declare different binder symbols.
    pub(in crate::read) fn provider_method_requirement(
        &self,
        id: MachineId,
        machine: SymbolHandle,
        template: SymbolHandle,
    ) -> Checked<Option<&'program StateSignature>> {
        let typed = self.typed;
        let defect = |reason| foreign(id, reason);
        let Some(crate::source_state::MachineInstantiation::Specialization(receipt)) =
            typed.machine_instantiation(machine).map_err(defect)?
        else {
            return Ok(None);
        };
        if !typed
            .expression_table
            .static_machine_application_is_valid(receipt.binding_application)
        {
            return Err(defect("the selected method lost its static arguments"));
        }
        let actual = typed
            .expression_table
            .static_machine_application(receipt.binding_application);
        let Some(closed) = typed.closed_requirement_application(actual.registration_operation)
        else {
            return Ok(None);
        };
        typed
            .specialization_binding_declaration(receipt)
            .map_err(defect)?;
        if closed.template != template || actual.binding_declaration != receipt.template {
            return Err(defect(
                "the selected method belongs to another requirement or implementation",
            ));
        }
        typed
            .require_closed_requirement_call_application(
                closed.signature.symbol,
                closed.application,
            )
            .map_err(defect)?;
        let public = typed
            .expression_table
            .static_machine_application(closed.application);
        let arguments = typed
            .expression_table
            .static_machine_application_arguments(closed.application);
        let bindings = typed
            .expression_table
            .static_machine_application_bindings(receipt.binding_application);
        if bindings.len() != arguments.len() {
            return Err(defect(
                "the selected method and its public requirement take different numbers of arguments",
            ));
        }
        let template_machine = typed
            .machine_by_symbol(receipt.template)
            .ok_or_else(|| defect("the selected method lost its template declaration"))?;
        let template_parameters = typed.machine_callable_parameters(template_machine);
        for (binding, argument) in bindings.iter().zip(arguments) {
            let parameter = template_parameters
                .iter()
                .find(|parameter| parameter.symbol == binding.parameter)
                .ok_or_else(|| defect("the selected method lost its declared parameter"))?;
            if !typed.static_binding_matches_argument(
                &parameter.kind,
                &binding.value,
                argument,
                public.lexical_owner,
                actual.lexical_owner,
            ) {
                return Err(defect(
                    "the selected method has a different argument for a public requirement parameter",
                ));
            }
        }
        Ok(Some(closed.signature))
    }

    /// The body a named call enters for a member its conformance supplies.
    /// A generic member (`machine keep<T>`) is entered at the instance stage
    /// 04 prepared for the call's own closed requirement application,
    /// `Keep::keep<u8>` for `Local::keep::<u8>(x)`; any other member is its
    /// own body. Without that prepared instance the generic body is left as
    /// selected, and reading it refuses the call.
    pub(in crate::read) fn selected_member_instance(
        &self,
        id: MachineId,
        call: crate::source_state::references::StaticArgumentCall<'_>,
        member: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Checked<SymbolHandle> {
        let typed = self.typed;
        let target = match call {
            crate::source_state::references::StaticArgumentCall::Expression(_, call) => {
                call.target_symbol
            }
            crate::source_state::references::StaticArgumentCall::Statement(call) => {
                call.target_symbol
            }
        };
        if typed.closed_requirement_application(target).is_none() {
            return Ok(member);
        }
        let generic = typed.machine_by_symbol(member).is_some_and(|machine| {
            !machine.type_parameters.is_empty() || !machine.conformance_bounds.is_empty()
        });
        if !generic {
            return Ok(member);
        }
        let mut selected = None;
        for receipt in typed
            .machine_specializations
            .iter()
            .filter(|receipt| receipt.template == member)
        {
            if self
                .provider_method_requirement(id, receipt.instance, requirement)?
                .is_some_and(|closed| closed.symbol == target)
            {
                if selected.is_some_and(|known| known != receipt.instance) {
                    return Err(foreign(
                        id,
                        "the selected member has two bodies for the same public arguments",
                    ));
                }
                selected = Some(receipt.instance);
            }
        }
        Ok(selected.unwrap_or(member))
    }
}
