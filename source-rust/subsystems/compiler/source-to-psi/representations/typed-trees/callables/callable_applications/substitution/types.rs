use super::super::{
    CallableApplication, CallableLifetimeBinding, CallableLifetimeOrigin, CopiedCallableBody,
    SymbolHandle, TypedTrees, data, lifetime_parameter_identity, signature, types,
};

impl TypedTrees {
    pub(crate) fn apply_refinement_postconditions(
        &mut self,
        receiving: &mut signature::StateSignature,
        declared: &signature::StateSignature,
        environment: &crate::source_state::trait_definition::TraitApplicationEnvironment,
    ) -> Result<(), &'static str> {
        let parameters = self.state_signature_parameters(declared);
        let actual_parameters = self.state_signature_parameters(receiving);
        let type_parameters = self.state_signature_type_parameters(declared);
        let actual_types = self.state_signature_type_parameters(receiving);
        if parameters.len() != actual_parameters.len()
            || type_parameters.len() != actual_types.len()
            || declared.lifetime_parameters.len() != receiving.lifetime_parameters.len()
        {
            return Err("refinement postcondition lost its inherited callable telescope");
        }
        if self.state_signature_contracts(declared).is_empty() {
            return Ok(());
        }
        let symbols = std::iter::once((declared.symbol, receiving.symbol))
            .chain(
                parameters
                    .iter()
                    .zip(actual_parameters)
                    .map(|(formal, actual)| (formal.symbol, actual.symbol)),
            )
            .chain(
                type_parameters
                    .iter()
                    .zip(actual_types)
                    .map(|(formal, actual)| (formal.symbol, actual.symbol)),
            )
            .collect();
        let source_binders = parameters
            .iter()
            .map(|parameter| (parameter.name.clone(), parameter.symbol))
            .chain(
                type_parameters
                    .iter()
                    .map(|parameter| (parameter.name.clone(), parameter.symbol)),
            )
            .collect();
        let lifetimes = declared
            .lifetime_parameters
            .iter()
            .zip(&receiving.lifetime_parameters)
            .enumerate()
            .map(|(ordinal, (parameter, argument))| CallableLifetimeBinding {
                parameter: parameter.clone(),
                argument: argument.clone(),
                region: crate::source_state::type_identity::LifetimeParameterIdentity {
                    declaration: receiving.symbol,
                    ordinal,
                },
                origin: CallableLifetimeOrigin::Rigid,
            })
            .collect();
        let mut application = self.materialize_trait_application(environment)?;
        application.region_scope = declared.symbol;
        application.trait_region_application =
            Some((environment.clone(), environment.frame_count()));
        application.static_argument_owner = environment.argument_owner();
        application.symbols = symbols;
        application.source_binders = source_binders;
        application.lifetimes = lifetimes;
        let contracts = self.state_signature_contracts(receiving).to_vec();
        let additions = self.state_signature_contracts(declared).to_vec();
        let mut combined = Vec::with_capacity(contracts.len() + additions.len());
        combined.extend(contracts);
        for mut contract in additions {
            if contract.kind != signature::SignatureContractKind::Ensures {
                return Err("refinement postconditions cannot add caller obligations");
            }
            contract.facts = application.facts(self, contract.facts)?;
            combined.push(contract);
        }
        receiving.contracts = self.signature_contracts.insert_many(combined);
        Ok(())
    }

    pub fn apply_callable_result_type(
        &mut self,
        original: types::TypeReferenceHandle,
        lifetimes: &[(
            crate::source_state::name::Identifier,
            Option<crate::source_state::name::Identifier>,
        )],
        declaration: SymbolHandle,
    ) -> Result<types::TypeReferenceHandle, &'static str> {
        let mut application = CallableApplication {
            region_scope: declaration,
            ..CallableApplication::default()
        };
        for (parameter, argument) in lifetimes {
            if let Some(argument) = argument {
                application.lifetimes.push(CallableLifetimeBinding {
                    parameter: parameter.clone(),
                    argument: argument.clone(),
                    region: Default::default(),
                    origin: CallableLifetimeOrigin::Lexical,
                });
            } else {
                application.elided_lifetimes.push(parameter.clone());
            }
        }
        application.type_reference(self, original)
    }

    pub fn apply_callable_type(
        &mut self,
        original: types::TypeReferenceHandle,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
        lifetimes: &[(
            crate::source_state::name::Identifier,
            crate::source_state::name::Identifier,
        )],
        declaration: SymbolHandle,
    ) -> Result<types::TypeReferenceHandle, &'static str> {
        self.apply_callable_type_in_scope(
            original,
            substitutions,
            lifetimes,
            declaration,
            declaration,
            &[],
        )
    }

    /// The declaration owns the formal regions; the supplier owns actual
    /// regions. Supplied type operands retain their independent existing owner.
    pub fn apply_callable_type_in_scope(
        &mut self,
        original: types::TypeReferenceHandle,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
        lifetimes: &[(
            crate::source_state::name::Identifier,
            crate::source_state::name::Identifier,
        )],
        declaration: SymbolHandle,
        supplier: SymbolHandle,
        supplied_regions: &[crate::source_state::type_identity::LifetimeParameterIdentity],
    ) -> Result<types::TypeReferenceHandle, &'static str> {
        if !supplied_regions.is_empty() && supplied_regions.len() != lifetimes.len() {
            return Err("applied callable type has an incomplete supplied region roster");
        }
        let lifetimes = lifetimes.iter().enumerate().map(|(ordinal, (parameter, argument))| {
            let region = if supplied_regions.is_empty() {
                lifetime_parameter_identity(self, supplier, argument.as_str())
                    .ok_or("applied callable type region lost its exact supplying declaration")?
            } else {
                let region = supplied_regions[ordinal];
                if crate::source_state::type_identity::lifetime_parameter_name(self, region) != Some(argument) {
                    return Err("applied callable type region differs from its retained declaration ordinal");
                }
                region
            };
            Ok(CallableLifetimeBinding {
                parameter: parameter.clone(), argument: argument.clone(), region,
                origin: CallableLifetimeOrigin::Lexical,
            })
        }).collect::<Result<Vec<_>, &'static str>>()?;
        CallableApplication {
            region_scope: declaration,
            static_argument_owner: supplier,
            types: substitutions.to_vec(),
            lifetimes,
            ..CallableApplication::default()
        }
        .type_reference(self, original)
    }

    /// Close the whole invocation signature in input order. Elided inputs
    /// introduce private caller binders once; the result uses the same policy
    /// as callable schemas, before any recursive value construction occurs.
    pub fn instantiate_invocation_signature(
        &mut self,
        parameters: &[types::TypeReferenceHandle],
        result: types::TypeReferenceHandle,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
        declaration: crate::source_state::callable_signature_shapes::CallableDeclaration<'_>,
        caller: &mut crate::source_state::machine::Machine,
    ) -> Result<(Vec<types::TypeReferenceHandle>, types::TypeReferenceHandle), &'static str> {
        let declared = declaration.lifetime_parameters(self)?.to_vec();
        if declared != caller.lifetime_parameters {
            return Err("generated caller has a different lifetime telescope");
        }
        let positions = self.machine_positions_for_symbol(caller.symbol);
        let [position] = positions.as_slice() else {
            return Err("invocation lost its unique caller");
        };
        let mut application = CallableApplication {
            region_scope: declaration.symbol(),
            types: substitutions.to_vec(),
            lifetimes: declared
                .iter()
                .enumerate()
                .map(|(ordinal, name)| CallableLifetimeBinding {
                    parameter: name.clone(),
                    argument: name.clone(),
                    region: crate::source_state::type_identity::LifetimeParameterIdentity {
                        declaration: caller.symbol,
                        ordinal,
                    },
                    origin: CallableLifetimeOrigin::Lexical,
                })
                .collect(),
            invocation_elision: Some((
                caller.symbol,
                *position as usize,
                crate::source_state::type_identity::identity_context::SignatureElision::inputs(
                    declared.len(),
                ),
            )),
            ..Default::default()
        };
        let parameters = parameters
            .iter()
            .map(|reference| application.type_reference(self, *reference))
            .collect::<Result<Vec<_>, _>>()?;
        let (_, _, elision) = application.invocation_elision.as_ref().unwrap();
        for &parameter in &parameters {
            for site in super::super::specialization_regions::operand_regions(
                self,
                parameter,
                caller.symbol,
            )? {
                use crate::source_state::type_identity::identity_context::SignatureRegion;
                let region = if site.region.declaration == caller.symbol {
                    SignatureRegion::Bound(site.region.ordinal)
                } else {
                    SignatureRegion::Captured(site.region)
                };
                elision.observe(region);
            }
        }
        elision.enter_result();
        let result = application.type_reference(self, result)?;
        caller.lifetime_parameters = self
            .machine_by_symbol(caller.symbol)
            .ok_or("invocation lost its current caller")?
            .lifetime_parameters
            .clone();
        Ok((parameters, result))
    }

    /// A selected member's lifetime parameters belong to its enclosing data
    /// application. Apply that tuple before using the member in another scope;
    /// an omitted tuple keeps ordinary lifetime elision.
    pub fn instantiate_data_member_type(
        &mut self,
        original: types::TypeReferenceHandle,
        application: types::TypeReferenceHandle,
    ) -> Result<types::TypeReferenceHandle, &'static str> {
        let definition = self
            .closed_data_definition(application)
            .ok_or("input member lost its closed data application")?;
        if definition.lifetime_parameters.is_empty() {
            // The retained member already has its static arguments applied.
            // With no enclosing lifetimes to bind, keep that occurrence.
            return Ok(original);
        }
        let declaration = definition.symbol;
        let parameters = definition.lifetime_parameters.clone();
        let application = self
            .type_reference_table
            .unconstrained_type_reference(application);
        let supplied = match self.type_reference_node(application) {
            types::TypeReferenceNode::Generic {
                lifetime_arguments, ..
            } => lifetime_arguments.clone(),
            types::TypeReferenceNode::Named { .. } => Vec::new(),
            _ => return Err("input member has no nominal enclosing application"),
        };
        if supplied.is_empty() {
            return self.apply_callable_result_type(
                original,
                &parameters
                    .into_iter()
                    .map(|parameter| (parameter, None))
                    .collect::<Vec<_>>(),
                declaration,
            );
        }
        if supplied.len() != parameters.len() {
            return Err("input member lost its complete enclosing lifetime tuple");
        }
        let owner = self
            .type_reference_table
            .operand_lifetime_owner(application);
        let retained = self.type_reference_table.operand_lifetimes(application);
        let lifetimes = parameters
            .into_iter()
            .zip(supplied)
            .enumerate()
            .map(|(slot, (parameter, argument))| {
                let region = match retained.get(slot).copied() {
                    Some(region) if region.declaration.is_valid() => Some(region),
                    Some(_) => {
                        return Err("input member lifetime still has an unmaterialized elision");
                    }
                    None => lifetime_parameter_identity(self, owner, argument.as_str()),
                }
                .ok_or("input member lifetime lost its actual supplying declaration")?;
                Ok(CallableLifetimeBinding {
                    parameter,
                    argument,
                    region,
                    origin: CallableLifetimeOrigin::Lexical,
                })
            })
            .collect::<Result<Vec<_>, &'static str>>()?;
        CallableApplication {
            region_scope: declaration,
            lifetimes,
            ..CallableApplication::default()
        }
        .type_reference(self, original)
    }

    /// `original` with each type parameter in `substitutions` replaced by
    /// its type, wherever it is written.
    pub fn substitute_type_parameters(
        &mut self,
        original: types::TypeReferenceHandle,
        declaration: SymbolHandle,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
    ) -> Result<types::TypeReferenceHandle, &'static str> {
        if substitutions.is_empty() {
            return Ok(original);
        }
        // A recursive member such as Chain<T> still names the same occurrence
        // when its declaration receives its own bare parameter.
        let changed = substitutions
            .iter()
            .filter_map(|(binder, actual)| {
                let unchanged = self.type_reference_table.contains_type_reference(*actual)
                    && matches!(self.type_reference_node(*actual),
                    types::TypeReferenceNode::Named { symbol, .. } if symbol == binder)
                    && self
                        .type_reference_table
                        .type_alias_applications(*actual)
                        .next()
                        .is_none()
                    && self.type_reference_table.operand_origin(*actual)
                        == types::TypeOperandOrigin::Lexical
                    && self
                        .type_reference_table
                        .constant_origins(*actual)
                        .is_ok_and(<[_]>::is_empty);
                (!unchanged).then_some(*binder)
            })
            .collect::<Vec<_>>();
        if changed.is_empty() || !self.type_reference_mentions_any(original, &changed) {
            return Ok(original);
        }
        CallableApplication {
            region_scope: declaration,
            types: substitutions.to_vec(),
            ..CallableApplication::default()
        }
        .type_reference(self, original)
    }

    /// Instantiate a mathematical definition using the same capture-avoiding
    /// type and expression substitution as callable bodies and contracts.
    pub fn copy_mathematical_application(
        &mut self,
        definition: &crate::source_state::mathematical::MathematicalDefinition,
        instance: SymbolHandle,
        name: crate::source_state::name::Identifier,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
    ) -> Result<crate::source_state::mathematical::MathematicalDefinition, &'static str> {
        use crate::source_state::mathematical::{
            MathematicalBody, MathematicalDefinition, MathematicalDefinitionApplication,
        };
        let mut application = CallableApplication {
            region_scope: definition.symbol,
            types: substitutions.to_vec(),
            ..CallableApplication::default()
        };
        application.symbols.push((definition.symbol, instance));
        let parameters = application.mathematical_parameters(self, definition.parameters)?;
        let result = application.mathematical_type(self, definition.result)?;
        let body = match definition.body {
            MathematicalBody::Assumption => MathematicalBody::Assumption,
            MathematicalBody::Definition(body) => {
                MathematicalBody::Definition(application.expression(self, body)?)
            }
            MathematicalBody::DependentArrow { binders, body } => {
                let binders = application.mathematical_parameters(self, binders)?;
                MathematicalBody::DependentArrow {
                    binders,
                    body: application.expression(self, body)?,
                }
            }
        };
        Ok(MathematicalDefinition {
            symbol: instance,
            name,
            is_public: false,
            binders: Default::default(),
            parameters,
            result,
            body,
            application: Some(MathematicalDefinitionApplication {
                template: definition.symbol,
                arguments: substitutions.iter().map(|(_, actual)| *actual).collect(),
            }),
        })
    }

    /// Copies every form of callable contract fact under the same declaration
    /// and static bindings as its entry. No fact becomes checking evidence here.
    pub fn copy_callable_contract(
        &mut self,
        original: &signature::SignatureContract,
        symbols: crate::source_state::SymbolRebinding<'_>,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
        declaration: SymbolHandle,
    ) -> Result<signature::SignatureContract, &'static str> {
        let mut application = CallableApplication {
            region_scope: declaration,
            types: substitutions.to_vec(),
            symbols: symbols.iter().copied().collect(),
            ..CallableApplication::default()
        };
        let mut copied = original.clone();
        copied.facts = application.facts(self, original.facts)?;
        Ok(copied)
    }

    /// A copied callable keeps its invocation permissions and substituted types.
    /// Header targets, local annotations, patterns, static operands and expression
    /// metadata all use the same declaration map; applying a domain also rebuilds
    /// its semantic identity from the substituted arguments.
    fn copied_callable_application(
        &self,
        symbols: crate::source_state::SymbolRebinding<'_>,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
    ) -> CallableApplication {
        let source_binders = substitutions
            .iter()
            .filter(|(symbol, _)| {
                symbol.is_valid() && self.symbols.symbols().nodes().is_valid(*symbol)
            })
            .map(|&(symbol, _)| {
                (
                    crate::source_state::name::Identifier::generated(self.symbols.name(symbol)),
                    symbol,
                )
            })
            .collect();
        let mut application = CallableApplication {
            types: substitutions.to_vec(),
            source_binders,
            ..CallableApplication::default()
        };
        for &(source, target) in symbols.iter() {
            application
                .declaration_symbols
                .insert_execution(source, target);
        }
        application
    }

    pub fn apply_copied_callable_headers(
        &mut self,
        entries: impl IntoIterator<Item = (SymbolHandle, usize)>,
        symbols: crate::source_state::SymbolRebinding<'_>,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
    ) -> Result<(), &'static str> {
        let mut application = self.copied_callable_application(symbols, substitutions);
        for (declaration, machine_position) in entries {
            application.region_scope = declaration;
            let (
                machine_symbol,
                service_reach_row,
                invokes,
                satisfies_span,
                equations_span,
                state_handle,
            ) = {
                let machine = self.machine_mut(machine_position);
                let state_handle = machine.states.handles().next().ok_or(
                    "copied specialized machine lost its entry state before header substitution",
                )?;
                (
                    machine.symbol,
                    machine.service_reach_row,
                    machine.invokes,
                    machine.satisfies,
                    machine.declared_type_equations,
                    state_handle,
                )
            };
            let new_reach = application.applied_reach_row(self, service_reach_row)?;
            self.machine_mut(machine_position).service_reach_row = new_reach;
            application.copy_authored_reach(self, declaration, machine_symbol)?;
            let new_invokes = application.invocations(self, invokes)?;
            self.machine_mut(machine_position).invokes = new_invokes;
            if !satisfies_span.is_empty() {
                let original = self
                    .machine_trait_conformances
                    .span_or_empty(satisfies_span)
                    .to_vec();
                let mut satisfies = Vec::with_capacity(original.len());
                for mut edge in original {
                    let arguments = self
                        .type_reference_table
                        .type_reference_handles(edge.arguments)
                        .to_vec();
                    let mut applied = Vec::with_capacity(arguments.len());
                    for argument in arguments {
                        applied.push(application.type_reference(self, argument)?);
                    }
                    edge.arguments = self
                        .type_reference_table
                        .insert_type_reference_handles(applied);
                    satisfies.push(edge);
                }
                let new_satisfies = self.machine_trait_conformances.insert_many(satisfies);
                self.machine_mut(machine_position).satisfies = new_satisfies;
            }
            // Definitions belong to the copied declaration just like its
            // written contract. Apply both sides through the same type copier.
            if !equations_span.is_empty() {
                let original = self
                    .declared_type_equations
                    .span_or_empty(equations_span)
                    .to_vec();
                let mut equations = Vec::with_capacity(original.len());
                for equation in original {
                    equations.push(crate::source_state::machine::DeclaredTypeEquation {
                        parameter: application.type_reference(self, equation.parameter)?,
                        definition: application.type_reference(self, equation.definition)?,
                    });
                }
                let new_equations = self.declared_type_equations.insert_many(equations);
                self.machine_mut(machine_position).declared_type_equations = new_equations;
            }
            let (return_type, parameters) = {
                let state = self.machine_states.get(state_handle);
                (state.return_type, state.parameters)
            };
            let new_return = application.type_reference(self, return_type)?;
            self.machine_states.get_mut(state_handle).return_type = new_return;
            for parameter in parameters.handles() {
                let original = self.state_parameters.get(parameter).type_reference;
                let applied = application.type_reference(self, original)?;
                self.state_parameters.get_mut(parameter).type_reference = applied;
            }
        }
        Ok(())
    }

    pub fn apply_copied_callable_bodies<'state>(
        &mut self,
        entries: impl IntoIterator<Item = (SymbolHandle, SymbolHandle, &'state CopiedCallableBody)>,
        symbols: crate::source_state::SymbolRebinding<'_>,
        substitutions: &[(SymbolHandle, types::TypeReferenceHandle)],
    ) -> Result<(), &'static str> {
        let mut application = self.copied_callable_application(symbols, substitutions);
        for (declaration, copied_machine, body) in entries {
            application.region_scope = declaration;
            application.owned_signature = if self.machine_specialization(copied_machine).is_some() {
                copied_machine
            } else {
                SymbolHandle::invalid()
            };
            for &handle in &body.statements {
                if !matches!(
                    self.statement_table.statement(handle),
                    crate::source_state::statement::StatementNode::LocalData(_)
                        | crate::source_state::statement::StatementNode::Call(_)
                ) {
                    continue;
                }
                match self.statement_table.statement(handle).clone() {
                    crate::source_state::statement::StatementNode::LocalData(mut local) => {
                        local.type_reference =
                            application.type_reference(self, local.type_reference)?;
                        *self.statement_table.statement_mut(handle) =
                            crate::source_state::statement::StatementNode::LocalData(local);
                    }
                    crate::source_state::statement::StatementNode::Call(mut call) => {
                        if let Some(runtime) = &mut call.runtime_call {
                            runtime.contract =
                                application.runtime_contract(self, runtime.contract)?;
                        }
                        if let Some(request) = &mut call.installed_interrupt_operation {
                            request.prepared = None;
                            request.registrar_trait = application.symbol(request.registrar_trait);
                        }
                        application.static_arguments(self, &mut call.machine_arguments)?;
                        for argument in call.request_static_arguments_mut() {
                            application.static_arguments(self, std::slice::from_mut(argument))?;
                        }
                        application.apply_call_application(
                            self,
                            crate::source_state::references::StaticArgumentCall::Statement(&call),
                        )?;
                        *self.statement_table.statement_mut(handle) =
                            crate::source_state::statement::StatementNode::Call(call);
                    }
                    _ => unreachable!("checked LocalData and Call above"),
                }
            }
            if body.expression_count > 0 {
                let rows = self
                    .expression_table
                    .iter_expressions_from(body.first_expression)
                    .take(body.expression_count)
                    .map(|(handle, _)| handle)
                    .collect::<Vec<_>>();
                let call_targets = application.expression_call_targets(self, &rows)?;
                application.apply_expression_rows(self, &rows, call_targets)?;
            }
        }
        Ok(())
    }

    pub fn instantiate_nominal_machine_parameter_contracts(
        &mut self,
        first_parameter: usize,
    ) -> Result<(), &'static str> {
        use data::{MachineParameterContract::Nominal, TypeParameterKind::Machine};

        let mut pending = Vec::new();
        for (handle, parameter) in self.data_type_parameters.iter_from(first_parameter) {
            let Machine {
                contract:
                    Nominal {
                        receiving_trait,
                        requirement,
                        receiving_arguments,
                        instantiated: None,
                        ..
                    },
            } = &parameter.kind
            else {
                continue;
            };
            // A lexical helper captures the supplying declaration's binder. Its
            // requirement is the same application only for the same receiver
            // and argument tuple. Find that row before changing the indexed table.
            let earlier = self
                .data_type_parameters
                .handles_for_symbol(parameter.symbol)
                .iter()
                .copied()
                .take_while(|&row| row != handle)
                .find(|&row| {
                    matches!(&self.data_type_parameters.get(row).kind, Machine {
                        contract: Nominal {
                            receiving_trait: receiver, requirement: member, receiving_arguments: arguments, ..
                        },
                    } if receiver == receiving_trait && member == requirement && arguments == receiving_arguments)
                });
            pending.push((
                handle,
                earlier,
                parameter.symbol,
                *receiving_trait,
                *requirement,
                receiving_arguments.clone(),
            ));
        }
        for (handle, earlier, binder, receiver, requirement, arguments) in pending {
            let kind = earlier.map(|row| &self.data_type_parameters.get(row).kind);
            let kind = if let Some(
                prepared @ Machine {
                    contract:
                        Nominal {
                            instantiated: Some(_),
                            ..
                        },
                },
            ) = kind
            {
                prepared.clone()
            } else {
                let contract = CallableApplication {
                    region_scope: self.declaration_scope_parent(binder),
                    ..CallableApplication::default()
                }
                .nominal_contract(self, receiver, requirement, arguments)?;
                Machine { contract }
            };
            self.data_type_parameters
                .mutate_handle(handle, |parameter| parameter.kind = kind);
        }
        Ok(())
    }
}

impl CallableApplication {
    fn mathematical_parameters(
        &mut self,
        program: &mut TypedTrees,
        parameters: arena::HandleSpan<crate::source_state::mathematical::MathematicalParameter>,
    ) -> Result<
        arena::HandleSpan<crate::source_state::mathematical::MathematicalParameter>,
        &'static str,
    > {
        if parameters.is_empty() {
            return Ok(arena::HandleSpan::empty());
        }
        let declared = program.mathematical_parameters(parameters).to_vec();
        let mut copied = Vec::with_capacity(declared.len());
        for mut parameter in declared {
            parameter.ty = self.mathematical_type(program, parameter.ty)?;
            let fresh = program.symbols.insert_generated_root_from(
                parameter.symbol,
                program.symbols.get(parameter.symbol).kind,
                parameter.name.as_str(),
            );
            self.symbols.push((parameter.symbol, fresh));
            parameter.symbol = fresh;
            copied.push(parameter);
        }
        Ok(program.mathematical_parameters.insert_many(copied))
    }

    fn mathematical_type(
        &mut self,
        program: &mut TypedTrees,
        original: crate::source_state::mathematical::MathematicalTypeHandle,
    ) -> Result<crate::source_state::mathematical::MathematicalTypeHandle, &'static str> {
        use crate::source_state::mathematical::MathematicalType;
        let copied = match program.mathematical_type(original).clone() {
            MathematicalType::Ordinary(reference) => {
                MathematicalType::Ordinary(self.type_reference(program, reference)?)
            }
            MathematicalType::Application { callee, arguments } => {
                let callee = self.mathematical_type(program, callee)?;
                let arguments = if arguments.is_empty() {
                    arena::HandleSpan::empty()
                } else {
                    let mut arguments = program
                        .expression_table
                        .expression_handles(arguments)
                        .to_vec();
                    for argument in &mut arguments {
                        *argument = self.expression(program, *argument)?;
                    }
                    program
                        .expression_table
                        .insert_expression_handles(arguments)
                };
                MathematicalType::Application { callee, arguments }
            }
            MathematicalType::Arrow {
                binder,
                domain,
                codomain,
            } => {
                let domain = self.mathematical_type(program, domain)?;
                let saved = self.symbols.len();
                let binder = binder.map(|symbol| {
                    let name = program.symbols.name(symbol).to_owned();
                    let fresh = program.symbols.insert_generated_root_from(
                        symbol,
                        program.symbols.get(symbol).kind,
                        &name,
                    );
                    self.symbols.push((symbol, fresh));
                    fresh
                });
                let codomain = self.mathematical_type(program, codomain)?;
                self.symbols.truncate(saved);
                MathematicalType::Arrow {
                    binder,
                    domain,
                    codomain,
                }
            }
        };
        Ok(program.mathematical_types.insert(copied))
    }
}
