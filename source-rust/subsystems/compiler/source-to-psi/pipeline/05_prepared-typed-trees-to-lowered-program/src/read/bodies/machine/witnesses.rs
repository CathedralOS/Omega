use super::*;

impl<'t> Program<'t> {
    /// The first machine of a conformance witness: the requirement's
    /// signature and contract at `arguments`, the literals of its value
    /// parameters, on a body the caller supplies. The second value says
    /// whether that contract came from `expected` or from the
    /// implementation's own declarations.
    pub fn witnessed(
        &mut self,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
        arguments: &[semantic_vocabulary::ScalarTerm],
        implementation: SymbolHandle,
        expected: Option<&'t StateSignature>,
    ) -> Checked<(MachineId, WitnessRequirement)> {
        let mut source = WitnessRequirement::Declared;
        let id = self.next_identity()?;
        if self.rigid {
            let machine =
                self.required_machine(id, implementation, "generic witness implementation")?;
            self.scope = self.generic_scope(id, machine)?;
            self.retain_rigid_scope();
            std::sync::Arc::make_mut(&mut self.source_scope)
                .rigid_parameters
                .extend(
                    self.typed
                        .machine_type_parameters(machine)
                        .iter()
                        .map(|parameter| parameter.symbol),
                );
        }
        let mut declared = self.declared_requirement(id, declaring_trait, requirement)?;
        // An owning body's unique map is also the witness's application.
        // Recover that same prepared contract rather than checking a bare
        // generic declaration or borrowing another implementation's scope.
        if let Some(machine) = self.typed.machine_by_symbol(implementation)
            && let Some((owner, applied)) = self.conformer_requirement(id, machine)?
        {
            if owner != declaring_trait || !self.applies_requirement(applied.symbol, requirement) {
                return Err(refuse_at(
                    id,
                    Unserved::Machine("conformance witness cannot rebind a declared requirement"),
                ));
            }
            declared = applied;
        } else if self
            .typed
            .trait_definition_by_symbol(declaring_trait)
            .is_some_and(|owner| {
                !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty()
            })
            || (!self.rigid && !declared.type_parameters.is_empty())
        {
            // A body a reference row selects (`Render::paint = red;`) owns
            // no map, so the requirement it refines is the one the selecting
            // conformance applies: `Red satisfies Render<u8>` applies
            // `Render<u8>`. The selected call retains exactly that header.
            // Without a call there is no application to read it at.
            declared = expected
                .filter(|applied| {
                    self.typed
                        .closed_requirement_application(applied.symbol)
                        .map_or(applied.symbol, |closed| closed.template)
                        == requirement
                })
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Machine("witness needs its exact closed trait application"),
                    )
                })?;
            source = WitnessRequirement::Selected;
        }
        if expected.is_some_and(|signature| {
            signature.symbol != requirement
                && self
                    .typed
                    .closed_requirement_application(signature.symbol)
                    .map_or(signature.symbol, |application| application.template)
                    != requirement
        }) {
            return Err(refuse_at(
                id,
                Unserved::Machine("selected witness names another public declaration"),
            ));
        }
        // The requirement applied by the implementation's map names that
        // implementation's binders; its view is read for the implementation.
        let owner = self
            .unapplied_map_body(implementation)
            .then_some(implementation)
            .or(self.signature_view_owner);
        let outer = std::mem::replace(&mut self.signature_view_owner, owner);
        let witnessed = self.with_member_conformance(implementation, |program| {
            if program.rigid {
                let implementation =
                    program.required_machine(id, implementation, "refinement implementation")?;
                program.with_method_parameters(id, implementation, declared, |program| {
                    program.witnessed_signature(declared, arguments, expected)
                })
            } else {
                let sources = if !arguments.is_empty()
                    && let Some(machine) = program.typed.machine_by_symbol(implementation)
                {
                    program.conformer_value_bindings(id, machine, declared)?.1
                } else {
                    Vec::new()
                };
                program.with_conformer_source_scope(sources, |program| {
                    program.witnessed_signature(declared, arguments, expected)
                })
            }
        });
        self.signature_view_owner = outer;
        Ok((witnessed?, source))
    }

    pub(crate) fn witnessed_signature(
        &mut self,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
        expected: Option<&'t StateSignature>,
    ) -> Checked<MachineId> {
        self.read_row(declared.symbol, |program, id| {
            program.witnessed_row(id, declared, arguments, expected)
        })
    }

    pub(super) fn witnessed_row(
        &mut self,
        id: MachineId,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
        expected: Option<&'t StateSignature>,
    ) -> Checked<MachineRow> {
        let ((signature, names), value_parameters) =
            self.with_boundary_provider_requirement(declared.symbol, |program| {
                if program.rigid && arguments.is_empty() {
                    // The witness receives each unspecialized const as a typed input,
                    // just like the declaration whose contract it checks.
                    let parameters = program.requirement_value_sources(id, declared)?.len();
                    let header = program.applied_requirement_signature(
                        id,
                        declared,
                        RequirementValues::Rigid,
                    )?;
                    Ok((header, parameters))
                } else {
                    Ok((program.requirement_signature(id, declared, arguments)?, 0))
                }
            })?;
        self.retain_requirement_policy(id, declared, declared.symbol)?;
        self.admitted_declarations.include(declared.symbol);
        // The owning-row query chooses the witness contract. A selected call
        // must agree with it; the call cannot replace the body's requirement
        // or supply a different public contract to make the witness pass.
        if let Some(expected_source) = expected.filter(|expected| *expected != declared) {
            let (mut expected, _) =
                self.with_boundary_provider_requirement(expected_source.symbol, |program| {
                    program.requirement_signature(
                        id,
                        expected_source,
                        if expected_source.type_parameters.is_empty() {
                            &[]
                        } else {
                            arguments
                        },
                    )
                })?;
            // The two headers can introduce distinct names for the same
            // lifetime parameters (including lifetimes supplied by the caller
            // or enclosing conformance to a closed requirement application).
            // Bidirectional substitution enforces a 1-to-1 renaming before we
            // compare the rest of the contract.
            let mut expected_free = self.closed_requirement_lifetimes(expected_source.symbol);
            for identity in self.signature_parameter_lifetimes(&expected) {
                if !expected_free.contains(&identity) {
                    expected_free.push(identity);
                }
            }
            let mut declared_free = self.closed_requirement_lifetimes(declared.symbol);
            if let Some(conformance) = self.witness_conformance {
                for identity in self.machine_lifetimes(conformance) {
                    if !declared_free.contains(&identity) {
                        declared_free.push(identity);
                    }
                }
            }
            for identity in self.signature_parameter_lifetimes(&signature) {
                if !declared_free.contains(&identity) {
                    declared_free.push(identity);
                }
            }
            if expected != signature
                && self.same_signature_with_free(id, &signature, &expected, &expected_free)?
                && self.same_signature_with_free(id, &expected, &signature, &declared_free)?
            {
                expected.parameters.clone_from(&signature.parameters);
                expected.result = signature.result;
                for (selected, witnessed) in expected.borrowed.iter_mut().zip(&signature.borrowed) {
                    selected.regions = witnessed.regions;
                }
            }
            if expected != signature {
                return Err(refuse_at(
                    id,
                    Unserved::Machine(
                        "selected call disagrees with its independent public witness",
                    ),
                ));
            }
        }
        Ok(MachineRow {
            signature,
            context: MachineContext {
                names,
                value_parameters,
                value_arguments: arguments.to_vec(),
                scope: self.scope.clone(),
                source_scope: self.source_scope.clone(),
                const_scope: Vec::new(),
                ..Default::default()
            },
        })
    }

    /// Read the supplied public contract as a distinct logical requirement.
    /// The witness never reads or executes the supplied body.
    #[cfg(any(test, feature = "test-support"))]
    pub fn callable_contract(
        &mut self,
        supplied: crate::CallableDeclaration<'t>,
    ) -> Checked<MachineId> {
        let id = match supplied {
            crate::CallableDeclaration::Signature(signature) => {
                self.witnessed_signature(signature, &[], None)?
            }
            crate::CallableDeclaration::Machine(symbol) => {
                self.read_machine(self.next_identity()?, symbol, Reading::Closed)?
            }
        };
        self.requirements.push(id);
        Ok(id)
    }

    /// Read the headers of authored requirements in this check form.
    pub(in crate::read) fn declared_requirement_headers(
        &self,
    ) -> impl Iterator<Item = (SymbolHandle, MachineId)> + '_ {
        self.requirement_headers
            .iter()
            .filter_map(|(origin, machine)| match origin {
                RequirementHeaderOrigin::Declared(declaration) => Some((*declaration, *machine)),
                RequirementHeaderOrigin::CallableParameter(_)
                | RequirementHeaderOrigin::AppliedService { .. } => None,
            })
    }

    /// Read a template requirement as a bodyless machine with rigid inputs
    /// so the checker judges its contract for every admitted application.
    pub(crate) fn generic_requirement(&mut self, declared: &StateSignature) -> Checked<MachineId> {
        let owner_parameters = self
            .typed
            .trait_machine_signature(declared.symbol)
            .map(|(owner, _)| self.typed.trait_type_parameters(owner));
        let parameters = self.typed.state_signature_type_parameters(declared);
        self.scope = crate::read::type_parameters::rigid_type_scope(
            owner_parameters
                .into_iter()
                .flatten()
                .chain(parameters.iter()),
        );
        std::sync::Arc::make_mut(&mut self.source_scope)
            .rigid_parameters
            .extend(
                owner_parameters
                    .into_iter()
                    .flatten()
                    .chain(parameters.iter())
                    .map(|parameter| parameter.symbol),
            );
        self.rigid_requirement_header(declared)
    }

    /// Static callables are checked in the receiving type scope in both an
    /// open declaration and a generic caller's application of that declaration.
    pub(super) fn rigid_requirement_header(
        &mut self,
        declared: &StateSignature,
    ) -> Checked<MachineId> {
        let context = self.next_identity()?;
        for parameter in self.typed.state_signature_type_parameters(declared) {
            if let crate::source_state::data::TypeParameterKind::Machine { contract } =
                &parameter.kind
            {
                let signature = self
                    .typed
                    .machine_parameter_contract_view(contract)
                    .ok_or_else(|| {
                        refuse_at(
                            context,
                            Unserved::Call(
                                "a requirement callback needs its declared callable contract",
                            ),
                        )
                    })?
                    .signature();
                let inner_parameters = self.typed.state_signature_type_parameters(signature);
                let has_own_type_parameters = inner_parameters.iter().any(|inner| {
                    inner.kind == crate::source_state::data::TypeParameterKind::Type
                        && !self.scope.iter().any(|(binder, _)| *binder == inner.symbol)
                });
                let has_value_parameters = inner_parameters.iter().any(|inner| {
                    matches!(
                        inner.kind,
                        crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                    )
                });
                if !has_own_type_parameters {
                    if has_value_parameters {
                        self.rigid_binder_requirement(parameter.symbol, signature)?;
                    } else {
                        self.binder_requirement(parameter.symbol, signature, &[])?;
                    }
                }
            }
        }
        self.requirement_form(
            RequirementHeaderOrigin::Declared(declared.symbol),
            declared,
            RequirementValues::Rigid,
        )
    }

    /// A call uses the types supplied by its caller. Reading the requirement's
    /// own template separately still checks its contract for every type.
    pub(in crate::read) fn applied_requirement(
        &mut self,
        caller: MachineId,
        declared: &StateSignature,
        types: Vec<ValueType>,
        type_sources: Vec<(SymbolHandle, TypeReferenceHandle)>,
    ) -> Checked<MachineId> {
        let parameters = self.typed.state_signature_type_parameters(declared);
        let binders: Vec<_> = parameters
            .iter()
            .filter(|parameter| {
                parameter.kind == crate::source_state::data::TypeParameterKind::Type
            })
            .map(|parameter| parameter.symbol)
            .collect();
        if binders.len() != types.len() {
            return Err(refuse_at(
                caller,
                Unserved::Call("requirement application lost its type argument tuple"),
            ));
        }
        let source = self.extended_source_scope(type_sources);
        let outer_source = std::mem::replace(&mut self.source_scope, source);
        let outer = std::mem::replace(&mut self.scope, binders.into_iter().zip(types).collect());
        let header = self.rigid_requirement_header(declared);
        self.scope = outer;
        self.source_scope = outer_source;
        header
    }

    /// A generic body calls the applied public contract, with its own binders
    /// still rigid. Different receiving contracts must have distinct headers.
    pub(in crate::read) fn applied_service_requirement(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'t>,
    ) -> Checked<MachineId> {
        self.applied_service_requirement_at(caller, target, scope, Vec::new(), Vec::new())
    }

    /// The applied public contract of a requirement with its own type
    /// binders: the call's method arguments bind them (`types`, in declared
    /// order) while the owner's application selects the receiving header.
    pub(in crate::read) fn applied_service_requirement_at(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'t>,
        types: Vec<ValueType>,
        type_sources: Vec<(SymbolHandle, TypeReferenceHandle)>,
    ) -> Checked<MachineId> {
        let refused = |what| refuse_at(caller, Unserved::Call(what));
        let (owner, declared) = self
            .typed
            .trait_machine_signature(target)
            .filter(|(owner, signature)| {
                owner.is_boundary
                    && signature.symbol == target
                    && self
                        .typed
                        .state_signature_type_parameters(signature)
                        .iter()
                        .all(|parameter| {
                            parameter.kind == crate::source_state::data::TypeParameterKind::Type
                        })
                    && self.typed.state_signature_type_parameters(signature).len() == types.len()
                    && signature.lifetime_parameters.is_empty()
            })
            .ok_or_else(|| refused("open service call needs its exact declared method"))?;
        if crate::source_state::boundary_completions::boundary_requirement_completion(
            self.typed, target,
        ) != semantic_vocabulary::BoundaryCompletion::NormalReturn
        {
            return Err(refused(
                "open service call requires its declared completion",
            ));
        }
        let receiving = scope
            .declaring_scope(self.typed, owner.symbol)
            .ok_or_else(|| refused("open service call names another declaring receiver"))?;
        let receiver = receiving
            .callable_contract_key(self.typed)
            .ok_or_else(|| refused("open service call lost its complete receiving contract"))?;
        let header = self
            .typed
            .applied_callable_signature(&receiving, target)
            .or_else(|| {
                receiving
                    .keeps_declared_signatures(self.typed)
                    .then_some(declared)
            })
            .ok_or_else(|| refused("open service call lost its applied requirement header"))?;
        let view_owner = self
            .machine_symbol(caller)
            .ok()
            .or(self.signature_view_owner);
        let outer_view = std::mem::replace(&mut self.signature_view_owner, view_owner);
        // The applied header owns its binders: bind the method arguments to
        // them, not to the declaration's, in the same declared order.
        let binders = self
            .typed
            .state_signature_type_parameters(header)
            .iter()
            .map(|parameter| parameter.symbol)
            .collect::<Vec<_>>();
        if binders.len() != types.len() {
            self.signature_view_owner = outer_view;
            return Err(refused("open service call lost its method binder tuple"));
        }
        let bound = !types.is_empty();
        let (outer_scope, outer_source) = if bound {
            let source = self.extended_source_scope(
                binders
                    .iter()
                    .zip(type_sources)
                    .map(|(binder, (_, reference))| (*binder, reference))
                    .collect(),
            );
            (
                Some(std::mem::replace(
                    &mut self.scope,
                    binders.into_iter().zip(types).collect(),
                )),
                Some(std::mem::replace(&mut self.source_scope, source)),
            )
        } else {
            (None, None)
        };
        let applied = self.requirement_form(
            RequirementHeaderOrigin::AppliedService {
                requirement: target,
                receiver,
            },
            header,
            RequirementValues::Rigid,
        );
        if let Some(scope) = outer_scope {
            self.scope = scope;
        }
        if let Some(source) = outer_source {
            self.source_scope = source;
        }
        self.signature_view_owner = outer_view;
        applied
    }

    /// Read the requirement for the exact literals supplied by a call.
    pub(in crate::read) fn requirement(
        &mut self,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<MachineId> {
        self.requirement_form(
            RequirementHeaderOrigin::Declared(declared.symbol),
            declared,
            RequirementValues::Bound(arguments),
        )
    }

    /// Two callback parameters may promise the same requirement. Keep each
    /// parameter as the identity of its call in the generic body.
    pub(in crate::read) fn binder_requirement(
        &mut self,
        parameter: SymbolHandle,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<MachineId> {
        // The selected trait member supplies its signature. Type arguments in
        // that signature can refer to binders in the declaration that uses it.
        let owner = self.typed.symbols.get(parameter).parent;
        let previous = self.signature_view_owner.replace(owner);
        let applied = self.requirement_form(
            RequirementHeaderOrigin::CallableParameter(parameter),
            declared,
            RequirementValues::Bound(arguments),
        );
        self.signature_view_owner = previous;
        applied
    }

    pub(in crate::read) fn rigid_binder_requirement(
        &mut self,
        parameter: SymbolHandle,
        declared: &StateSignature,
    ) -> Checked<MachineId> {
        let owner = self.typed.symbols.get(parameter).parent;
        let previous = self.signature_view_owner.replace(owner);
        let applied = self.requirement_form(
            RequirementHeaderOrigin::CallableParameter(parameter),
            declared,
            RequirementValues::Rigid,
        );
        self.signature_view_owner = previous;
        applied
    }

    pub(super) fn requirement_form(
        &mut self,
        origin: RequirementHeaderOrigin,
        declared: &StateSignature,
        values: RequirementValues<'_>,
    ) -> Checked<MachineId> {
        let symbol = match origin {
            RequirementHeaderOrigin::Declared(symbol)
            | RequirementHeaderOrigin::AppliedService {
                requirement: symbol,
                ..
            }
            | RequirementHeaderOrigin::CallableParameter(symbol) => symbol,
        };
        let (arguments, parameters) = match values {
            RequirementValues::Bound(arguments) => (arguments, 0),
            RequirementValues::BoundWithEnclosing {
                arguments,
                enclosing,
            } => (arguments, enclosing.len()),
            RequirementValues::Rigid => (
                &[][..],
                self.requirement_value_sources(self.next_identity()?, declared)?
                    .len(),
            ),
        };
        for &(known, id) in &self.requirement_headers {
            if known == origin
                && self.symbols.get(id) == Some(&symbol)
                && let Some(row) = self.machine_context(id)
                && row.value_arguments == arguments
                && row.value_parameters == parameters
                && row.scope == self.scope
                && row.source_scope == self.source_scope
            {
                return Ok(id);
            }
        }
        let id = self.read_row(symbol, |program, id| {
            let (signature, names) = program.applied_requirement_signature(id, declared, values)?;
            program.retain_requirement_policy(id, declared, declared.symbol)?;
            if let RequirementHeaderOrigin::CallableParameter(parameter) = origin
                && let Some((declaration, statement)) =
                    callback_result_relation_statement(program, id, parameter, &signature)?
                && !program
                    .callback_result_relations
                    .iter()
                    .any(|(known, _, _)| *known == id)
            {
                program
                    .callback_result_relations
                    .push((id, declaration, statement));
            }
            if matches!(values, RequirementValues::Rigid) {
                program.generic_binders.extend(
                    program
                        .typed
                        .state_signature_type_parameters(declared)
                        .iter()
                        .map(|parameter| parameter.symbol),
                );
            }
            // The binder identifies this abstract call target. Its published
            // checks and declaration selections belong to the requirement.
            program.admitted_declarations.include(declared.symbol);
            Ok(MachineRow {
                signature,
                context: MachineContext {
                    names,
                    value_parameters: parameters,
                    value_arguments: arguments.to_vec(),
                    scope: program.scope.clone(),
                    source_scope: program.source_scope.clone(),
                    const_scope: Vec::new(),
                    signature_lifetimes: Some(declared.symbol),
                    ..Default::default()
                },
            })
        })?;
        self.requirements.push(id);
        self.requirement_headers.push((origin, id));
        Ok(id)
    }

    pub(in crate::read) fn callback_result_relation_declaration(
        parameter: SymbolHandle,
    ) -> semantic_vocabulary::ClauseDeclaration {
        semantic_vocabulary::ClauseDeclaration::Source {
            supplier: None,
            member: (parameter.arena_index(), parameter.generation()),
        }
    }

    /// State clauses outside their formals' existing membership remain
    /// unserved. The shared contract reader applies the same membership rule
    /// when reading a machine or requirement's ordinary `requires` clauses.
    pub(super) fn contracts_restate_formal_domains(
        &self,
        state: &crate::source_state::state::State,
    ) -> bool {
        let typed = self.typed;
        typed.state_contracts(state).iter().all(|contract| {
            contract.kind == crate::source_state::signature::SignatureContractKind::Requires
                && contract.binding.is_none()
                && typed
                    .proof_facts
                    .span_or_empty(contract.facts)
                    .iter()
                    .all(|fact| {
                        self.typed
                            .fact_restates_formal_domain(typed.state_parameters(state), fact)
                    })
        })
    }
}
