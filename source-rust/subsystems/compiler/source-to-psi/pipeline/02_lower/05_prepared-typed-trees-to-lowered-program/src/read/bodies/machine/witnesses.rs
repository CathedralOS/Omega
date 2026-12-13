#![deny(clippy::wildcard_enum_match_arm)]

use super::*;
use crate::publication::identity as foreign;

impl<'t> Program<'t> {
    /// Reads the requirement signature for a conformance proof at `arguments`
    /// and reports whether that contract came from `expected` or the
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
            let machine_params = self.typed.machine_type_parameters(machine);
            if !machine_params.is_empty() {
                std::sync::Arc::make_mut(&mut self.source_scope)
                    .rigid_parameters
                    .extend(machine_params.iter().map(|parameter| parameter.symbol));
            }
        }
        let refined = self.typed.refined_witness_header(requirement);
        let requirement = refined.map_or(requirement, |(template, _)| template);
        let mut declared = self.declared_requirement(id, declaring_trait, requirement)?;
        // Recover the prepared contract from the implementation's own mapping
        // instead of checking a bare generic declaration or borrowing another scope.
        let conformer = match self.typed.machine_by_symbol(implementation) {
            Some(machine) => self
                .conformer_requirement(id, machine)?
                .map(|requirement| (machine, requirement)),
            None => None,
        };
        if let Some((_, header)) = refined {
            declared = header;
        }
        if let Some((_, (owner, applied))) = conformer {
            if owner != declaring_trait || !self.applies_requirement(applied.symbol, requirement) {
                return Err(crate::reject(
                    id,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "conformance witness cannot rebind a declared requirement",
                ));
            }
            if refined.is_none() {
                declared = applied;
            }
        } else if refined.is_none()
            && (self
                .typed
                .trait_definition_by_symbol(declaring_trait)
                .is_some_and(|owner| {
                    !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty()
                })
                || (!self.rigid && !declared.type_parameters.is_empty()))
        {
            // A body selected by reference (`Render::paint = red;`) has no map of
            // its own, so use the closed requirement header retained by the call.
            declared = expected
                .filter(|applied| {
                    self.typed
                        .closed_requirement_application(applied.symbol)
                        .map_or(applied.symbol, |closed| closed.template)
                        == requirement
                })
                .ok_or_else(|| foreign(id, "witness needs its exact closed trait application"))?;
            source = WitnessRequirement::Selected;
        }
        if source != WitnessRequirement::Selected
            && expected.is_some_and(|signature| {
                signature.symbol != requirement
                    && self
                        .typed
                        .closed_requirement_application(signature.symbol)
                        .map_or(signature.symbol, |application| application.template)
                        != requirement
            })
        {
            return Err(foreign(
                id,
                "selected witness names another public declaration",
            ));
        }
        // Read the mapped requirement in the implementation's own binder scope.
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
                let sources = if let Some((machine, _)) = conformer {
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
                    // Pass each unspecialized `const` as a typed input, matching
                    // the declaration being checked.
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
        // Verify that a selected call agrees with the independent contract
        // instead of substituting a weaker contract to make the check pass.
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
            if expected != signature {
                // Check 1-to-1 lifetime renaming in both directions before comparing
                // the rest of the contract, since the two headers may pick different
                // names for the same lifetime parameters.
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
                if self.same_signature_with_free(id, &signature, &expected, &expected_free)?
                    && self.same_signature_with_free(id, &expected, &signature, &declared_free)?
                {
                    expected.parameters.clone_from(&signature.parameters);
                    expected.result = signature.result;
                    for (selected, witnessed) in
                        expected.borrowed.iter_mut().zip(&signature.borrowed)
                    {
                        selected.regions = witnessed.regions;
                    }
                }
            }
            if expected != signature {
                return Err(crate::reject(
                    id,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "selected call disagrees with its independent public witness",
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

    /// Reads a public contract as a logical requirement without reading its body.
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
        self.record_requirement_machine(id);
        Ok(id)
    }

    /// Iterates over authored requirement headers recorded in this check form.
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

    /// Reads a generic requirement as a bodyless machine with rigid parameters
    /// so the checker checks its contract for all applications.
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
        let owner_has_params = owner_parameters.is_some_and(|params| !params.is_empty());
        if owner_has_params || !parameters.is_empty() {
            std::sync::Arc::make_mut(&mut self.source_scope)
                .rigid_parameters
                .extend(
                    owner_parameters
                        .into_iter()
                        .flatten()
                        .chain(parameters.iter())
                        .map(|parameter| parameter.symbol),
                );
            // The form quantifies the same binders, in the order their rigid
            // ordinals count them, so a binder's storage names its own binder.
            self.generic_binders.extend(
                owner_parameters
                    .into_iter()
                    .flatten()
                    .chain(parameters.iter())
                    .map(|parameter| parameter.symbol),
            );
        }
        self.rigid_requirement_header(declared)
    }

    /// Reads a requirement header and its callback parameters in the active type scope.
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
                        foreign(
                            context,
                            "a requirement callback needs its declared callable contract",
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

    /// Reads a requirement header at the caller's type arguments while the
    /// template itself is still checked generically.
    pub(in crate::read) fn applied_requirement(
        &mut self,
        caller: MachineId,
        declared: &StateSignature,
        types: Vec<ValueType>,
        type_sources: Vec<(SymbolHandle, TypeReferenceHandle)>,
    ) -> Checked<MachineId> {
        let parameters = self.typed.state_signature_type_parameters(declared);
        let binder_count = parameters
            .iter()
            .filter(|parameter| {
                parameter.kind == crate::source_state::data::TypeParameterKind::Type
            })
            .count();
        if binder_count != types.len() {
            return Err(foreign(
                caller,
                "requirement application lost its type argument tuple",
            ));
        }
        let mut new_scope = Vec::with_capacity(types.len());
        new_scope.extend(
            parameters
                .iter()
                .filter(|parameter| {
                    parameter.kind == crate::source_state::data::TypeParameterKind::Type
                })
                .map(|parameter| parameter.symbol)
                .zip(types),
        );
        let source = self.extended_source_scope(type_sources);
        let outer_source = std::mem::replace(&mut self.source_scope, source);
        let outer = std::mem::replace(&mut self.scope, new_scope);
        let header = self.rigid_requirement_header(declared);
        self.scope = outer;
        self.source_scope = outer_source;
        header
    }

    /// Reads an applied boundary service requirement with the generic caller's
    /// own type parameters kept rigid.
    pub(in crate::read) fn applied_service_requirement(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'t>,
    ) -> Checked<MachineId> {
        self.applied_service_requirement_at(caller, target, scope, Vec::new(), Vec::new())
    }

    /// Reads an applied boundary service requirement, binding its method type
    /// parameters to `types` in declared order.
    pub(in crate::read) fn applied_service_requirement_at(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'t>,
        types: Vec<ValueType>,
        type_sources: Vec<(SymbolHandle, TypeReferenceHandle)>,
    ) -> Checked<MachineId> {
        let refused = |what| refuse_at(caller, Unserved::Call(what));
        let Some((owner, declared)) = self.typed.trait_machine_signature(target) else {
            return Err(foreign(
                caller,
                "open service call target is not a trait method",
            ));
        };
        if !owner.is_boundary || declared.symbol != target {
            return Err(foreign(
                caller,
                "open service call target is not a boundary requirement",
            ));
        }
        let method_params = self.typed.state_signature_type_parameters(declared);
        if !declared.lifetime_parameters.is_empty()
            || !method_params.iter().all(|parameter| {
                parameter.kind == crate::source_state::data::TypeParameterKind::Type
            })
        {
            return Err(refused("open service call needs its exact declared method"));
        }
        if method_params.len() != types.len() {
            return Err(foreign(
                caller,
                "open service call received wrong method type argument count",
            ));
        }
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
            .ok_or_else(|| foreign(caller, "open service call names another declaring receiver"))?;
        let receiver = receiving.callable_contract_key(self.typed).ok_or_else(|| {
            foreign(
                caller,
                "open service call lost its complete receiving contract",
            )
        })?;
        let header = self
            .typed
            .applied_callable_signature(&receiving, target)
            .or_else(|| {
                receiving
                    .keeps_declared_signatures(self.typed)
                    .then_some(declared)
            })
            .ok_or_else(|| {
                foreign(
                    caller,
                    "open service call lost its applied requirement header",
                )
            })?;
        let view_owner = self
            .machine_symbol(caller)
            .ok()
            .or(self.signature_view_owner);
        let outer_view = std::mem::replace(&mut self.signature_view_owner, view_owner);
        // Bind method arguments to the applied header's own parameter symbols.
        let header_params = self.typed.state_signature_type_parameters(header);
        if header_params.len() != types.len() {
            self.signature_view_owner = outer_view;
            return Err(foreign(
                caller,
                "open service call lost its method binder tuple",
            ));
        }
        let bound = !types.is_empty();
        let (outer_scope, outer_source) = if bound {
            let source = self.extended_source_scope(
                header_params
                    .iter()
                    .zip(type_sources)
                    .map(|(binder, (_, reference))| (binder.symbol, reference))
                    .collect(),
            );
            let mut new_scope = Vec::with_capacity(types.len());
            new_scope.extend(header_params.iter().map(|binder| binder.symbol).zip(types));
            (
                Some(std::mem::replace(&mut self.scope, new_scope)),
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

    /// Reads a requirement for the literal arguments supplied at a call.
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

    /// Reads a callback parameter's requirement, keyed by `parameter` so two
    /// callbacks with the same trait requirement stay distinct.
    pub(in crate::read) fn binder_requirement(
        &mut self,
        parameter: SymbolHandle,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<MachineId> {
        // Evaluate type arguments in the signature using the enclosing owner's scope.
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
            let mut row = program.callable_signature(
                id,
                declared,
                values,
                Declarer::Requirement {
                    declares_no_crash_route: declared.contract_axes.declares_no_crash_route(),
                },
            )?;
            program.retain_requirement_policy(id, declared, declared.symbol)?;
            if let RequirementHeaderOrigin::CallableParameter(parameter) = origin
                && let Some((declaration, statement)) =
                    callback_result_relation_statement(program, id, parameter, &row.signature)?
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
            // Register the underlying requirement declaration for checks and selections.
            program.admitted_declarations.include(declared.symbol);
            // Enclosing `const` binders the header reads as inputs
            // (`callable_signature`) follow its formals as static inputs.
            let formal_count = program
                .typed
                .state_parameters
                .span_or_empty(declared.parameters)
                .len();
            row.context.value_parameters =
                parameters.max(row.signature.parameters.len().saturating_sub(formal_count));
            row.context.value_arguments = arguments.to_vec();
            row.context.scope = program.scope.clone();
            row.context.source_scope = program.source_scope.clone();
            row.context.signature_lifetimes = Some(declared.symbol);
            Ok(row)
        })?;
        self.record_requirement_machine(id);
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

    /// Returns true if all state contracts only restate parameter domains.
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::name::Identifier;
    use crate::source_state::trait_definition::{AppliedTraitScope, TraitDefinition};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn applied_service_requirement_at_separates_foreign_handoffs_from_unsupported() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let syms = symbols.insert_children(
            root,
            [
                (SymbolKind::Trait, SymbolNameRef::Static("PlainTrait")),
                (SymbolKind::Machine, SymbolNameRef::Static("plain_method")),
                (SymbolKind::Trait, SymbolNameRef::Static("BoundaryTrait")),
                (SymbolKind::Machine, SymbolNameRef::Static("typed_method")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                (SymbolKind::Machine, SymbolNameRef::Static("lt_method")),
            ],
        );
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let plain_trait_sym = syms.handle_at(0);
        let plain_method_sym = syms.handle_at(1);
        let boundary_trait_sym = syms.handle_at(2);
        let typed_method_sym = syms.handle_at(3);
        let t_param_sym = syms.handle_at(4);
        let lt_method_sym = syms.handle_at(5);

        let plain_methods = typed.trait_machine_signatures.insert_many([StateSignature {
            symbol: plain_method_sym,
            name: Identifier::generated("plain_method"),
            ..Default::default()
        }]);
        typed.push_trait_definition(TraitDefinition {
            symbol: plain_trait_sym,
            is_boundary: false,
            name: Identifier::generated("PlainTrait"),
            machines: plain_methods,
            ..Default::default()
        });

        let method_t = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: t_param_sym,
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        let boundary_methods = typed.trait_machine_signatures.insert_many([
            StateSignature {
                symbol: typed_method_sym,
                name: Identifier::generated("typed_method"),
                type_parameters: method_t,
                ..Default::default()
            },
            StateSignature {
                symbol: lt_method_sym,
                name: Identifier::generated("lt_method"),
                lifetime_parameters: vec![Identifier::generated("a")],
                ..Default::default()
            },
        ]);
        typed.push_trait_definition(TraitDefinition {
            symbol: boundary_trait_sym,
            is_boundary: true,
            name: Identifier::generated("BoundaryTrait"),
            machines: boundary_methods,
            ..Default::default()
        });

        let boundary_def = typed
            .trait_definition_by_symbol(boundary_trait_sym)
            .expect("boundary trait");
        let scope = AppliedTraitScope::abstract_scope(boundary_def);
        let caller = MachineId::new(1).expect("nonzero machine id");
        let mut program = Program::new(&typed, true);

        // ForeignIdentity: non-trait target symbol.
        let not_a_method = program
            .applied_service_requirement_at(
                caller,
                SymbolHandle::invalid(),
                &scope,
                Vec::new(),
                Vec::new(),
            )
            .expect_err("non-trait target must refuse as ForeignIdentity");
        assert_eq!(not_a_method.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: method on a non-boundary trait.
        let not_boundary = program
            .applied_service_requirement_at(
                caller,
                plain_method_sym,
                &scope,
                Vec::new(),
                Vec::new(),
            )
            .expect_err("non-boundary trait method must refuse as ForeignIdentity");
        assert_eq!(not_boundary.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: wrong type argument count for boundary method.
        let wrong_arity = program
            .applied_service_requirement_at(
                caller,
                typed_method_sym,
                &scope,
                Vec::new(),
                Vec::new(),
            )
            .expect_err("wrong method type argument count must refuse as ForeignIdentity");
        assert_eq!(wrong_arity.reason, RefusalReason::ForeignIdentity);

        // Unsupported: lifetime-parameterized boundary method remains Unsupported.
        let lifetime_method = program
            .applied_service_requirement_at(caller, lt_method_sym, &scope, Vec::new(), Vec::new())
            .expect_err("lifetime-parameterized boundary method stays Unsupported");
        assert_eq!(lifetime_method.reason, RefusalReason::Unsupported);
    }
}
