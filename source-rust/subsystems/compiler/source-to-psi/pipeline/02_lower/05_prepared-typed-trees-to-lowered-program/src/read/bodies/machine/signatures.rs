use super::*;
use crate::publication::identity as foreign;

impl<'t> Program<'t> {
    pub(super) fn signature(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        reading: &Reading,
    ) -> Checked<(Signature, MachineContext)> {
        let (machine, state) = self.declaration(id, symbol)?;
        self.served(id, symbol)?;
        self.machine_shape(id, machine, reading)?;
        let mut carrier_width_binders = Vec::new();
        let mut source_alternatives = Vec::new();
        // Map each type parameter to its active type while reading this machine.
        self.scope = match reading {
            Reading::Implementation if self.rigid => self.generic_scope(id, machine)?,
            Reading::Closed | Reading::Implementation | Reading::Provider => Vec::new(),
            Reading::GenericEntry => self.generic_scope(id, machine)?,
            Reading::Applied(arguments) => {
                let mut scope: Vec<_> = self
                    .generic_parameters(id, machine)?
                    .into_iter()
                    .filter(|parameter| {
                        parameter.kind == crate::source_state::data::TypeParameterKind::Type
                    })
                    .map(|parameter| parameter.symbol)
                    .zip(arguments.iter().copied())
                    .collect();
                if self.rigid {
                    for (binder, value) in &self.scope {
                        if matches!(value, ValueType::Rigid(_))
                            && !scope.iter().any(|(existing, _)| existing == binder)
                        {
                            scope.push((*binder, *value));
                        }
                    }
                }
                scope
            }
            Reading::Alternative(arguments) => {
                let mut scope = Vec::new();
                for ((position, parameter), argument) in self
                    .typed
                    .machine_type_parameters(machine)
                    .iter()
                    .enumerate()
                    .filter(|(_, parameter)| {
                        parameter.kind == crate::source_state::data::TypeParameterKind::Type
                    })
                    .zip(arguments.iter().copied())
                {
                    let value = match argument {
                        AlternativeValue::Value(value) => value,
                        AlternativeValue::Source(reference) => {
                            source_alternatives.push((scope.len(), reference));
                            ValueType::Rigid(terminal_check_tables::values::RigidType(
                                position as u32,
                            ))
                        }
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Unbounded(sign),
                        ) => {
                            if !self.machine_requires_unqualified(machine, parameter.symbol) {
                                self.open_qualification_params.push(parameter.symbol);
                            }
                            ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::unbounded(sign),
                            ))
                        }
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Fixed(sign),
                        ) => {
                            if !self.machine_requires_unqualified(machine, parameter.symbol) {
                                self.open_qualification_params.push(parameter.symbol);
                            }
                            carrier_width_binders.push((parameter.symbol, sign));
                            ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::unbounded(sign),
                            ))
                        }
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Other,
                        ) => {
                            let rigid = terminal_check_tables::values::RigidType(position as u32);
                            let mut facts = crate::read::carriers::CarrierFamily::Other.facts();
                            if self.machine_requires_unqualified(machine, parameter.symbol) {
                                facts.assume_unqualified();
                            }
                            self.rigid_carriers.push((rigid, facts));
                            ValueType::Rigid(rigid)
                        }
                    };
                    scope.push((parameter.symbol, value));
                }
                scope
            }
        };
        if matches!(reading, Reading::GenericEntry | Reading::Alternative(_))
            || (self.rigid && matches!(reading, Reading::Implementation))
        {
            self.retain_rigid_scope();
        }
        if self.scope.iter().any(|(binder, _)| !binder.is_valid()) {
            return Err(foreign(id, "type parameter without a symbol"));
        }
        self.read_theorem_parameters(id, machine)?;
        if matches!(
            reading,
            Reading::GenericEntry | Reading::Provider | Reading::Alternative(_)
        ) || (self.rigid && matches!(reading, Reading::Implementation))
        {
            // Record rigid const and type-family parameters in `source_scope`
            // before assuming type equations; `const_inputs` allocates value IDs later.
            let include_type_and_machine =
                matches!(reading, Reading::GenericEntry | Reading::Provider)
                    || (self.rigid && matches!(reading, Reading::Implementation));
            let machine_params = self.typed.machine_type_parameters(machine);
            let has_rigid = self
                .scope
                .iter()
                .any(|(_, value)| matches!(value, ValueType::Rigid(_)))
                || machine_params.iter().any(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                    ) || (include_type_and_machine
                        && matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Type
                                | crate::source_state::data::TypeParameterKind::Machine { .. }
                        ))
                })
                || matches!(reading, Reading::Alternative(arguments) if arguments
                    .iter()
                    .any(|argument| matches!(argument, AlternativeValue::CarrierFamily(_))));
            if has_rigid {
                let mut source = (*self.source_scope).clone();
                source
                    .rigid_parameters
                    .extend(self.scope.iter().filter_map(|(symbol, value)| {
                        matches!(value, ValueType::Rigid(_)).then_some(*symbol)
                    }));
                source
                    .rigid_parameters
                    .extend(machine_params.iter().filter_map(|parameter| {
                        (matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Const { .. }
                                | crate::source_state::data::TypeParameterKind::Value { .. }
                        ) || (include_type_and_machine
                            && matches!(
                                parameter.kind,
                                crate::source_state::data::TypeParameterKind::Type
                                    | crate::source_state::data::TypeParameterKind::Machine { .. }
                            )))
                        .then_some(parameter.symbol)
                    }));
                if let Reading::Alternative(arguments) = reading {
                    source.rigid_parameters.extend(
                        machine_params
                            .iter()
                            .filter(|parameter| {
                                parameter.kind == crate::source_state::data::TypeParameterKind::Type
                            })
                            .zip(arguments.iter())
                            .filter_map(|(parameter, argument)| {
                                matches!(argument, AlternativeValue::CarrierFamily(_))
                                    .then_some(parameter.symbol)
                            }),
                    );
                }
                self.source_scope = std::sync::Arc::new(source);
            }
            self.assume_type_equations(id, machine)?;
        }
        // In a generic check form, `requires` clauses act as assumptions on
        // rigid type families; elsewhere they are proof checks.
        self.premise_reading = matches!(reading, Reading::GenericEntry);
        if self.premise_reading {
            let mut requirements = Vec::new();
            if !machine.contracts.is_empty() {
                for contract in span(
                    |span| self.typed.signature_contracts.span(span),
                    machine.contracts,
                    id,
                    "contract span",
                )? {
                    if contract.kind == SignatureContractKind::Requires {
                        for fact in span(
                            |span| self.typed.proof_facts.span(span),
                            contract.facts,
                            id,
                            "fact span",
                        )? {
                            if let crate::source_state::domain::ProofFact::Expression(expression) =
                                fact
                            {
                                requirements.push(*expression);
                            }
                        }
                    }
                }
            }
            self.assume_premises(id, &requirements)?;
        }
        // Width-dependent types need width input IDs before reading parameter
        // or result types; `contract` below must match this prepared layout.
        let prepared = if matches!(
            reading,
            Reading::GenericEntry | Reading::Alternative(_) | Reading::Applied(_)
        ) || (self.rigid && matches!(reading, Reading::Implementation))
        {
            Some(())
        } else {
            None
        };
        // Open integer widths like `u<bits::<T>()>` and array lengths like
        // `[u8; Count + Bias]` become inputs after carrier-family width binders.
        let open_widths = if prepared.is_some() {
            self.open_width_identities(state)
        } else {
            Vec::new()
        };
        let (prepared, open_extents) = match prepared {
            Some(()) => {
                let inputs = self.prepare_const_scope(
                    id,
                    machine,
                    state,
                    carrier_width_binders.len() + open_widths.len(),
                )?;
                (Some(inputs.formals), inputs.extents)
            }
            None => (None, Vec::new()),
        };
        // The argument may use this machine's own width or extent binder.
        // Form it after the static input slots have their real identities.
        // These arguments were written in the declaration. A substitution's
        // parent supplies its arguments, including this machine's consts.
        if !source_alternatives.is_empty() {
            self.source_scope = self.extended_source_scope(
                source_alternatives
                    .iter()
                    .map(|(position, reference)| (self.scope[*position].0, *reference))
                    .collect(),
            );
            for (position, reference) in source_alternatives {
                let value = self.value_type(id, reference)?;
                self.scope[position].1 = value;
            }
        }
        // A binder's own type can use a computed length. Resolve it before
        // reading the binder, but keep its input after all width inputs.
        let extent_count = open_extents.len();
        let extent_definitions = if let Some(prepared) = &prepared {
            self.bind_open_extents(
                id,
                self.typed.symbols.authored_origin(symbol),
                open_extents,
                prepared,
                None,
            )?
        } else {
            Vec::new()
        };
        let mut binders = if prepared.is_some() {
            self.value_binders(id, machine)?
        } else {
            Vec::new()
        };
        let mut synthetic_width_values = Vec::with_capacity(carrier_width_binders.len());
        if !carrier_width_binders.is_empty()
            && let Some(prepared) = &prepared
        {
            let width_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::width_binder(),
            );
            let start = prepared.values.len()
                - carrier_width_binders.len()
                - open_widths.len()
                - extent_count;
            for (index, ((param_symbol, sign), width_slot)) in carrier_width_binders
                .iter()
                .zip(&prepared.values[start..])
                .enumerate()
            {
                let width_value = width_slot
                    .ok_or_else(|| foreign(id, "carrier family width without an input identity"))?;
                if let Some((_, bound)) = self
                    .scope
                    .iter_mut()
                    .find(|(binder, _)| binder == param_symbol)
                {
                    *bound = ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::parameterized(
                            *sign,
                            semantic_vocabulary::WidthParameter {
                                owner: id,
                                value: width_value,
                            },
                        ),
                    ));
                }
                binders.push(ValueBinder {
                    symbol: SymbolHandle::invalid(),
                    name: format!("__carrier_width_{index}"),
                    value_type: ValueType::plain(width_scalar),
                });
                synthetic_width_values.push(width_value);
            }
        }
        let width_definitions = if let Some(prepared) = &prepared {
            self.bind_open_widths(
                id,
                self.typed.symbols.authored_origin(symbol),
                open_widths,
                prepared,
                extent_count,
                &mut binders,
                None,
            )?
        } else {
            Vec::new()
        };
        binders.extend((0..extent_count).map(open_extent_binder));
        if matches!(reading, Reading::GenericEntry | Reading::Alternative(_))
            || (self.rigid && matches!(reading, Reading::Implementation))
        {
            // Validate each type-equation RHS through `value_type` before
            // binding its rigid parameter in `self.scope`.
            for equation in self
                .typed
                .declared_type_equations
                .span_or_empty(machine.declared_type_equations)
            {
                let value = self.value_type(id, equation.definition)?;
                if let TypeReferenceNode::Named { symbol, .. } = self
                    .typed
                    .type_reference_table
                    .type_reference(equation.parameter)
                    && let Some((_, bound)) =
                        self.scope.iter_mut().find(|(binder, _)| binder == symbol)
                    && matches!(bound, ValueType::Rigid(_))
                {
                    *bound = value;
                }
            }
        }
        if !self.contracts_restate_formal_domains(state) {
            return Err(crate::reject(
                id,
                self.declared_at(machine.symbol),
                "contracts belong on the machine header rather than on a state",
            ));
        }
        // Indexed-data theorems are read via `families`, not as ordinary bodies.
        self.reading_template = (self.mathematical_template(machine)
            && !self.is_family_theorem(machine))
        .then_some(machine.symbol);
        // Family theorems express contracts over indexed data rather than
        // machine parameters, so `families` reads their contracts instead.
        let contracts = if self.mathematical
            && (self.named_law_clause(machine).is_some()
                || (self.is_family_theorem(machine) && self.has_data_values(id, machine)))
        {
            arena::HandleSpan::empty()
        } else if !self.mathematical && self.direct_proof_citation(machine) {
            // Only subject declarations are guaranteed to be checked in this
            // compilation's mathematical signature. Export no runtime facts.
            let unavailable = || {
                crate::reject(
                    id,
                    self.declared_at(machine.symbol),
                    "a direct proof citation requires a local mathematical declaration",
                )
            };
            let Some(crate::read::LocalSummaryScope::Compilation(subjects)) =
                &self.local_summary_scope
            else {
                return Err(unavailable());
            };
            if !self.owned_by_subject(id, machine.symbol, subjects, self.purpose)? {
                return Err(unavailable());
            }
            arena::HandleSpan::from_parts(machine.contracts.start(), 1)
        } else {
            machine.contracts
        };
        let conformer_requirement = self
            .conformer_requirement(id, machine)?
            .map(|(_, requirement)| requirement.symbol);
        let read = if let Some(requirement) = conformer_requirement {
            self.with_boundary_provider_requirement(requirement, |program| {
                program.contract(
                    id,
                    state.symbol,
                    state.parameters,
                    state.return_type,
                    contracts,
                    Declarer::Machine {
                        declares_no_crash_route: machine.declares_no_crash_route,
                        is_public: machine.is_public,
                    },
                    &binders,
                    &[],
                )
            })
        } else {
            self.contract(
                id,
                state.symbol,
                state.parameters,
                state.return_type,
                contracts,
                Declarer::Machine {
                    declares_no_crash_route: machine.declares_no_crash_route,
                    is_public: machine.is_public,
                },
                &binders,
                &[],
            )
        };
        self.reading_template = None;
        let (mut signature, mut names) = read?;
        names.requires.extend(
            std::iter::repeat_with(crate::ClauseText::default)
                .take(width_definitions.len() + extent_definitions.len()),
        );
        signature.requires.extend(width_definitions);
        signature.requires.extend(extent_definitions);
        if !synthetic_width_values.is_empty() {
            let width_integer = semantic_vocabulary::IntegerType::width_binder();
            let width_scalar = semantic_vocabulary::ScalarType::Integer(width_integer);
            // Prepend `0 < width` so later domain predicates and `requires`
            // clauses can prove literal fit at parameterized widths.
            let mut prefix = Vec::with_capacity(synthetic_width_values.len());
            for width_value in &synthetic_width_values {
                prefix.push(semantic_vocabulary::Proposition::LessThan(
                    semantic_vocabulary::ScalarTerm::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(0),
                        scalar_type: width_integer,
                    },
                    semantic_vocabulary::ScalarTerm::value(*width_value, width_scalar),
                ));
            }
            signature.requires.splice(0..0, prefix);
            names.requires.splice(
                0..0,
                std::iter::repeat_with(crate::ClauseText::default)
                    .take(synthetic_width_values.len()),
            );
        }
        if prepared
            .as_ref()
            .is_some_and(|prepared| !prepared.matches(&signature))
        {
            return Err(foreign(
                id,
                "dependent signature differs from its prepared input shapes",
            ));
        }
        // Omitting suspension/blocking means Never on both private and public
        // machines (`question-mark-operational-modality`).
        signature.operational = crate::body::OperationalCeilings {
            suspension: Some(machine.suspends),
            blocking: Some(machine.blocks),
            must_suspend: machine.suspend_modality.is_guaranteed(),
            must_block: machine.block_modality.is_guaranteed(),
            must_crash: signature.operational.must_crash,
        };

        signature.termination = self.termination(machine);
        self.with_member_conformance(machine.symbol, |program| {
            program.inherit_requirement_contract(id, machine, &mut signature, &mut names)
        })?;
        // Inherited `requires` clauses carry the requirement's premises.
        self.published_premises(id, machine, signature.termination_premises.len())?;
        // Header clauses belong to `machine`; parameters belong to `state`.
        signature.reaches = self.reach_ceiling(id, machine.symbol, machine.service_reach_row)?;
        signature.invokes = self.entry_ceiling(
            id,
            self.typed.machine_invokes(machine),
            span(
                |span| self.typed.state_parameters.span(span),
                state.parameters,
                id,
                "entry parameter span",
            )?,
            false,
        )?;
        // Diagnostics use the authored declaration name, not a stage 04 clone.
        let authored = crate::template_of(self.typed, symbol)
            .and_then(|template| self.typed.machine_by_symbol(template))
            .unwrap_or(machine);
        names.machine = authored.name.as_str().to_owned();
        names.declared = self
            .typed
            .symbols
            .symbol_provenance_source_span(authored.symbol);
        names.state = state.name.as_str().to_owned();
        let mut has_body_law_contract = true;
        if (matches!(reading, Reading::Closed | Reading::Provider)
            || matches!(reading, Reading::Applied(_)) && self.unapplied_map_body(symbol))
            && let Some((owner, requirement)) = self.conformer_requirement(id, machine)?
        {
            let rigid_map_member = self.rigid
                && matches!(reading, Reading::Applied(_))
                && self.unapplied_map_body(symbol);
            let (arguments, sources) = if rigid_map_member {
                (Vec::new(), Vec::new())
            } else {
                self.conformer_value_bindings(id, machine, requirement)?
            };
            // Read requirement clauses in this implementation's conformance scope.
            let (routed, routed_names) =
                self.with_member_conformance(machine.symbol, |program| {
                    program.with_boundary_provider_requirement(requirement.symbol, |program| {
                        program.with_conformer_source_scope(sources, |program| {
                            let view_owner = program
                                .unapplied_map_body(machine.symbol)
                                .then_some(machine.symbol)
                                .or(program.signature_view_owner);
                            let outer_view =
                                std::mem::replace(&mut program.signature_view_owner, view_owner);
                            let read = if rigid_map_member {
                                program.with_method_parameters(
                                    id,
                                    machine,
                                    requirement,
                                    |program| {
                                        let own =
                                            program.requirement_value_sources(id, requirement)?;
                                        let values = if own.is_empty() && !binders.is_empty() {
                                            RequirementValues::BoundWithEnclosing {
                                                arguments: &[],
                                                enclosing: &binders,
                                            }
                                        } else {
                                            RequirementValues::Rigid
                                        };
                                        program.applied_requirement_signature(
                                            id,
                                            requirement,
                                            values,
                                        )
                                    },
                                )
                            } else {
                                program.requirement_signature(id, requirement, &arguments)
                            };
                            program.signature_view_owner = outer_view;
                            read
                        })
                    })
                })?;
            self.same_conformer_shape(id, &signature, &routed, machine.symbol)?;
            self.retain_requirement_policy(id, requirement, machine.symbol)?;
            // Expose the requirement's contract to external callers while keeping
            // the member's own guarantees for sibling members (`RealizedGuarantee`).
            // The separate conformance proof checks the member's own contract.
            if !signature.ensures.is_empty()
                && !self
                    .realized_ensures
                    .iter()
                    .any(|(member, _)| *member == machine.symbol)
            {
                self.realized_ensures
                    .push((machine.symbol, signature.ensures.clone()));
            }
            // The kernel proves the body's own law. A public entry can reuse it
            // only at the same premises and conclusions.
            has_body_law_contract =
                signature.requires == routed.requires && signature.ensures == routed.ensures;
            signature.requires = routed.requires;
            signature.ensures = routed.ensures;
            signature.membership_requires = routed.membership_requires;
            signature.membership_ensures = routed.membership_ensures;
            signature.content_ensures = routed.content_ensures;
            names.requires = routed_names.requires;
            names.ensures = routed_names.ensures;
            // Keep the member's own reach here; the conformance proof checks it
            // fits within `routed.reaches` (`effects.md`, `conformances.md`).
            // `BoundaryMachineDeclaration` still publishes the slot's ceiling.
            signature.invokes = routed.invokes;
            signature.operational = routed.operational;
            signature.termination = routed.termination;
            if !matches!(routed.crashes, CrashCeiling::Inferred) {
                signature.crashes = routed.crashes;
            }
            let witness = crate::ConformanceWitness {
                declaring_trait: owner,
                requirement: requirement.symbol,
                implementation: machine.symbol,
                value_arguments: arguments,
            };
            self.record_conformance_witness(witness);
        } else if matches!(reading, Reading::GenericEntry)
            && let Some((owner, requirement)) = self.conformer_requirement(id, machine)?
        {
            let witness = crate::ConformanceWitness {
                declaring_trait: owner,
                requirement: requirement.symbol,
                implementation: machine.symbol,
                value_arguments: Vec::new(),
            };
            self.record_conformance_witness(witness);
        }
        Ok((
            signature,
            MachineContext {
                names,
                value_parameters: binders.len(),
                synthetic_width_binders: synthetic_width_values.len(),
                has_body_law_contract,
                ..Default::default()
            },
        ))
    }
}
