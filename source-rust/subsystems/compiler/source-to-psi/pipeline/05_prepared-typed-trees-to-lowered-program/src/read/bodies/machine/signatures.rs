use super::*;

impl<'t> Program<'t> {
    pub(super) fn signature(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        reading: &Reading,
    ) -> Checked<(Signature, MachineNames, usize, usize)> {
        let (machine, state) = self.declaration(id, symbol)?;
        self.served(id, symbol)?;
        self.machine_shape(id, machine, reading)?;
        let mut carrier_width_binders = Vec::new();
        // What each type parameter stands for while this machine is read.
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
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Unbounded(sign),
                        ) => ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                            semantic_vocabulary::IntegerType::unbounded(sign),
                        )),
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Fixed(sign),
                        ) => {
                            carrier_width_binders.push((parameter.symbol, sign));
                            ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::unbounded(sign),
                            ))
                        }
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Other,
                        ) => {
                            let rigid = terminal_check_tables::values::RigidType(position as u32);
                            self.rigid_carriers
                                .push((rigid, crate::read::carriers::CarrierFamily::Other.facts()));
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
            return Err(refuse_at(
                id,
                Unserved::Spelling("type parameter without a symbol"),
            ));
        }
        self.read_theorem_parameters(id, machine)?;
        if matches!(
            reading,
            Reading::GenericEntry | Reading::Provider | Reading::Alternative(_)
        ) || (self.rigid && matches!(reading, Reading::Implementation))
        {
            // Definition arguments belong to this preceding scope. Keep their
            // const binders and carrier-family type binders here before adding
            // any definition frame; actual scalar input identities are still
            // allocated by const_inputs.
            let mut source = (*self.source_scope).clone();
            source
                .rigid_parameters
                .extend(self.scope.iter().filter_map(|(symbol, value)| {
                    matches!(value, ValueType::Rigid(_)).then_some(*symbol)
                }));
            source.rigid_parameters.extend(
                self.typed
                    .machine_type_parameters(machine)
                    .iter()
                    .filter_map(|parameter| {
                        (matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Const { .. }
                                | crate::source_state::data::TypeParameterKind::Value { .. }
                        ) || ((matches!(reading, Reading::GenericEntry | Reading::Provider)
                            || (self.rigid && matches!(reading, Reading::Implementation)))
                            && matches!(
                                parameter.kind,
                                crate::source_state::data::TypeParameterKind::Type
                                    | crate::source_state::data::TypeParameterKind::Machine { .. }
                            )))
                        .then_some(parameter.symbol)
                    }),
            );
            if let Reading::Alternative(arguments) = reading {
                source.rigid_parameters.extend(
                    self.typed
                        .machine_type_parameters(machine)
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
            self.assume_type_equations(id, machine)?;
        }
        // A generic check form's requirements are what its body may assume
        // of its rigid type parameters' carrier families; every other
        // machine's requirements over them are obligations.
        self.premise_reading = matches!(reading, Reading::GenericEntry);
        if self.premise_reading {
            let mut requirements = Vec::new();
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
                        if let crate::source_state::domain::ProofFact::Expression(expression) = fact
                        {
                            requirements.push(*expression);
                        }
                    }
                }
            }
            self.assume_premises(id, &requirements)?;
        }
        // A dependent carrier needs its width's real input identity before
        // either its formal or result type can be read. Shape preparation
        // emits no storage, regions or types; the one ordinary read below
        // must reproduce this exact allocation.
        let prepared = if matches!(
            reading,
            Reading::GenericEntry | Reading::Alternative(_) | Reading::Applied(_)
        ) || (self.rigid && matches!(reading, Reading::Implementation))
        {
            Some(())
        } else {
            None
        };
        // A computed length this form leaves open, such as `[u8; Count + Bias]`
        // under a rigid `Count`, is an input after the width binders.
        let open_extents = if prepared.is_some() {
            self.open_extent_identities(state)
        } else {
            Vec::new()
        };
        let prepared = match prepared {
            Some(()) => Some(self.prepare_const_scope(
                id,
                machine,
                state,
                carrier_width_binders.len() + open_extents.len(),
            )?),
            None => None,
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
            let start = prepared.values.len() - carrier_width_binders.len() - open_extents.len();
            for (index, ((param_symbol, sign), width_slot)) in carrier_width_binders
                .iter()
                .zip(&prepared.values[start..])
                .enumerate()
            {
                let width_value = width_slot.ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Parameter("carrier family width without an input identity"),
                    )
                })?;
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
        if let Some(prepared) = &prepared {
            let start = prepared.values.len() - open_extents.len();
            let owner = self.typed.symbols.authored_origin(symbol);
            for (index, ((identity, argument), slot)) in open_extents
                .into_iter()
                .zip(&prepared.values[start..])
                .enumerate()
            {
                let value = slot.ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Parameter("open array length without an input identity"),
                    )
                })?;
                self.open_extent_length(id, owner, argument)?;
                binders.push(crate::read::machine::open_extent_binder(index));
                self.open_extents.push(crate::read::OpenExtent {
                    identity,
                    owner: id,
                    value,
                });
            }
        }
        if matches!(reading, Reading::GenericEntry | Reading::Alternative(_))
            || (self.rigid && matches!(reading, Reading::Implementation))
        {
            // Equality does not establish the formation of either operand.
            // Read each definition through ordinary storage/type formation
            // before its identity can simplify the written requirement.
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
            return Err(refuse_at(id, Unserved::Contract("contracts on a state")));
        }
        // A theorem over indexed data is read from its own body
        // (`families`), not as a body of lets and one value.
        self.reading_template = (self.mathematical_template(machine)
            && !self.is_family_theorem(machine))
        .then_some(machine.symbol);
        // A theorem over a family indexed by data states its contract over
        // values that are no formals of it: the mathematical signature
        // reads that contract from the theorem (`families`), and the
        // machine's own signature states nothing.
        let contracts = if self.mathematical
            && (self.named_law_clause(machine).is_some()
                || (self.is_family_theorem(machine) && self.has_data_values(id, machine)))
        {
            arena::HandleSpan::empty()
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
        if !synthetic_width_values.is_empty() {
            let width_integer = semantic_vocabulary::IntegerType::width_binder();
            let width_scalar = semantic_vocabulary::ScalarType::Integer(width_integer);
            // Prepend width positivity before formal domain predicates and
            // authored `requires` so contract term formation can rely on
            // `0 < width` when proving literal fit at parameterized widths.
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
            return Err(refuse_at(
                id,
                Unserved::Machine("dependent signature differs from its prepared input shapes"),
            ));
        }
        // Under `question-mark-operational-modality`, omission uniformly means
        // Never on private and public machines alike.
        signature.operational = crate::body::OperationalCeilings {
            suspension: Some(machine.suspends),
            blocking: Some(machine.blocks),
            must_suspend: machine.suspend_modality.is_guaranteed(),
            must_block: machine.block_modality.is_guaranteed(),
            must_crash: signature.operational.must_crash,
        };

        signature.termination = self.termination(id, machine)?;
        self.with_member_conformance(machine.symbol, |program| {
            program.inherit_requirement_contract(id, machine, &mut signature, &mut names)
        })?;
        // A machine's header clauses belong to the machine declaration; its
        // formals belong to its one state, which `contract` was given.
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
        // Diagnostics name the declaration the author wrote, not a clone
        // stage 04 generated from it.
        let authored = crate::template_of(self.typed, symbol)
            .and_then(|template| self.typed.machine_by_symbol(template))
            .unwrap_or(machine);
        names.machine = authored.name.as_str().to_owned();
        names.declared = self
            .typed
            .symbols
            .symbol_provenance_source_span(authored.symbol);
        names.state = state.name.as_str().to_owned();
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
            // The requirement's clauses name the rows of this member's
            // implementation, as the member's own clauses do.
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
            // There is one executable entry: its caller-facing contract is
            // the requirement's. The member's own clauses remain owed by
            // the independent root-scoped conformance witness.
            // Calls expose the requirement's contracts. The independent
            // witness checks the member under its own contract; abstract
            // reach additionally needs the selected installation below.
            // The member's own guarantees still reach the other members of
            // its implementation (`RealizedGuarantee`).
            if !signature.ensures.is_empty()
                && !self
                    .realized_ensures
                    .iter()
                    .any(|(member, _)| *member == machine.symbol)
            {
                self.realized_ensures
                    .push((machine.symbol, signature.ensures.clone()));
            }
            signature.requires = routed.requires;
            signature.ensures = routed.ensures;
            signature.membership_requires = routed.membership_requires;
            signature.membership_ensures = routed.membership_ensures;
            signature.content_ensures = routed.content_ensures;
            names.requires = routed_names.requires;
            names.ensures = routed_names.ensures;
            // A requirement's written reach is a ceiling on admitted
            // implementations (`effects.md`, `conformances.md`). The member
            // keeps its own authored ceiling or inferred body reach, and the
            // conformance witness checks that it fits within `routed.reaches`.
            // Boundary calls still publish the slot's requirement ceiling on
            // `BoundaryMachineDeclaration`, never a narrower provider body.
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
            if !self.conformance_witnesses.contains(&witness) {
                self.conformance_witnesses.push(witness);
            }
        } else if matches!(reading, Reading::GenericEntry)
            && let Some((owner, requirement)) = self.conformer_requirement(id, machine)?
        {
            let witness = crate::ConformanceWitness {
                declaring_trait: owner,
                requirement: requirement.symbol,
                implementation: machine.symbol,
                value_arguments: Vec::new(),
            };
            if !self.conformance_witnesses.contains(&witness) {
                self.conformance_witnesses.push(witness);
            }
        }
        Ok((
            signature,
            names,
            binders.len(),
            synthetic_width_values.len(),
        ))
    }
}
