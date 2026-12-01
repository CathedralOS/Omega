use super::*;

impl<'t> Program<'t> {
    /// A trait requirement's signature and contract. The typed trees hold a
    /// requirement as a bare signature, not as a machine. `arguments` are
    /// the literals of its value parameters, in declaration order: its
    /// clauses are read with each binder standing for its literal, so the
    /// contract is the one a call with those static arguments is held to.
    pub(in crate::read) fn requirement_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<(Signature, MachineNames)> {
        let (signature, names) = self.declared_requirement_signature(id, requirement, arguments)?;
        Ok((signature, names))
    }

    /// An observation uses the ordinary declaration's full contract. Catalog
    /// custody fixes its meaning, while its actual formal still owes normal
    /// shared-loan formation at each call.
    pub(in crate::read) fn byte_observation_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Signature> {
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(target),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, target);
        let read = self.read_byte_observation_signature(id, target);
        self.lifetime_owner = owner;
        self.elision = elision;
        read
    }

    pub(super) fn read_byte_observation_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Signature> {
        use language_core::sealed_intrinsics::CompilerPrimitive;
        let unavailable = |detail| refuse_at(id, Unserved::Call(detail));
        let Some((CompilerPrimitive::ByteObservation(_), _schema)) = self
            .typed
            .compiler_primitive_schema(target)
            .map_err(|_| unavailable("byte observation has no complete authenticated schema"))?
        else {
            return Err(unavailable("byte observation has no exact catalog custody"));
        };
        self.served(id, target)?;
        let (machine, state) = self.declaration(id, target)?;
        if !machine.is_public
            || machine.interface_exposure != crate::declaration_selection::AuthoredDeclarationSelectionExposure::PublicInterface
            || machine.purpose != MachinePurpose::Runtime
            || machine.spelling.is_some()
            || machine.type_parameters != arena::HandleSpan::empty()
            || machine.lifetime_parameters.len() != 1
            || machine.admitted_same_stack_bytes != 0
            || machine.assembly_target_requirement != language_core::inline_assembly::AsmTargetApplicability::Any
            || !machine.suspends_keyword_source_spans.is_empty()
            || !machine.blocks_keyword_source_spans.is_empty()
            || !state.statement_nodes.is_empty() || !state.contracts.is_empty()
            || self.typed.state_parameters(state).iter().any(|formal|
                formal.is_const || formal.is_mutable
                || formal.relevance != language_core::BindingRelevance::Relevant)
        {
            return Err(unavailable("byte observation has another static, operational or entry contract"));
        }
        let signature = self.pure_primitive_contract(id, machine, state)?;
        let valid_parameter = match signature.parameters.as_slice() {
            [ValueType::Record(record, qualification, _)] if qualification.domains.is_empty() => {
                matches!(
                    self.data_type(id, *record)?.shape,
                    crate::body::StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                        }
                    )
                )
            }
            _ => false,
        };
        let input_region = crate::read::regions::Region::Parameter(
            crate::source_state::type_identity::LifetimeParameterIdentity {
                declaration: machine.symbol,
                ordinal: 0,
            },
        );
        if !valid_parameter
            || signature.borrowed.len() != 1
            || signature.borrowed[0].position != 0
            || signature.borrowed[0].access != language_core::ReferenceAccess::Shared
            || signature.borrowed[0].referent != crate::body::BorrowedReferent::Slice
            || self.region_tuple(signature.borrowed[0].regions) != [input_region]
            || self.region_tuple(signature.parameters[0].regions()) != [input_region]
            || !signature.erased.is_empty()
            || signature.result != Some(ValueType::plain(semantic_vocabulary::ScalarType::Boolean))
            || !signature.requires.is_empty()
            || !signature.ensures.is_empty()
            || signature.crashes != CrashCeiling::DeclaredNone
            || signature.reaches != crate::Ceiling::Authored(Vec::new())
            || signature.invokes != crate::Ceiling::Authored(Vec::new())
            || signature.termination != Termination::Promised
            || signature.ranking.is_some()
            || machine.suspends
            || machine.blocks
        {
            return Err(unavailable(
                "byte observation differs from its complete pure byte-view contract",
            ));
        }
        Ok(signature)
    }

    pub(super) fn pure_primitive_contract_with(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
        bound: &[(SymbolHandle, semantic_vocabulary::ScalarTerm)],
    ) -> Checked<Signature> {
        let (mut signature, _) = self.contract(
            id,
            machine.symbol,
            state.parameters,
            state.return_type,
            machine.contracts,
            Declarer::Machine {
                declares_no_crash_route: machine.declares_no_crash_route,
                is_public: machine.is_public,
            },
            &[],
            bound,
        )?;
        signature.termination = self.termination(id, machine)?;
        signature.reaches = self.reach_ceiling(id, machine.symbol, machine.service_reach_row)?;
        signature.invokes = self.entry_ceiling(
            id,
            self.typed.machine_invokes(machine),
            self.typed.state_parameters(state),
            true,
        )?;
        signature.operational = crate::body::OperationalCeilings {
            suspension: Some(machine.suspends),
            blocking: Some(machine.blocks),
            must_suspend: machine.suspend_modality.is_guaranteed(),
            must_block: machine.block_modality.is_guaranteed(),
            must_crash: signature.operational.must_crash,
        };
        Ok(signature)
    }

    pub(super) fn pure_primitive_contract(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
    ) -> Checked<Signature> {
        self.pure_primitive_contract_with(id, machine, state, &[])
    }

    pub(in crate::read) fn packed_integer_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
        immediates: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<(
        language_core::sealed_intrinsics::PackedIntegerPrimitive,
        Signature,
    )> {
        use language_core::sealed_intrinsics::CompilerPrimitive;
        let unavailable = |detail| refuse_at(id, Unserved::Call(detail));
        let Some((CompilerPrimitive::PackedInteger(primitive), _schema)) = self
            .typed
            .compiler_primitive_schema(target)
            .map_err(|_| unavailable("packed operation has no complete authenticated schema"))?
        else {
            return Err(unavailable("packed operation has no exact catalog custody"));
        };
        if immediates.len() != primitive.immediates() {
            return Err(unavailable("packed operation immediate count mismatch"));
        }
        self.served(id, target)?;
        let (machine, state) = self.declaration(id, target)?;
        let type_parameters = self.typed.machine_type_parameters(machine);
        if type_parameters.len() != immediates.len() {
            return Err(unavailable("packed operation header parameter mismatch"));
        }
        let bound: Vec<_> = type_parameters
            .iter()
            .zip(immediates.iter().cloned())
            .map(|(parameter, term)| (parameter.symbol, term))
            .collect();
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(target),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, target);
        let read = self.pure_primitive_contract_with(id, machine, state, &bound);
        self.lifetime_owner = owner;
        self.elision = elision;
        let signature = read?;
        let inputs = primitive.inputs();
        let all_record_params = signature.parameters.len() == inputs
            && signature
                .parameters
                .iter()
                .all(|param| matches!(param, ValueType::Record(..)));
        let same_inputs = inputs < 2
            || matches!(
                primitive,
                language_core::sealed_intrinsics::PackedIntegerPrimitive::Yuv420Bt601Row16ToRgba
            )
            || signature
                .parameters
                .windows(2)
                .all(|pair| pair[0] == pair[1]);
        let result_ok = matches!(signature.result, Some(ValueType::Record(..)));
        if !all_record_params
            || !same_inputs
            || !result_ok
            || signature.borrowed.len() != inputs
            || !signature
                .borrowed
                .iter()
                .enumerate()
                .all(|(position, formal)| {
                    formal.position == position
                        && formal.access == language_core::ReferenceAccess::Shared
                        && formal.referent == crate::body::BorrowedReferent::Value
                })
            || !signature.erased.is_empty()
            || signature.requires.len() > primitive.immediates()
            || !signature.ensures.is_empty()
            || signature.crashes != CrashCeiling::DeclaredNone
            || signature.reaches != crate::Ceiling::Authored(Vec::new())
            || signature.invokes != crate::Ceiling::Authored(Vec::new())
            || signature.termination != Termination::Promised
            || signature.ranking.is_some()
            || machine.suspends
            || machine.blocks
        {
            return Err(unavailable(
                "packed operation lost its shared arrays, owned result or pure contract",
            ));
        }
        Ok((primitive, signature))
    }

    pub(in crate::read) fn packed_integer_requirement(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
    ) -> Checked<MachineId> {
        use crate::source_state::data::TypeParameterKind;
        use language_core::sealed_intrinsics::CompilerPrimitive;
        let unavailable = |detail| refuse_at(caller, Unserved::Call(detail));
        let Some((CompilerPrimitive::PackedInteger(primitive), _)) = self
            .typed
            .compiler_primitive_schema(target)
            .map_err(|_| unavailable("packed operation has no complete authenticated schema"))?
        else {
            return Err(unavailable("packed operation has no exact catalog custody"));
        };
        let origin = RequirementHeaderOrigin::Declared(target);
        for &(known, id) in &self.requirement_headers {
            if known == origin
                && self.symbols.get(id) == Some(&target)
                && let Some(row) = self.machine_context(id)
                && row.value_arguments.is_empty()
                && row.value_parameters == primitive.immediates()
                && row.scope == self.scope
                && row.source_scope == self.source_scope
            {
                return Ok(id);
            }
        }
        let id = self.read_row(target, |program, id| {
            let row_unavailable = |detail| refuse_at(id, Unserved::Call(detail));
            let Some((CompilerPrimitive::PackedInteger(primitive), _)) = program
                .typed
                .compiler_primitive_schema(target)
                .map_err(|_| {
                    row_unavailable("packed operation has no complete authenticated schema")
                })?
            else {
                return Err(row_unavailable(
                    "packed operation has no exact catalog custody",
                ));
            };
            program.served(id, target)?;
            let (machine, state) = program.declaration(id, target)?;
            let type_parameters = program.typed.machine_type_parameters(machine);
            if type_parameters.len() != primitive.immediates() {
                return Err(row_unavailable(
                    "packed operation header parameter mismatch",
                ));
            }
            let mut rigid = Vec::with_capacity(type_parameters.len());
            for parameter in &type_parameters {
                if parameter.bounds != crate::source_state::data::DataProperties::default() {
                    return Err(row_unavailable("packed operation parameter has bounds"));
                }
                let (TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference }) = parameter.kind
                else {
                    return Err(row_unavailable(
                        "packed operation parameter must be a constant",
                    ));
                };
                let scalar_type = program.scalar_type(id, type_reference)?;
                let semantic_vocabulary::ScalarType::Integer(int_type) = scalar_type else {
                    return Err(row_unavailable(
                        "packed operation constant parameter must be an integer",
                    ));
                };
                if int_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
                    || int_type.bits() != Some(64)
                    || int_type.is_address()
                {
                    return Err(row_unavailable(
                        "packed operation constant parameter must be u64",
                    ));
                }
                rigid.push(ValueBinder {
                    symbol: parameter.symbol,
                    name: program.typed.symbols.name(parameter.symbol).to_owned(),
                    value_type: ValueType::Scalar(scalar_type, Qualification::NONE),
                });
            }
            let elision = std::mem::replace(
                &mut program.elision,
                crate::read::regions::Elision::Inputs(target),
            );
            let owner = std::mem::replace(&mut program.lifetime_owner, target);
            let read = program.contract(
                id,
                machine.symbol,
                state.parameters,
                state.return_type,
                machine.contracts,
                Declarer::Machine {
                    declares_no_crash_route: machine.declares_no_crash_route,
                    is_public: machine.is_public,
                },
                &rigid,
                &[],
            );
            program.lifetime_owner = owner;
            program.elision = elision;
            let (mut signature, names) = read?;
            signature.termination = program.termination(id, machine)?;
            signature.reaches =
                program.reach_ceiling(id, machine.symbol, machine.service_reach_row)?;
            signature.invokes = program.entry_ceiling(
                id,
                program.typed.machine_invokes(machine),
                program.typed.state_parameters(state),
                true,
            )?;
            signature.operational = crate::body::OperationalCeilings {
                suspension: Some(machine.suspends),
                blocking: Some(machine.blocks),
                must_suspend: machine.suspend_modality.is_guaranteed(),
                must_block: machine.block_modality.is_guaranteed(),
                must_crash: signature.operational.must_crash,
            };
            let inputs = primitive.inputs();
            let all_record_params = signature.parameters.len() == inputs + rigid.len()
                && signature.parameters[..inputs]
                    .iter()
                    .all(|param| matches!(param, ValueType::Record(..)));
            let same_inputs = inputs < 2
                || matches!(
                    primitive,
                    language_core::sealed_intrinsics::PackedIntegerPrimitive::Yuv420Bt601Row16ToRgba
                )
                || signature
                    .parameters
                    .windows(2)
                    .all(|pair| pair[0] == pair[1]);
            let result_ok = matches!(signature.result, Some(ValueType::Record(..)));
            if !all_record_params
                || !same_inputs
                || !result_ok
                || signature.borrowed.len() != inputs
                || !signature
                    .borrowed
                    .iter()
                    .enumerate()
                    .all(|(position, formal)| {
                        formal.position == position
                            && formal.access == language_core::ReferenceAccess::Shared
                            && formal.referent == crate::body::BorrowedReferent::Value
                    })
                || !signature.erased.is_empty()
                || signature.requires.len() > rigid.len()
                || !signature.ensures.is_empty()
                || signature.crashes != CrashCeiling::DeclaredNone
                || signature.reaches != crate::Ceiling::Authored(Vec::new())
                || signature.invokes != crate::Ceiling::Authored(Vec::new())
                || signature.termination != Termination::Promised
                || signature.ranking.is_some()
                || machine.suspends
                || machine.blocks
            {
                return Err(row_unavailable(
                    "packed operation lost its shared arrays, owned result or pure contract",
                ));
            }
            program.retain_pure_requirement_policy(id)?;
            program.admitted_declarations.include(target);
            program
                .generic_binders
                .extend(type_parameters.iter().map(|parameter| parameter.symbol));
            Ok(MachineRow {
                signature,
                context: MachineContext {
                    names,
                    value_parameters: rigid.len(),
                    value_arguments: Vec::new(),
                    scope: program.scope.clone(),
                    source_scope: program.source_scope.clone(),
                    const_scope: Vec::new(),
                    ..Default::default()
                },
            })
        })?;
        self.requirements.push(id);
        self.requirement_headers.push((origin, id));
        Ok(id)
    }

    /// Core's authenticated numeric catalog supplies its exact pure contract.
    /// The receiver independently checks this same contract and all declared
    /// source coordinates; selecting it here grants no target realization.
    pub(in crate::read) fn numeric_primitive_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Signature> {
        let unavailable = |detail| refuse_at(id, Unserved::Call(detail));
        if self.typed.symbols.sealed_intrinsic(target)
            != Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement)
        {
            return Err(unavailable(
                "numeric primitive has no exact catalog custody",
            ));
        }
        let requirement =
            crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(
                self.typed, target,
            )
            .ok_or_else(|| unavailable("numeric primitive has no complete declaration"))?;
        let meaning = self
            .typed
            .numeric_intrinsic_execution(target)
            .ok_or_else(|| unavailable("numeric primitive has no closed semantic meaning"))?;
        let ensures =
            terminal_semantics::numeric_primitives::ensures(meaning).map_err(unavailable)?;
        let parameters = requirement
            .parameters
            .iter()
            .map(|formal| {
                let (value_type, erased, borrowed) = self.formal(id, formal)?;
                if erased || borrowed.is_some() || formal.is_const || formal.is_mutable {
                    return Err(unavailable("numeric primitive has a noncanonical formal"));
                }
                Ok(value_type)
            })
            .collect::<Checked<Vec<_>>>()?;
        let result = self.result_type(id, requirement.return_type)?;
        let expected = meaning
            .signature()
            .ok_or_else(|| unavailable("numeric primitive has no scalar signature"))?;
        let expected_operand = semantic_vocabulary::ScalarType::from_numeric_type(expected.operand)
            .ok_or_else(|| unavailable("numeric primitive has no scalar operand"))?;
        let expected_result = terminal_semantics::numeric_primitives::result_scalar_type(meaning)
            .map_err(unavailable)?;
        let qualification = match terminal_semantics::numeric_primitives::result_policy(meaning)
            .map_err(unavailable)?
        {
            None => Qualification::NONE,
            Some(domain) => {
                Qualification::of_policy(crate::body::Policy::of_domain(domain).ok_or_else(
                    || unavailable("numeric primitive has an unsupported result policy"),
                )?)
            }
        };
        if parameters.len() != expected.operand_count
            || parameters
                .iter()
                .any(|parameter| *parameter != ValueType::plain(expected_operand))
            || result != Some(ValueType::Scalar(expected_result, qualification))
        {
            return Err(unavailable(
                "numeric primitive differs from its canonical scalar signature",
            ));
        }
        let signature = Signature {
            operational: crate::body::OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters,
            erased: Vec::new(),
            borrowed: Vec::new(),
            result,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            content_ensures: Vec::new(),
            requires: terminal_semantics::numeric_primitives::requires(meaning)
                .map_err(unavailable)?,
            ensures,
            crashes: {
                let mut routes = terminal_semantics::numeric_primitives::crash_routes(meaning)
                    .map_err(unavailable)?;
                for route in &mut routes {
                    for guard in &mut route.alternatives {
                        if let CrashRouteGuard::Predicate(predicate) = guard {
                            *predicate = CrashPredicateTerm::new(canonical::canonical_clause(
                                predicate.proposition().clone(),
                                id,
                            )?);
                        }
                    }
                }
                if routes.is_empty() {
                    CrashCeiling::DeclaredNone
                } else {
                    CrashCeiling::Authored(routes)
                }
            },
            reaches: crate::Ceiling::Authored(Vec::new()),
            invokes: crate::Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        self.numeric_contract_sources(id, &requirement, &signature)?;
        Ok(signature)
    }
}
