use super::*;
use crate::publication::identity as foreign;
use semantic_vocabulary::Proposition;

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
        let Some((CompilerPrimitive::ByteObservation(_), _schema)) = self
            .typed
            .compiler_primitive_schema(target)
            .map_err(|_| foreign(id, "byte observation has no complete authenticated schema"))?
        else {
            return Err(foreign(id, "byte observation has no exact catalog custody"));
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
            return Err(foreign(id, "byte observation has another static, operational or entry contract"));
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
            return Err(foreign(
                id,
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
        signature.termination = {
            self.published_premises(id, machine, signature.termination_premises.len())?;
            self.termination(machine)
        };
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

    pub(in crate::read) fn cache_memory_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Signature> {
        use language_core::sealed_intrinsics::CompilerPrimitive;
        if !matches!(
            self.typed.compiler_primitive_schema(target).map_err(|_| {
                foreign(id, "cache operation has no complete authenticated schema")
            })?,
            Some((CompilerPrimitive::CpuHint(_), _))
        ) {
            return Err(foreign(id, "cache operation has no exact catalog custody"));
        }
        self.served(id, target)?;
        let (machine, state) = self.declaration(id, target)?;
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(target),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, target);
        let read = self.pure_primitive_contract(id, machine, state);
        self.lifetime_owner = owner;
        self.elision = elision;
        read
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
        let Some((CompilerPrimitive::PackedInteger(primitive), _schema)) = self
            .typed
            .compiler_primitive_schema(target)
            .map_err(|_| foreign(id, "packed operation has no complete authenticated schema"))?
        else {
            return Err(foreign(id, "packed operation has no exact catalog custody"));
        };
        if immediates.len() != primitive.immediates() {
            return Err(foreign(id, "packed operation immediate count mismatch"));
        }
        self.served(id, target)?;
        let (machine, state) = self.declaration(id, target)?;
        let type_parameters = self.typed.machine_type_parameters(machine);
        if type_parameters.len() != immediates.len() {
            return Err(foreign(id, "packed operation header parameter mismatch"));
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
            || (matches!(
                primitive,
                language_core::sealed_intrinsics::PackedIntegerPrimitive::ShiftLanesU16x8
            ) && signature.parameters.len() == 2
                && signature.result.as_ref() == Some(&signature.parameters[0]))
            || (matches!(
                primitive,
                language_core::sealed_intrinsics::PackedIntegerPrimitive::MulAddBytesU8x16I8x16SaturatingToI16x8
                    | language_core::sealed_intrinsics::PackedIntegerPrimitive::MulAddBytesU8x32I8x32SaturatingToI16x16
            ) && signature.parameters.len() == 2)
            || (matches!(
                primitive,
                language_core::sealed_intrinsics::PackedIntegerPrimitive::BitSelectF32x4
            ) && signature.parameters.len() == 3
                && signature.parameters[1] == signature.parameters[2])
            || (matches!(
                primitive,
                language_core::sealed_intrinsics::PackedIntegerPrimitive::WidenMulAddU8x8ToU16x8
                    | language_core::sealed_intrinsics::PackedIntegerPrimitive::UdotAddU8x16ToU32x4
                    | language_core::sealed_intrinsics::PackedIntegerPrimitive::SdotAddI8x16ToI32x4
                    | language_core::sealed_intrinsics::PackedIntegerPrimitive::SdotAddI8x32ToI32x8
            ) && signature.parameters.len() == 3
                && signature.parameters[0] == signature.parameters[1]
                && signature.result.as_ref() == Some(&signature.parameters[2]))
            || (matches!(
                primitive,
                language_core::sealed_intrinsics::PackedIntegerPrimitive::UsdotAddU8I8x16ToI32x4
                    | language_core::sealed_intrinsics::PackedIntegerPrimitive::UsdotAddU8I8x32ToI32x8
                    | language_core::sealed_intrinsics::PackedIntegerPrimitive::UsdotAddU8I8x64ToI32x16
            )
                && signature.parameters.len() == 3
                && signature.result.as_ref() == Some(&signature.parameters[2]))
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
            return Err(foreign(
                id,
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
        let Some((CompilerPrimitive::PackedInteger(primitive), _)) =
            self.typed.compiler_primitive_schema(target).map_err(|_| {
                foreign(
                    caller,
                    "packed operation has no complete authenticated schema",
                )
            })?
        else {
            return Err(foreign(
                caller,
                "packed operation has no exact catalog custody",
            ));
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
            let Some((CompilerPrimitive::PackedInteger(primitive), _)) = program
                .typed
                .compiler_primitive_schema(target)
                .map_err(|_| {
                    foreign(id, "packed operation has no complete authenticated schema")
                })?
            else {
                return Err(foreign(id, "packed operation has no exact catalog custody"));
            };
            program.served(id, target)?;
            let (machine, state) = program.declaration(id, target)?;
            let type_parameters = program.typed.machine_type_parameters(machine);
            if type_parameters.len() != primitive.immediates() {
                return Err(foreign(id, "packed operation header parameter mismatch"));
            }
            let mut rigid = Vec::with_capacity(type_parameters.len());
            for parameter in &type_parameters {
                if parameter.bounds != crate::source_state::data::DataProperties::default() {
                    return Err(foreign(id, "packed operation parameter has bounds"));
                }
                let (TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference }) = parameter.kind
                else {
                    return Err(foreign(id, "packed operation parameter must be a constant"));
                };
                let scalar_type = program.scalar_type(id, type_reference)?;
                let semantic_vocabulary::ScalarType::Integer(int_type) = scalar_type else {
                    return Err(foreign(
                        id,
                        "packed operation constant parameter must be an integer",
                    ));
                };
                if int_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
                    || int_type.bits() != Some(64)
                    || int_type.is_address()
                {
                    return Err(foreign(
                        id,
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
            signature.termination = {
                program.published_premises(id, machine, signature.termination_premises.len())?;
                program.termination(machine)
            };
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
                || (matches!(
                    primitive,
                    language_core::sealed_intrinsics::PackedIntegerPrimitive::ShiftLanesU16x8
                ) && inputs == 2
                    && signature.result.as_ref() == Some(&signature.parameters[0]))
                || (matches!(
                    primitive,
                    language_core::sealed_intrinsics::PackedIntegerPrimitive::MulAddBytesU8x16I8x16SaturatingToI16x8
                        | language_core::sealed_intrinsics::PackedIntegerPrimitive::MulAddBytesU8x32I8x32SaturatingToI16x16
                ) && inputs == 2)
                || (matches!(
                    primitive,
                    language_core::sealed_intrinsics::PackedIntegerPrimitive::BitSelectF32x4
                ) && inputs == 3
                    && signature.parameters[1] == signature.parameters[2])
                || (matches!(
                    primitive,
                    language_core::sealed_intrinsics::PackedIntegerPrimitive::WidenMulAddU8x8ToU16x8
                        | language_core::sealed_intrinsics::PackedIntegerPrimitive::UdotAddU8x16ToU32x4
                        | language_core::sealed_intrinsics::PackedIntegerPrimitive::SdotAddI8x16ToI32x4
                        | language_core::sealed_intrinsics::PackedIntegerPrimitive::SdotAddI8x32ToI32x8
                ) && inputs == 3
                    && signature.parameters[0] == signature.parameters[1]
                    && signature.result.as_ref() == Some(&signature.parameters[2]))
                || (matches!(
                    primitive,
                    language_core::sealed_intrinsics::PackedIntegerPrimitive::UsdotAddU8I8x16ToI32x4
                        | language_core::sealed_intrinsics::PackedIntegerPrimitive::UsdotAddU8I8x32ToI32x8
                    | language_core::sealed_intrinsics::PackedIntegerPrimitive::UsdotAddU8I8x64ToI32x16
                )
                    && inputs == 3
                    && signature.result.as_ref() == Some(&signature.parameters[2]))
                || signature.parameters[..inputs]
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
                return Err(foreign(
                    id,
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
        self.record_requirement_machine(id);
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
            return Err(foreign(
                id,
                "numeric primitive has no exact catalog custody",
            ));
        }
        let requirement =
            crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(
                self.typed, target,
            )
            .ok_or_else(|| foreign(id, "numeric primitive has no complete declaration"))?;
        let meaning = self
            .typed
            .numeric_intrinsic_execution(target)
            .ok_or_else(|| foreign(id, "numeric primitive has no closed semantic meaning"))?;
        let ensures =
            terminal_semantics::numeric_primitives::ensures(meaning).map_err(unavailable)?;
        let parameters = requirement
            .parameters
            .iter()
            .map(|formal| {
                let (value_type, erased, borrowed) = self.formal(id, formal)?;
                if erased || borrowed.is_some() || formal.is_const || formal.is_mutable {
                    return Err(foreign(id, "numeric primitive has a noncanonical formal"));
                }
                Ok(value_type)
            })
            .collect::<Checked<Vec<_>>>()?;
        let result = self.result_type(id, requirement.return_type)?;
        let expected = meaning
            .signature()
            .ok_or_else(|| foreign(id, "numeric primitive has no scalar signature"))?;
        let expected_operand = semantic_vocabulary::ScalarType::from_numeric_type(expected.operand)
            .ok_or_else(|| foreign(id, "numeric primitive has no scalar operand"))?;
        let expected_result = terminal_semantics::numeric_primitives::result_scalar_type(meaning)
            .map_err(unavailable)?;
        let expected_policy =
            terminal_semantics::numeric_primitives::result_policy(meaning).map_err(unavailable)?;
        let result_matches = match (result, expected_policy) {
            (Some(ValueType::Scalar(actual_scalar, actual_qual)), None) => {
                actual_scalar == expected_result && actual_qual == Qualification::NONE
            }
            (Some(ValueType::Scalar(actual_scalar, actual_qual)), Some(domain))
                if actual_scalar == expected_result =>
            {
                let expected_legacy = crate::body::Policy::of_domain(domain).ok_or_else(|| {
                    unavailable("numeric primitive has an unsupported result policy")
                })?;
                if actual_qual == Qualification::of_policy(expected_legacy) {
                    true
                } else if actual_qual.policy.is_none() {
                    let mut members = actual_qual.domains.members();
                    match (members.next(), members.next()) {
                        (Some(instance), None) => self.core_policy_domain(instance) == Some(domain),
                        _ => false,
                    }
                } else {
                    false
                }
            }
            _ => false,
        };
        if parameters.len() != expected.operand_count
            || parameters
                .iter()
                .any(|parameter| *parameter != ValueType::plain(expected_operand))
            || !result_matches
        {
            return Err(foreign(
                id,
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
            termination_premises: Vec::new(),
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

    /// Locate and authenticate the unique toolchain-custody declaration for one
    /// core collection primitive in `source/library/core/collections/indexing.omg`.
    /// There is no declaration-free fallback: if the catalog is missing,
    /// altered, or forged, indexing and ranging refuse.
    pub(in crate::read) fn sealed_collection_declaration(
        &self,
        id: MachineId,
        primitive: language_core::sealed_intrinsics::CollectionPrimitive,
    ) -> Checked<SymbolHandle> {
        self.shared
            .sealed_collection_declaration(self.typed, self.purpose, primitive)
            .map_err(|detail| foreign(id, detail))
    }

    /// Read the exact `requires` and `ensures` contract clauses from the
    /// authenticated `core::indexing` declaration for `primitive` at the
    /// caller's actual collection, index, element, result, and extent types.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::read) fn read_collection_contract(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
        primitive: language_core::sealed_intrinsics::CollectionPrimitive,
        collection_type: ValueType,
        index_type: Option<semantic_vocabulary::ScalarType>,
        element_type: Option<ValueType>,
        result_type: Option<ValueType>,
        extent: Option<terminal_semantics::CollectionExtent>,
    ) -> Checked<crate::body::CollectionContract> {
        use language_core::ReferenceAccess;
        use language_core::sealed_intrinsics::{CollectionPrimitive, CompilerPrimitive};
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarTerm, ScalarType};
        use terminal_semantics::CollectionExtent;

        let Some((CompilerPrimitive::Collection(checked), _)) =
            self.typed.compiler_primitive_schema(target).map_err(|_| {
                foreign(
                    id,
                    "core indexing declaration has no complete authenticated schema",
                )
            })?
        else {
            return Err(foreign(
                id,
                "core indexing declaration has no exact catalog custody",
            ));
        };
        if checked != primitive {
            return Err(foreign(
                id,
                "core indexing declaration changed its primitive",
            ));
        }
        let (machine, state) = self.declaration(id, target)?;
        let formals = self.typed.state_parameters(state);
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64)
            .map_err(|_| foreign(id, "u64 count carrier"))?;
        let u64_scalar = ScalarType::Integer(u64_type);
        let extent = match extent {
            Some(CollectionExtent::Fixed(length)) => Some(
                ScalarTerm::integer(u64_type, IntegerValue::Unsigned(u128::from(length)))
                    .map_err(|_| foreign(id, "fixed array extent literal"))?,
            ),
            Some(CollectionExtent::Parameter { owner, value }) => {
                if owner != id {
                    return Err(foreign(
                        id,
                        "array extent parameter belongs to another machine",
                    ));
                }
                let scalar_type = self
                    .const_scope
                    .iter()
                    .find(|input| input.owner == owner && input.value == value)
                    .map(|input| input.scalar_type)
                    .unwrap_or(u64_scalar);
                Some(ScalarTerm::value(value, scalar_type))
            }
            Some(CollectionExtent::Application(application)) => {
                let scalar_type = self
                    .scalar_applications
                    .scalar_type(application)
                    .ok_or_else(|| foreign(id, "array extent application has no scalar type"))?;
                Some(ScalarTerm::Application {
                    application,
                    scalar_type,
                })
            }
            Some(CollectionExtent::StoredLength | CollectionExtent::LiveLength { .. }) | None => {
                None
            }
        };
        let collection_access = match primitive {
            CollectionPrimitive::Read
            | CollectionPrimitive::Borrow
            | CollectionPrimitive::Range
            | CollectionPrimitive::ArrayView
            | CollectionPrimitive::ReadArray
            | CollectionPrimitive::BorrowArray => ReferenceAccess::Shared,
            CollectionPrimitive::BorrowMut
            | CollectionPrimitive::Write
            | CollectionPrimitive::RangeMut
            | CollectionPrimitive::ArrayViewMut
            | CollectionPrimitive::BorrowArrayMut
            | CollectionPrimitive::WriteArray => ReferenceAccess::Mutable,
        };
        let mut slots = Vec::with_capacity(formals.len());
        for (position, formal) in formals.iter().enumerate() {
            let (value_type, borrowed) = match (position, primitive) {
                (0, _) => (collection_type, Some(collection_access)),
                (
                    1,
                    CollectionPrimitive::Read
                    | CollectionPrimitive::Borrow
                    | CollectionPrimitive::BorrowMut
                    | CollectionPrimitive::Write
                    | CollectionPrimitive::Range
                    | CollectionPrimitive::RangeMut,
                ) => (ValueType::plain(u64_scalar), None),
                (
                    1,
                    CollectionPrimitive::ReadArray
                    | CollectionPrimitive::BorrowArray
                    | CollectionPrimitive::BorrowArrayMut
                    | CollectionPrimitive::WriteArray,
                ) => {
                    let index = index_type.ok_or_else(|| {
                        foreign(id, "fixed-array indexing requires an index type")
                    })?;
                    (ValueType::plain(index), None)
                }
                (2, CollectionPrimitive::Range | CollectionPrimitive::RangeMut) => {
                    (ValueType::plain(u64_scalar), None)
                }
                (2, CollectionPrimitive::Write | CollectionPrimitive::WriteArray) => {
                    let element = element_type
                        .ok_or_else(|| foreign(id, "collection write requires an element type"))?;
                    (element, None)
                }
                _ => {
                    return Err(foreign(
                        id,
                        "core indexing declaration formal count differs from its primitive",
                    ));
                }
            };
            slots.push(Slot {
                symbol: formal.symbol,
                value_type,
                assignable: false,
                homed: false,
                erased: false,
                borrowed,
                borrowed_regions: crate::body::Regions::NONE,
            });
        }
        let values = crate::body::formal_values(
            slots
                .iter()
                .map(|slot| (slot.value_type, slot.erased, slot.borrowed.is_some())),
            result_type,
        );
        let mut bound_requires = Vec::new();
        let mut bound_ensures = Vec::new();
        for parameter in self.typed.machine_type_parameters(machine) {
            if matches!(
                parameter.kind,
                crate::source_state::data::TypeParameterKind::Const { .. }
            ) {
                let extent_term = extent.clone().ok_or_else(|| {
                    foreign(id, "fixed-array core operation lost its extent term")
                })?;
                // Represent non-literal `Extent` (const parameters and computed
                // applications) as `collection.length` (`Extent(PlaceId(1))`)
                // so caller `ValueId`s never collide with formal scalar
                // placeholders during `CollectionContractBindings` substitution.
                // Literal extents that fit the selector type narrow directly to
                // match Terminal Psi's exact bound carrier.
                let collection_root =
                    semantic_vocabulary::PlaceId::new(1).expect("collection root is nonzero");
                let symbolic_extent =
                    ScalarTerm::view_extent(collection_root, Vec::new(), u64_type);
                let requires_extent = match (&extent_term, index_type) {
                    (
                        ScalarTerm::Integer {
                            value: IntegerValue::Unsigned(raw),
                            ..
                        },
                        Some(ScalarType::Integer(index_int)),
                    ) if !index_int.is_address() => {
                        let narrowed = match index_int.sign() {
                            IntegerSign::Signed => {
                                i128::try_from(*raw).ok().map(IntegerValue::Signed)
                            }
                            IntegerSign::Unsigned => Some(IntegerValue::Unsigned(*raw)),
                        };
                        match narrowed.filter(|value| index_int.admits(*value)) {
                            Some(value) => ScalarTerm::integer(index_int, value)
                                .unwrap_or_else(|_| symbolic_extent.clone()),
                            None => symbolic_extent.clone(),
                        }
                    }
                    _ => symbolic_extent.clone(),
                };
                bound_requires.push((parameter.symbol, requires_extent));
                bound_ensures.push((parameter.symbol, symbolic_extent));
            }
        }
        let scalar_formals = slots
            .iter()
            .filter(|slot| {
                slot.value_type.declared().is_some() && !slot.erased && slot.borrowed.is_none()
            })
            .count();
        let result_value = ValueId::new(scalar_formals as u64 + 1)
            .ok_or_else(|| foreign(id, "collection contract result identity"))?;
        let required_scope = ClauseScope {
            slots: &slots,
            values: &values,
            bound: &bound_requires,
            owner: state.symbol,
            result: ResultTerm::Absent("result in an entry clause"),
            subject: None,
            formal_fields: true,
            logical: None,
        };
        let exit_scope = ClauseScope {
            slots: &slots,
            values: &values,
            bound: &bound_ensures,
            owner: state.symbol,
            result: match result_type {
                Some(ValueType::Scalar(scalar_type, qualification)) => {
                    ResultTerm::Named(result_value, scalar_type, qualification)
                }
                Some(value_type @ ValueType::Record(_, _, _)) => ResultTerm::Structural(
                    crate::read::contracts::formal_place(id, &slots, slots.len())?,
                    value_type,
                ),
                Some(ValueType::Rigid(_)) => ResultTerm::Unsupported("result of a rigid type"),
                None => ResultTerm::Absent("result of a Unit machine"),
            },
            subject: None,
            formal_fields: true,
            logical: None,
        };
        let contracts = span(
            |span| self.typed.signature_contracts.span(span),
            machine.contracts,
            id,
            "collection contract span",
        )?;
        let outer_calls = self.reading_clause_calls.replace(Vec::new());
        let outer_phase = std::mem::replace(&mut self.clause_at_completion, false);
        let outer_premises = std::mem::take(&mut self.enclosing_requires);
        let read: Checked<(Vec<Proposition>, Vec<Proposition>)> = (|| {
            let mut requires = Vec::new();
            let mut ensures = Vec::new();
            for contract in contracts {
                let facts = span(
                    |span| self.typed.proof_facts.span(span),
                    contract.facts,
                    id,
                    "collection contract fact span",
                )?;
                match contract.kind {
                    SignatureContractKind::Requires => {
                        for fact in facts {
                            if let Some((clause, _)) =
                                self.contract_clause(id, &required_scope, fact, true)?
                            {
                                requires.push(clause);
                            }
                        }
                    }
                    SignatureContractKind::Ensures => {
                        let prev = std::mem::replace(&mut self.clause_at_completion, true);
                        let res: Checked<()> = (|| {
                            for fact in facts {
                                if let Some((clause, _)) =
                                    self.contract_clause(id, &exit_scope, fact, false)?
                                {
                                    ensures.push(clause);
                                }
                            }
                            Ok(())
                        })();
                        self.clause_at_completion = prev;
                        res?;
                    }
                    SignatureContractKind::Crashes { .. }
                    | SignatureContractKind::EnsuresForResultCase { .. } => {}
                }
            }
            Ok((requires, ensures))
        })();
        self.enclosing_requires = outer_premises;
        self.clause_at_completion = outer_phase;
        let _ = std::mem::replace(&mut self.reading_clause_calls, outer_calls);
        let (requires, ensures) = read?;
        Ok(crate::body::CollectionContract {
            primitive,
            requires,
            ensures,
            extent,
        })
    }
}
