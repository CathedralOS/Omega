//! Resolve bodyless requirements by their declaration, retaining the service
//! which owns the call and its independently declared completion behavior.
#![deny(clippy::wildcard_enum_match_arm)]

use crate::source_state::static_applications::StaticMachineApplicationHandle;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use crate::publication::identity as foreign;
use crate::read::Program;
use crate::{Signature, declare::boundaries::BoundarySource};

impl Program<'_> {
    pub(in crate::read) fn names_boundary_carrier(
        &self,
        target: SymbolHandle,
        qualifier: SymbolHandle,
    ) -> bool {
        target.is_valid()
            && qualifier.is_valid()
            && (self
                .boundaries
                .rows
                .iter()
                .any(|(_, source)| source.source == target && source.owner == qualifier)
                || self.typed.trait_machine_signature(target).is_some_and(|(owner, _)| {
                    (owner.is_boundary && owner.symbol == qualifier)
                        || self
                            .typed
                            .trait_definition_by_symbol(qualifier)
                            .filter(|slot| slot.is_boundary && slot.type_parameters.is_empty())
                            .is_some_and(|slot| {
                                let slot_scope =
                                    crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(
                                        slot,
                                    );
                                slot_scope
                                    .declaring_scope(self.typed, owner.symbol)
                                    .is_some_and(|declaring| {
                                        self.typed
                                            .closed_requirement_application(target)
                                            .is_none_or(|_| {
                                                self.typed.requirement_application_matches_scope(
                                                    target, &declaring,
                                                )
                                            })
                                    })
                            })
                })
                || self.typed.machine_by_own_or_state_symbol(target).is_some_and(|machine| {
                    !machine.body_is_present
                        && matches!(
                            machine.supply_mode,
                            source_declarations::MachineSupplyMode::Boundary
                                | source_declarations::MachineSupplyMode::ExternalRealization { .. }
                        )
                        && machine.attached_data_symbol == qualifier
                }))
    }

    pub(in crate::read) fn boundary_application_is_empty(
        &self,
        context: MachineId,
        target: SymbolHandle,
        application: StaticMachineApplicationHandle,
    ) -> Checked<bool> {
        let (owner, declaration) =
            if let Some((owner, _)) = self.typed.trait_machine_signature(target) {
                if !owner.is_boundary {
                    return Ok(false);
                }
                (owner.symbol, target)
            } else if let Some(machine) = self.typed.machine_by_own_or_state_symbol(target) {
                if machine.body_is_present
                    || !matches!(
                        machine.supply_mode,
                        source_declarations::MachineSupplyMode::Boundary
                            | source_declarations::MachineSupplyMode::TopLevelRequirement
                            | source_declarations::MachineSupplyMode::ExternalRealization { .. }
                    )
                {
                    return Ok(false);
                }
                let owner = if machine.attached_data_symbol.is_valid() {
                    machine.attached_data_symbol
                } else {
                    machine.symbol
                };
                (owner, machine.symbol)
            } else if let Some(operator) = self
                .typed
                .operator_definition_by_symbol(target)
                .filter(|operator| operator.is_boundary)
            {
                (operator.symbol, operator.symbol)
            } else {
                return Ok(false);
            };
        if !application.is_valid() {
            return Ok(true);
        }
        // A closed machine declaration already consumed its arguments in
        // preparation. Let the common generated-callee check verify that
        // this call names the matching template and application.
        if self.typed.machine_specialization(declaration).is_some() {
            return Ok(false);
        }
        let actual = self
            .typed
            .expression_table
            .static_machine_application(application);
        if !actual.arguments.is_empty()
            || !actual.selected_machine_arguments.is_empty()
            || !actual.input_selections.is_empty()
            || !actual.bindings.is_empty()
            || !actual.lifetime_bindings.is_empty()
            || actual.conformance_selection.is_some()
            || actual.callable_contract_source.is_valid()
            || (actual.registration_operation.is_valid()
                && actual.registration_operation != target
                && actual.registration_operation != owner
                && actual.registration_operation != declaration)
        {
            let identity = |symbol| {
                (
                    symbol,
                    self.typed
                        .symbols
                        .symbols()
                        .nodes()
                        .is_valid(symbol)
                        .then(|| self.typed.symbols.display_path(symbol, "::")),
                )
            };
            let caller = self.symbols.get(context).copied().map(identity);
            let closed = self
                .typed
                .closed_requirement_application(target)
                .map(|closed| (closed.template, closed.application));
            return Err(foreign(
                context,
                format!(
                    "boundary call has an unspent or mismatched static application; \
                     caller {context:?} {caller:?}; target {:?}; owner {:?}; declaration {:?}; \
                     application {application:?}; registration {:?}; \
                     arguments {}; selected arguments {}; inputs {}; bindings {}; lifetimes {}; \
                     conformance operand {:?}; contract source {:?}; binding declaration {:?}; \
                     lifetime declaration {:?}; lexical owner {:?}; closed requirement {closed:?}",
                    identity(target),
                    identity(owner),
                    identity(declaration),
                    identity(actual.registration_operation),
                    actual.arguments.len(),
                    actual.selected_machine_arguments.len(),
                    actual.input_selections.len(),
                    actual.bindings.len(),
                    actual.lifetime_bindings.len(),
                    actual
                        .conformance_selection
                        .as_ref()
                        .map(|selection| selection.operand_ordinal),
                    actual.callable_contract_source,
                    identity(actual.binding_declaration),
                    identity(actual.lifetime_binding_declaration),
                    identity(actual.lexical_owner),
                ),
            ));
        }
        Ok(true)
    }

    pub(in crate::read) fn read_slot_boundary_declaration(
        &mut self,
        context: MachineId,
        slot: Option<SymbolHandle>,
        target: SymbolHandle,
    ) -> Checked<Option<(BoundaryMachineId, Signature)>> {
        let Some(slot_symbol) = slot.filter(|symbol| symbol.is_valid()) else {
            return self.read_boundary_declaration(context, target);
        };
        let typed = self.typed;
        let Some((declaring_owner, declared)) = typed.trait_machine_signature(target) else {
            return self.read_boundary_declaration(context, target);
        };
        if declaring_owner.is_boundary {
            return self.read_boundary_declaration(context, target);
        }
        let Some(slot_decl) = typed
            .trait_definition_by_symbol(slot_symbol)
            .filter(|declaration| declaration.is_boundary)
        else {
            return Ok(None);
        };
        if !slot_decl.type_parameters.is_empty() || !slot_decl.lifetime_parameters.is_empty() {
            return Err(crate::read::unavailable(
                context,
                "boundary slot call needs its complete closed boundary trait application",
            ));
        }
        if let Some((id, source)) = self
            .boundaries
            .rows
            .iter()
            .find(|(_, source)| source.source == target && source.owner == slot_decl.symbol)
        {
            return Ok(Some((id, source.signature.clone())));
        }
        let has_closed_application = typed.closed_requirement_application(target).is_some();
        if (!declaring_owner.lifetime_parameters.is_empty()
            || !declaring_owner.type_parameters.is_empty())
            && !has_closed_application
        {
            return Err(crate::read::unavailable(
                context,
                "boundary slot call needs its complete declaring trait application",
            ));
        }
        let slot_scope =
            crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(slot_decl);
        let declaring_scope = slot_scope
            .declaring_scope(typed, declaring_owner.symbol)
            .ok_or_else(|| {
                foreign(
                    context,
                    "boundary slot does not inherit the called requirement's declaring trait",
                )
            })?;
        if has_closed_application
            && !typed.requirement_application_matches_scope(target, &declaring_scope)
        {
            return Err(foreign(
                context,
                "boundary slot call selects another inherited parent application",
            ));
        }
        let owning_service = self.declared_service(context, slot_decl)?;
        self.require_closed_callable(context, declared, "boundary requirement")?;
        let envelope = self.signature_envelope(context, declared)?;
        let base_callable =
            typed.trait_requirement_callable_identity_text(declaring_owner, declared);
        let callable = format!(
            "{}::{base_callable}",
            typed.trait_declaration_path(slot_decl)
        );
        let declaration = crate::declare::boundary_source(
            self.typed,
            target,
            slot_decl.symbol,
            declared.symbol,
            declared,
            callable,
        )
        .map_err(|reason| foreign(context, reason))?;
        let completion = crate::source_state::boundary_completions::boundary_requirement_completion(
            self.typed, target,
        );
        let (signature, names) = self.boundary_signature(context, declared)?;
        self.admitted_declarations.include(slot_decl.symbol);
        self.admitted_declarations.include(target);
        let id = self.boundaries.rows.push(BoundarySource {
            source: target,
            kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
            owner: slot_decl.symbol,
            signature: signature.clone(),
            envelope,
            completion,
            owning_service: Some(owning_service),
            declaration,
            accessor: None,
            names,
        });
        Ok(Some((id, signature)))
    }

    pub(in crate::read) fn read_boundary_declaration(
        &mut self,
        context: MachineId,
        target: SymbolHandle,
    ) -> Checked<Option<(BoundaryMachineId, Signature)>> {
        let typed = self.typed;
        // The mathematical signature states a claim as an assumed law that
        // its citations name, as they name a proved one.
        if self.mathematical && self.is_admission_claim(target) {
            return Ok(None);
        }
        let target = typed
            .machine_by_own_or_state_symbol(target)
            .filter(|machine| {
                !machine.body_is_present
                    && matches!(
                        machine.supply_mode,
                        source_declarations::MachineSupplyMode::Boundary
                            | source_declarations::MachineSupplyMode::TopLevelRequirement
                            | source_declarations::MachineSupplyMode::AdmissionClaim
                            | source_declarations::MachineSupplyMode::ExternalRealization { .. }
                            | source_declarations::MachineSupplyMode::CompilerProvided
                    )
            })
            .map_or(target, |machine| machine.symbol);
        if let Some((id, source)) = self
            .boundaries
            .rows
            .iter()
            .find(|(_, source)| source.source == target)
        {
            return Ok(Some((id, source.signature.clone())));
        }
        let sealed_callable = typed.sealed_callable(target);
        let is_placement_lifecycle = sealed_callable.is_some_and(|intrinsic| {
            matches!(
                intrinsic,
                language_core::sealed_intrinsics::SealedIntrinsic::PlacementLifecycle {
                    content: language_core::sealed_intrinsics::PlacementContent::Resident
                        | language_core::sealed_intrinsics::PlacementContent::Run,
                    ..
                }
            ) && typed.access_borrow_factory(target).is_none()
        });
        if is_placement_lifecycle
            || sealed_callable.is_some_and(|intrinsic| {
                intrinsic == language_core::sealed_intrinsics::SealedIntrinsic::LayoutTargetFacts
                    || intrinsic.specializes_bodyless_header()
            })
        {
            let (_, declared) = typed
                .bodyless_machine_signature(target)
                .map_err(|reason| foreign(context, reason))?
                .ok_or_else(|| foreign(context, "compiler operation lost its core declaration"))?;
            let (signature, names) = self.boundary_signature(context, &declared)?;
            let envelope = self.signature_envelope(context, &declared)?;
            let binders = self.application_binders_for(context, target)?;
            self.closed_argument_requirements(context, target)?;
            if sealed_callable
                == Some(
                    language_core::sealed_intrinsics::SealedIntrinsic::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::Prepare,
                    ),
                )
                && let Some(crate::source_state::MachineInstantiation::Specialization(receipt)) =
                    typed
                        .machine_instantiation(target)
                        .map_err(|reason| foreign(context, reason))?
            {
                for binding in typed
                    .expression_table
                    .static_machine_application_bindings(receipt.binding_application)
                {
                    if let crate::source_state::static_applications::StaticMachineBindingValue::Machine(
                        selected,
                    ) = &binding.value
                        && let Some(body) = typed.machine_by_own_or_state_symbol(selected.symbol)
                    {
                        let worker_id = self.machine(body.symbol)?;
                        self.retain_prepared_activation_body(worker_id);
                    }
                }
            }
            let declaration = crate::declare::intrinsic_boundary_source(typed, target, &binders)
                .map_err(|reason| foreign(context, reason))?;
            let id = self.boundaries.rows.push(BoundarySource {
                source: target,
                kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
                owner: target,
                signature: signature.clone(),
                envelope,
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                owning_service: None,
                declaration,
                accessor: None,
                names,
            });
            self.admitted_declarations.include(target);
            if is_placement_lifecycle {
                self.record_access_lifecycle(context, id, target, &signature)?;
            }
            self.validate_run_custody_placement(context, id, target)?;
            return Ok(Some((id, signature)));
        }
        let sealed_intrinsic = typed.symbols.sealed_intrinsic(target);
        if sealed_intrinsic
            == Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement)
        {
            let signature = self.numeric_primitive_signature(context, target)?;
            let declaration = crate::declare::intrinsic_boundary_source(typed, target, &[])
                .map_err(|reason| foreign(context, reason))?;
            let intrinsic =
                crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(
                    typed, target,
                )
                .ok_or_else(|| {
                    foreign(context, "numeric primitive lost its source declaration")
                })?;
            let kind = match intrinsic.kind {
                crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirementKind::Operator => semantic_vocabulary::BoundaryRequirementKind::Operator,
                crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirementKind::TopLevelRequirement => semantic_vocabulary::BoundaryRequirementKind::Machine,
            };
            let id = self.boundaries.rows.push(BoundarySource {
                source: target,
                kind,
                owner: target,
                signature: signature.clone(),
                envelope: crate::publication::reach::SourceEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    },
                },
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                owning_service: None,
                declaration,
                accessor: None,
                names: crate::MachineNames::default(),
            });
            self.admitted_declarations.include(target);
            return Ok(Some((id, signature)));
        }
        if let Some(language_core::sealed_intrinsics::SealedIntrinsic::HostedPrimitive(operation)) =
            sealed_intrinsic
        {
            let machine = self.required_machine(context, target, "hosted primitive")?;
            let (_, declared) = typed
                .bodyless_declaration(target)
                .map_err(|reason| foreign(context, reason))?
                .ok_or_else(|| {
                    foreign(context, "hosted primitive lost its bodyless declaration")
                })?;
            let mut requirements =
                typed
                    .machine_trait_conformances(machine)
                    .iter()
                    .filter_map(|edge| {
                        crate::source_state::machine::resolve_satisfied_declaration(
                            typed, machine, edge,
                        )
                    });
            let requirement = requirements
                .next()
                .ok_or_else(|| foreign(context, "hosted primitive has no exact requirement"))?
                .symbol();
            if requirements.next().is_some() || typed.trait_machine_signature(requirement).is_none_or(|(owner, required)| typed.symbols.sealed_member_intrinsic(owner.symbol, required.name.as_str()) != Some(language_core::sealed_intrinsics::SealedIntrinsic::HostedRequirement(operation))) {
                return Err(foreign(context, "hosted primitive has no unique canonical requirement"));
            }
            let (canonical, signature) = self
                .read_boundary_declaration(context, requirement)?
                .ok_or_else(|| {
                    foreign(context, "hosted primitive requirement has no declaration")
                })?;
            let (actual, _) = self.declared_requirement_signature(context, &declared, &[])?;
            if actual != signature {
                return Err(foreign(
                    context,
                    "hosted primitive contract differs from its canonical requirement",
                ));
            }
            let declaration = crate::declare::intrinsic_boundary_source(typed, target, &[])
                .map_err(|reason| foreign(context, reason))?;
            let canonical_row = self.boundaries.row(canonical).ok_or_else(|| {
                foreign(context, "hosted primitive requirement lost its boundary")
            })?;
            let source = BoundarySource {
                source: target,
                owner: target,
                signature: canonical_row.signature.clone(),
                envelope: canonical_row.envelope.clone(),
                completion: canonical_row.completion,
                owning_service: None,
                declaration,
                kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
                accessor: canonical_row.accessor.clone(),
                names: canonical_row.names.clone(),
            };
            self.admitted_declarations.include(target);
            let id = self.boundaries.rows.push(source);
            return Ok(Some((id, signature)));
        }
        if let Some(operator) = typed
            .operator_definition_by_symbol(target)
            .filter(|operator| operator.is_boundary)
        {
            let name = typed
                .operator_path_members(operator.name)
                .last()
                .cloned()
                .unwrap_or_default();
            let declared = crate::source_state::signature::StateSignature {
                symbol: operator.symbol,
                name,
                spelling: operator.spelling,
                lifetime_parameters: operator.lifetime_parameters.clone(),
                type_parameters: operator.type_parameters,
                parameters: operator.parameters,
                return_type: operator.return_type,
                contracts: operator.contracts,
                ..Default::default()
            };
            self.require_closed_callable(context, &declared, "boundary operator")?;
            let (signature, names) = self.boundary_signature(context, &declared)?;
            let envelope = self.signature_envelope(context, &declared)?;
            let declaration = crate::declare::boundary_operator_source(typed, operator)
                .map_err(|reason| foreign(context, reason))?;
            self.admitted_declarations.include(target);
            let id = self.boundaries.rows.push(BoundarySource {
                source: target,
                kind: semantic_vocabulary::BoundaryRequirementKind::Operator,
                owner: target,
                signature: signature.clone(),
                envelope,
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                owning_service: None,
                declaration,
                accessor: None,
                names,
            });
            return Ok(Some((id, signature)));
        }
        if let Some(machine) = typed.machine_by_symbol(target).filter(|machine| {
            !machine.body_is_present
                && matches!(
                    machine.supply_mode,
                    source_declarations::MachineSupplyMode::TopLevelRequirement
                        | source_declarations::MachineSupplyMode::AdmissionClaim
                )
        }) {
            let Some([state]) = typed.machine_states(machine).as_array() else {
                return Err(foreign(
                    context,
                    "standalone boundary requirement has no exact entry",
                ));
            };
            let (_, declared) = typed
                .bodyless_machine_signature(target)
                .map_err(|reason| foreign(context, reason))?
                .ok_or_else(|| {
                    foreign(
                        context,
                        "standalone boundary requirement lost its signature",
                    )
                })?;
            self.require_closed_callable(context, &declared, "boundary requirement")?;
            let (signature, names) = self.boundary_signature(context, &declared)?;
            let envelope = self.signature_envelope(context, &declared)?;
            let callable = typed
                .machine_callable_identity_text(machine)
                .ok_or_else(|| {
                    foreign(
                        context,
                        "standalone boundary requirement has no callable identity",
                    )
                })?;
            let declaration = crate::declare::boundary_source(
                typed,
                target,
                target,
                state.symbol,
                &declared,
                callable,
            )
            .map_err(|reason| foreign(context, reason))?;
            let completion =
                crate::source_state::boundary_completions::boundary_requirement_completion(
                    typed, target,
                );
            self.admitted_declarations.include(target);
            let id = self.boundaries.rows.push(BoundarySource {
                source: target,
                kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
                owner: target,
                signature: signature.clone(),
                envelope,
                completion,
                owning_service: None,
                declaration,
                accessor: None,
                names,
            });
            return Ok(Some((id, signature)));
        }
        let Some((owner, declared)) = typed.trait_machine_signature(target) else {
            return self.read_native_boundary_declaration(context, target);
        };
        if !owner.is_boundary {
            return Ok(None);
        }
        let closed_application = typed.closed_requirement_application(target);
        if (!owner.lifetime_parameters.is_empty() || !owner.type_parameters.is_empty())
            && closed_application.is_none()
        {
            return Err(crate::read::unavailable(
                context,
                "boundary call needs its complete declaring trait application",
            ));
        }
        let owning_service = if let Some(closed) = closed_application {
            let scope = closed
                .trait_scope
                .scope(typed)
                .ok_or_else(|| foreign(context, "boundary requirement lost its applied service"))?;
            self.service(context, scope)?
        } else {
            self.declared_service(context, owner)?
        };
        self.require_closed_callable(context, declared, "boundary requirement")?;
        let envelope = self.signature_envelope(context, declared)?;
        let declaration = crate::declare::boundary_source(
            self.typed,
            target,
            owner.symbol,
            declared.symbol,
            declared,
            self.typed
                .trait_requirement_callable_identity_text(owner, declared),
        )
        .map_err(|reason| foreign(context, reason))?;
        let completion = crate::source_state::boundary_completions::boundary_requirement_completion(
            self.typed, target,
        );
        let (signature, names) = self.boundary_signature(context, declared)?;
        let has_native_callbacks = !declared.native_callback_parameters.is_empty();
        // The boundary and service retain their declaring owner below. A read
        // of this member does not select its siblings' source contract clauses.
        self.admitted_declarations.include(target);
        let id = self.boundaries.rows.push(BoundarySource {
            source: target,
            kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
            owner: owner.symbol,
            signature: signature.clone(),
            envelope,
            completion,
            owning_service: Some(owning_service),
            declaration,
            accessor: None,
            names,
        });
        if has_native_callbacks {
            self.record_native_callback_boundary(context, id, target)?;
        }
        Ok(Some((id, signature)))
    }

    fn validate_run_custody_placement(
        &mut self,
        context: MachineId,
        boundary: BoundaryMachineId,
        target: SymbolHandle,
    ) -> Checked<()> {
        use crate::body::{Qualification, ValueType};
        use crate::source_state::domain::{AccessPlanJudgment, ProofFact};
        use crate::source_state::static_applications::StaticMachineBindingValue;
        use access_vocabulary::{AccessExposure, ObservationDemand};
        use language_core::sealed_intrinsics::{
            ByteRunOperation, CompilerPrimitive, RunSliceOperation, SealedIntrinsic,
        };
        use semantic_vocabulary::{IntegerSign, ScalarType};

        let Some(SealedIntrinsic::CompilerPrimitive(primitive)) =
            self.typed.sealed_callable(target)
        else {
            return Ok(());
        };
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only RunSlice, ZeroedRun, and ByteRun carry run-custody P/T type
        // arguments; all other compiler primitives are unaffected here.
        let has_t = match primitive {
            CompilerPrimitive::RunSlice(_)
            | CompilerPrimitive::ZeroedRun
            | CompilerPrimitive::ByteRun(ByteRunOperation::RetirePlainRun) => true,
            CompilerPrimitive::ByteRun(
                ByteRunOperation::InitializeZeroedBytes | ByteRunOperation::RetireByteRun,
            ) => false,
            _ => return Ok(()),
        };
        let defect = |reason| foreign(context, reason);
        let source = crate::SourceOrigin::of(
            self.typed
                .symbols
                .symbol_source_span(target)
                .unwrap_or_default(),
        );
        let instantiation = self
            .typed
            .machine_instantiation(target)
            .map_err(defect)?
            .ok_or_else(|| defect("run custody boundary lost its specialization receipt"))?;
        let template_symbol = instantiation.template();
        let template_machine = self
            .typed
            .machine(template_symbol)
            .ok_or_else(|| defect("run custody boundary lost its template declaration"))?;
        let type_params = self.typed.machine_type_parameters(template_machine);
        let bindings = self
            .typed
            .expression_table
            .static_machine_application_bindings(instantiation.binding_application());
        let bound_type =
            |param: SymbolHandle| -> Option<crate::source_state::types::TypeReferenceHandle> {
                bindings.iter().find_map(|binding| {
                    if let StaticMachineBindingValue::Type(reference) = binding.value
                        && binding.parameter == param
                    {
                        Some(reference)
                    } else {
                        None
                    }
                })
            };

        let (p_ref, t_ref_opt) = if has_t {
            let Some([p_param, t_param]) = type_params.as_array() else {
                return Err(defect("run custody lost its P and T binders"));
            };
            let (Some(p_ref), Some(t_ref)) =
                (bound_type(p_param.symbol), bound_type(t_param.symbol))
            else {
                return Err(defect("run custody needs concrete P and T arguments"));
            };
            (p_ref, Some(t_ref))
        } else {
            let Some([p_param]) = type_params.as_array() else {
                return Err(defect("byte run custody lost its P binder"));
            };
            let Some(p_ref) = bound_type(p_param.symbol) else {
                return Err(defect("byte run custody needs a concrete P argument"));
            };
            (p_ref, None)
        };

        let p_value = self.value_type(context, p_ref)?;
        if matches!(p_value, ValueType::Rigid(_)) {
            return Err(crate::read::refuse_at(
                context,
                crate::Unserved::Call("run custody placement needs a closed placement index"),
            ));
        }
        let p_qual = p_value.qualification();
        if p_qual.domains.is_empty() {
            return Err(crate::reject(
                context,
                source,
                format!(
                    "storage placement index `{}` must name a domain-qualified type",
                    self.typed.display_type_reference_with_constraints(p_ref)
                ),
            ));
        }

        if let Some(t_ref) = t_ref_opt {
            let t_value = self.value_type(context, t_ref)?;
            if matches!(t_value, ValueType::Rigid(_)) {
                return Err(crate::read::refuse_at(
                    context,
                    crate::Unserved::Call("run custody needs a closed element type"),
                ));
            }
            if p_value
                .qualified(Qualification::NONE)
                .map(ValueType::erased)
                != t_value
                    .qualified(Qualification::NONE)
                    .map(ValueType::erased)
            {
                return Err(crate::reject(
                    context,
                    source,
                    format!(
                        "storage placement index `{}` does not qualify element type `{}`",
                        self.typed.display_type_reference_with_constraints(p_ref),
                        self.typed.display_type_reference_with_constraints(t_ref),
                    ),
                ));
            }
            if !t_value
                .qualification()
                .domains
                .is_subset_of(&p_qual.domains)
            {
                return Err(crate::reject(
                    context,
                    source,
                    format!(
                        "storage placement index `{}` must retain every domain of `{}`",
                        self.typed.display_type_reference_with_constraints(p_ref),
                        self.typed.display_type_reference_with_constraints(t_ref),
                    ),
                ));
            }
            if matches!(primitive, CompilerPrimitive::ZeroedRun) {
                let ValueType::Record(element_id, t_qual, _) = t_value else {
                    return Err(crate::reject(
                        context,
                        source,
                        "Run::initialize_zeroed requires a structural record, array, or sum element type",
                    ));
                };
                if !t_qual.domains.is_empty() {
                    return Err(crate::reject(
                        context,
                        source,
                        "Run::initialize_zeroed cannot fabricate domain membership on element type",
                    ));
                }
                if self.typed.stored_value_multiplicity(t_ref)
                    == language_core::Multiplicity::Linear
                    || self.record_requires_explicit_disposal(
                        context,
                        element_id,
                        &mut Vec::new(),
                    )?
                {
                    return Err(crate::reject(
                        context,
                        source,
                        "Run::initialize_zeroed requires a plain non-linear element type without cleanup",
                    ));
                }
                let data = self.data_type(context, element_id)?;
                if data.has_erased_lifetimes || !data.requires.is_empty() {
                    return Err(crate::reject(
                        context,
                        source,
                        "Run::initialize_zeroed requires an unrestricted element type without erased lifetimes or requires clauses",
                    ));
                }
                self.boundaries.set_zeroed_run_element(boundary, element_id);
            }
            if matches!(
                primitive,
                CompilerPrimitive::ByteRun(ByteRunOperation::RetirePlainRun)
            ) {
                if self.typed.stored_value_multiplicity(t_ref)
                    == language_core::Multiplicity::Linear
                {
                    return Err(crate::reject(
                        context,
                        source,
                        "Run::retire_plain cannot retire a linear element type without extraction",
                    ));
                }
                if let ValueType::Record(element_id, _, _) = t_value
                    && self.record_requires_explicit_disposal(
                        context,
                        element_id,
                        &mut Vec::new(),
                    )?
                {
                    return Err(crate::reject(
                        context,
                        source,
                        "Run::retire_plain cannot retire a linear or cleanup-bearing element type without extraction",
                    ));
                }
            }
        } else {
            let is_u8 = matches!(
                p_value.qualified(Qualification::NONE).map(ValueType::erased),
                Some(ValueType::Scalar(ScalarType::Integer(int), _))
                    if int.sign() == IntegerSign::Unsigned && int.bits() == Some(8)
            );
            if !is_u8 {
                return Err(crate::reject(
                    context,
                    source,
                    format!(
                        "byte run custody requires placement index `{}` to qualify `u8`",
                        self.typed.display_type_reference_with_constraints(p_ref),
                    ),
                ));
            }
        }

        let requires_write = matches!(
            primitive,
            CompilerPrimitive::RunSlice(RunSliceOperation::Mutable) | CompilerPrimitive::ZeroedRun
        );
        let rejects_value_predicate = matches!(
            primitive,
            CompilerPrimitive::RunSlice(RunSliceOperation::Mutable)
                | CompilerPrimitive::ByteRun(ByteRunOperation::InitializeZeroedBytes)
                | CompilerPrimitive::ZeroedRun
        );

        for domain in p_qual.domains.members() {
            let definition = self.domain_theory(context, domain)?.clone();
            if rejects_value_predicate {
                let facts = self.typed.proof_facts.span_or_empty(definition.facts);
                let has_predicate = facts.iter().any(|fact| {
                    !matches!(fact, ProofFact::Expression(_))
                        || self
                            .typed
                            .proof_facts
                            .span_or_empty(definition.facts)
                            .iter()
                            .any(|row| match row {
                                ProofFact::Expression(expr) => !matches!(
                                    self.typed.expression_table.expression(*expr),
                                    crate::source_state::expression::ExpressionNode::Boolean(true)
                                ),
                                ProofFact::Membership(_) | ProofFact::Proposition(_) => true,
                            })
                });
                if has_predicate {
                    return Err(crate::reject(
                        context,
                        source,
                        "mutable or zeroed run custody cannot target a predicate-restricted domain",
                    ));
                }
            }
            if let Some(policy) = &definition.access_policy {
                let AccessPlanJudgment::Checked(checked) = &policy.plan else {
                    return Err(crate::reject(
                        context,
                        source,
                        "run custody access policy has not produced a checked placement plan",
                    ));
                };
                if matches!(
                    primitive,
                    CompilerPrimitive::RunSlice(_) | CompilerPrimitive::ZeroedRun
                ) {
                    if checked.normalized.reach.services().len() != 0
                        || !checked.normalized.readers.is_empty()
                        || !checked.normalized.writers.is_empty()
                    {
                        return Err(crate::reject(
                            context,
                            source,
                            "Run custody requires ordinary native Stable RAM placement without custom reach or caller restrictions",
                        ));
                    }
                    let governed_count = checked
                        .normalized
                        .schema
                        .governed_fields()
                        .map_or(0, |fields| fields.len());
                    if governed_count > 0 && checked.normalized.observations.len() != governed_count
                    {
                        return Err(crate::reject(
                            context,
                            source,
                            "Run custody requires every field to allow ordinary native Stable RAM access",
                        ));
                    }
                    for (_, observation) in &checked.normalized.observations {
                        let Some((demand, exposure)) = observation else {
                            return Err(crate::reject(
                                context,
                                source,
                                "Run custody cannot view a placement with inaccessible fields",
                            ));
                        };
                        if *exposure != AccessExposure::Exported {
                            return Err(crate::reject(
                                context,
                                source,
                                "Run custody cannot expose binding-private fields",
                            ));
                        }
                        match demand {
                            ObservationDemand::Stable { read, write, .. } => {
                                if !*read || (requires_write && !*write) {
                                    return Err(crate::reject(
                                        context,
                                        source,
                                        "Run custody placement lacks required Stable read/write capability",
                                    ));
                                }
                            }
                            ObservationDemand::External { .. } | ObservationDemand::Atomic(_) => {
                                return Err(crate::reject(
                                    context,
                                    source,
                                    "Run custody requires Stable RAM placement, not external or atomic storage",
                                ));
                            }
                        }
                    }
                } else if matches!(
                    primitive,
                    CompilerPrimitive::ByteRun(ByteRunOperation::InitializeZeroedBytes)
                        | CompilerPrimitive::ZeroedRun
                ) && checked.normalized.reach.services().len() != 0
                {
                    return Err(crate::reject(
                        context,
                        source,
                        "zeroed run initialization requires ordinary native RAM placement",
                    ));
                }
            }
        }
        Ok(())
    }

    fn record_requires_explicit_disposal(
        &mut self,
        context: MachineId,
        record_id: semantic_vocabulary::StructuralTypeId,
        active: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    ) -> Checked<bool> {
        use crate::body::{StorageShape, ValueType};

        if active.contains(&record_id) {
            return Ok(false);
        }
        let (is_linear_or_cleanup, children) = {
            let data = self.data_type(context, record_id)?;
            let immediate = data.multiplicity == terminal_psi::StructuralMultiplicity::Linear
                || data.cleanup.is_some()
                || matches!(
                    data.shape,
                    StorageShape::TypeParameter(_)
                        | StorageShape::Opaque
                        | StorageShape::BorrowingOpaque { .. }
                );
            let mut children = Vec::new();
            match &data.shape {
                StorageShape::Record(fields) => {
                    for field in fields {
                        if let ValueType::Record(child, _, _) = field.value_type {
                            children.push(child);
                        }
                    }
                }
                StorageShape::Sum(cases) => {
                    for case in cases {
                        for field in &case.fields {
                            if let ValueType::Record(child, _, _) = field.value_type {
                                children.push(child);
                            }
                        }
                    }
                }
                StorageShape::FixedArray { element, .. } => {
                    children.push(*element);
                }
                StorageShape::Opaque
                | StorageShape::BorrowingOpaque { .. }
                | StorageShape::TypeParameter(_)
                | StorageShape::ByteSequence(_)
                | StorageShape::Reference { .. }
                | StorageShape::ElementView { .. }
                | StorageShape::AtomicCell(..)
                | StorageShape::PrimitiveScalar { .. } => {}
            }
            (immediate, children)
        };
        if is_linear_or_cleanup {
            return Ok(true);
        }
        active.push(record_id);
        for child in children {
            if self.record_requires_explicit_disposal(context, child, active)? {
                active.pop();
                return Ok(true);
            }
        }
        active.pop();
        Ok(false)
    }
}
