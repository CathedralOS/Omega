//! Resolve bodyless requirements by their declaration, retaining the service
//! which owns the call and its independently declared completion behavior.

use crate::source_state::static_applications::StaticMachineApplicationHandle;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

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
            return Err(crate::read::unavailable(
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
        if (!declaring_owner.lifetime_parameters.is_empty()
            || !declaring_owner.type_parameters.is_empty())
            && typed.closed_requirement_application(target).is_none()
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
                crate::read::unavailable(
                    context,
                    "boundary slot does not inherit the called requirement's declaring trait",
                )
            })?;
        if typed.closed_requirement_application(target).is_some()
            && !typed.requirement_application_matches_scope(target, &declaring_scope)
        {
            return Err(crate::read::unavailable(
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
        .map_err(|reason| crate::read::unavailable(context, reason))?;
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
        let is_placement_lifecycle = typed.sealed_callable(target).is_some_and(|intrinsic| {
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
            || typed.sealed_callable(target).is_some_and(|intrinsic| {
                intrinsic == language_core::sealed_intrinsics::SealedIntrinsic::LayoutTargetFacts
                    || intrinsic.specializes_bodyless_header()
            })
        {
            let (_, declared) = typed
                .bodyless_machine_signature(target)
                .map_err(|reason| crate::read::unavailable(context, reason))?
                .ok_or_else(|| {
                    crate::read::unavailable(
                        context,
                        "compiler operation lost its core declaration",
                    )
                })?;
            let (signature, names) = self.boundary_signature(context, &declared)?;
            let envelope = self.signature_envelope(context, &declared)?;
            let binders = self.application_binders_for(context, target)?;
            self.closed_callback_requirements(context, target)?;
            let declaration = crate::declare::intrinsic_boundary_source(typed, target, &binders)
                .map_err(|reason| crate::read::unavailable(context, reason))?;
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
            return Ok(Some((id, signature)));
        }
        if typed.symbols.sealed_intrinsic(target)
            == Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement)
        {
            let signature = self.numeric_primitive_signature(context, target)?;
            let declaration = crate::declare::intrinsic_boundary_source(typed, target, &[])
                .map_err(|reason| crate::read::unavailable(context, reason))?;
            let intrinsic =
                crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(
                    typed, target,
                )
                .ok_or_else(|| {
                    crate::read::unavailable(context, "numeric primitive lost its source declaration")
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
            typed.symbols.sealed_intrinsic(target)
        {
            let machine = self.required_machine(context, target, "hosted primitive")?;
            let (_, declared) = typed
                .bodyless_declaration(target)
                .map_err(|reason| crate::read::unavailable(context, reason))?
                .ok_or_else(|| {
                    crate::read::unavailable(
                        context,
                        "hosted primitive lost its bodyless declaration",
                    )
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
                .ok_or_else(|| {
                    crate::read::unavailable(context, "hosted primitive has no exact requirement")
                })?
                .symbol();
            if requirements.next().is_some() || typed.trait_machine_signature(requirement).is_none_or(|(owner, required)| typed.symbols.sealed_member_intrinsic(owner.symbol, required.name.as_str()) != Some(language_core::sealed_intrinsics::SealedIntrinsic::HostedRequirement(operation))) {
                return Err(crate::read::unavailable(context, "hosted primitive has no unique canonical requirement"));
            }
            let (canonical, signature) = self
                .read_boundary_declaration(context, requirement)?
                .ok_or_else(|| {
                    crate::read::unavailable(
                        context,
                        "hosted primitive requirement has no declaration",
                    )
                })?;
            let (actual, _) = self.declared_requirement_signature(context, &declared, &[])?;
            if actual != signature {
                return Err(crate::read::unavailable(
                    context,
                    "hosted primitive contract differs from its canonical requirement",
                ));
            }
            let mut source = self
                .boundaries
                .row(canonical)
                .ok_or_else(|| {
                    crate::read::unavailable(
                        context,
                        "hosted primitive requirement lost its boundary",
                    )
                })?
                .clone();
            source.source = target;
            source.owner = target;
            source.kind = semantic_vocabulary::BoundaryRequirementKind::Machine;
            source.owning_service = None;
            source.declaration = crate::declare::intrinsic_boundary_source(typed, target, &[])
                .map_err(|reason| crate::read::unavailable(context, reason))?;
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
                .map_err(|reason| crate::read::unavailable(context, reason))?;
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
                return Err(crate::read::unavailable(
                    context,
                    "standalone boundary requirement has no exact entry",
                ));
            };
            let (_, declared) = typed
                .bodyless_machine_signature(target)
                .map_err(|reason| crate::read::unavailable(context, reason))?
                .ok_or_else(|| {
                    crate::read::unavailable(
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
                    crate::read::unavailable(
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
            .map_err(|reason| crate::read::unavailable(context, reason))?;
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
        if (!owner.lifetime_parameters.is_empty() || !owner.type_parameters.is_empty())
            && typed.closed_requirement_application(target).is_none()
        {
            return Err(crate::read::unavailable(
                context,
                "boundary call needs its complete declaring trait application",
            ));
        }
        let owning_service = if let Some(closed) = typed.closed_requirement_application(target) {
            let scope = closed.trait_scope.scope(typed).ok_or_else(|| {
                crate::read::unavailable(context, "boundary requirement lost its applied service")
            })?;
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
        .map_err(|reason| crate::read::unavailable(context, reason))?;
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
}
