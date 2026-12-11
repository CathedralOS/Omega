//! Discover only demanded or selected native promises, retaining their exact
//! source owners. Binding intent is not a checked conformance or an invocation.
#![deny(clippy::wildcard_enum_match_arm)]

use crate::source_state::machine::Machine;
use crate::source_state::signature::StateSignature;
use crate::source_tables::ServiceReachRowTable;
use language_core::sealed_intrinsics::{FixedImageOperation, SealedIntrinsic, WasmOperation};
use semantic_vocabulary::ExternalBindingIdentity;
use semantic_vocabulary::MachineId;
use semantic_vocabulary::ServiceReachRowId;
use source_declarations::MachineSupplyMode;
use source_declarations::TerminationGuarantee;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use crate::declare::external_providers::{ExternalProviderSource, ProviderOwnerSource};
use crate::publication::identity as foreign;
use crate::read::Program;

impl Program<'_> {
    pub(in crate::read) fn select_native_provider(
        &mut self,
        context: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<bool> {
        let Some(machine) = self.typed.machine_by_symbol(symbol) else {
            return Ok(false);
        };
        if !has_native_provider_owner(self.typed, machine) {
            return Ok(false);
        }
        if self.typed.machine_trait_conformances(machine).is_empty() {
            return Ok(false);
        }
        if !self.typed.symbols.symbols().nodes().is_valid(symbol) {
            return Err(foreign(
                context,
                "native selection has a stale source declaration",
            ));
        }
        if !self.external_providers.selected.contains(&symbol) {
            self.external_providers.selected.push(symbol);
        }
        self.admitted_declarations.include(symbol);
        Ok(true)
    }

    pub(crate) fn prepare_external_providers(&mut self, context: MachineId) -> Checked<()> {
        if std::mem::replace(&mut self.external_providers.prepared, true) {
            return Err(foreign(
                context,
                "native declaration headers were already prepared",
            ));
        }
        let typed = self.typed;
        let mut demanded = self
            .boundaries
            .rows
            .values()
            .map(|row| row.source)
            .collect::<Vec<_>>();
        demanded.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        demanded.dedup();
        let mut selected = self.external_providers.selected.clone();
        selected.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        selected.dedup();
        let contains = |symbols: &[SymbolHandle], symbol: SymbolHandle| {
            symbols
                .binary_search_by_key(&(symbol.arena_index(), symbol.generation()), |candidate| {
                    (candidate.arena_index(), candidate.generation())
                })
                .is_ok()
        };
        for machine in typed.machines() {
            if !has_native_provider_owner(typed, machine) {
                continue;
            }
            let chosen = contains(&selected, machine.symbol);
            for (satisfaction, edge) in machine
                .satisfies
                .handles()
                .zip(typed.machine_trait_conformances(machine))
            {
                if !chosen && !contains(&demanded, edge.requirement_symbol) {
                    continue;
                }
                if self
                    .external_providers
                    .rows
                    .iter()
                    .any(|row| row.source == machine.symbol && row.satisfaction == satisfaction)
                {
                    continue;
                }
                let mut source = self.native_provider_source(context, machine, satisfaction)?;
                source.boundary = self.boundaries.rows.iter().find_map(|(id, boundary)| {
                    (boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Machine
                        && boundary.source == machine.symbol)
                        .then_some(id)
                });
                self.external_providers.rows.push(source);
            }
        }
        for symbol in selected {
            if !self
                .external_providers
                .rows
                .iter()
                .any(|row| row.source == symbol)
            {
                return Err(foreign(
                    context,
                    "selected native declaration supplied no exact checked conformance question",
                ));
            }
        }
        Ok(())
    }
    fn native_provider_source(
        &mut self,
        context: MachineId,
        machine: &Machine,
        satisfaction: arena::Handle<crate::source_state::machine::TraitConformance>,
    ) -> Checked<ExternalProviderSource> {
        let typed = self.typed;
        let edge = typed
            .machine_trait_conformances
            .try_get(satisfaction)
            .ok_or_else(|| {
                foreign(
                    context,
                    "native conformance lost its exact declaration occurrence",
                )
            })?;
        if !edge.requirement_symbol.is_valid() || edge.via_expression.is_valid() {
            return Err(foreign(
                context,
                "native conformance has no exact retained requirement or binding",
            ));
        }
        let Some((owner, required)) = typed.trait_machine_signature(edge.requirement_symbol) else {
            return Err(foreign(
                context,
                "native conformance needs its exact supported boundary requirement header",
            ));
        };
        if !owner.is_boundary
            || edge.symbol != owner.symbol
            || !edge.trait_lifetime_arguments.is_empty()
            || !edge.arguments.is_empty()
        {
            return Err(crate::read::unavailable(
                context,
                "native conformance has an unresolved declaring trait application",
            ));
        }
        let (binding, sealed_intrinsic) = native_binding(
            typed,
            context,
            machine,
            owner.symbol,
            required,
            edge.external_binding,
        )?;
        let Some((requirement, _)) = self.read_boundary_declaration(context, required.symbol)?
        else {
            return Err(foreign(
                context,
                "native conformance requirement lost its boundary declaration",
            ));
        };
        if !machine.type_parameters.is_empty()
            || !machine.lifetime_parameters.is_empty()
            || !machine.conformance_bounds.is_empty()
            || !machine.owned_data.is_empty()
            || !machine.declared_type_equations.is_empty()
            || machine.structural_type_equations_pending
            || machine.lexical_region_origin.is_some()
            || machine.body_status != crate::source_state::machine::MachineBodyStatus::Complete
            || machine.purpose != crate::source_state::machine::MachinePurpose::Runtime
            || machine.generic_data_template.is_valid()
            || machine.attached_data_application.is_valid()
        {
            return Err(crate::read::unavailable(
                context,
                "native provider needs a complete closed declaration header",
            ));
        }
        let Some([state]) = typed.machine_states(machine).as_array() else {
            return Err(foreign(
                context,
                "native provider has no unique exact entry signature",
            ));
        };
        if !state.statement_nodes.is_empty() || !state.contracts.is_empty() {
            return Err(foreign(
                context,
                "native provider header contains a body or separate state contract",
            ));
        }
        let has_crash_routes = typed
            .machine_contracts(machine)
            .iter()
            .any(|contract| contract.is_crashes());
        let declared = StateSignature {
            symbol: state.symbol,
            name: machine.name.clone(),
            spelling: machine.spelling,
            lifetime_parameters: machine.lifetime_parameters.clone(),
            type_parameters: machine.type_parameters,
            conformance_bounds: machine.conformance_bounds.clone(),
            is_default: false,
            parameters: state.parameters,
            native_callback_parameters: Vec::new(),
            return_type: state.return_type,
            invokes: machine.invokes,
            service_reach_row: machine.service_reach_row,
            service_reach_is_installation_bound: machine.service_reach_is_installation_bound,
            suspends_keyword_source_spans: machine.suspends_keyword_source_spans.clone(),
            blocks_keyword_source_spans: machine.blocks_keyword_source_spans.clone(),
            suspends: machine.suspends,
            blocks: machine.blocks,
            suspend_modality: machine.suspend_modality,
            block_modality: machine.block_modality,
            admitted_same_stack_bytes: machine.admitted_same_stack_bytes,
            contracts: machine.contracts,
            termination_guarantee: machine
                .termination_plan
                .interface
                .published()
                .cloned()
                .unwrap_or(TerminationGuarantee::NoGuarantee),
            // A native provider realization need not repeat `crashes none` on
            // its own header; an omitted `crashes` clause on a public leaf
            // declares no crash route (`effects.md`).
            contract_axes: language_core::CallableContractAxes::from_clauses(
                typed
                    .authored_service_reach_rows_for(machine.symbol)
                    .next()
                    .is_some(),
                !has_crash_routes,
                has_crash_routes,
            )
            .unwrap_or(language_core::CallableContractAxes::OPEN),
        };
        let operational = if declared.service_reach_row == ServiceReachRowId::NULL {
            if sealed_intrinsic.is_none() {
                return Err(foreign(
                    context,
                    "native provider has an unresolved service contract",
                ));
            }
            // The authenticated sealed physical leaf has no outgoing
            // Omega service calls. This is its catalog-owned inventory,
            // not an inference about an unknown foreign implementation.
            let mut operational = declared.clone();
            operational.service_reach_row = ServiceReachRowTable::EMPTY_ROW;
            std::borrow::Cow::Owned(operational)
        } else {
            std::borrow::Cow::Borrowed(&declared)
        };
        let mut envelope = self.signature_envelope(context, operational.as_ref())?;
        // Every exact native satisfaction contributes its service use to the
        // leaf's one public header. Choosing another conformance cannot change
        // the meaning of a direct call of this source declaration.
        for satisfaction in typed.machine_trait_conformances(machine) {
            let (declaring, requirement) = typed
                .trait_machine_signature(satisfaction.requirement_symbol)
                .ok_or_else(|| foreign(context, "native service use lost its exact requirement"))?;
            native_binding(
                typed,
                context,
                machine,
                declaring.symbol,
                requirement,
                satisfaction.external_binding,
            )?;
            if !crate::publication::reach::has_authored_ceiling(typed, context, requirement.symbol)?
            {
                return Err(crate::read::unavailable(
                    context,
                    "native conformance requirement has an open service ceiling",
                ));
            }
            let required = self.signature_envelope(context, requirement)?;
            envelope.service_reach.extend(required.service_reach);
        }
        if envelope.service_reach.len() > 1 {
            envelope
                .service_reach
                .sort_unstable_by_key(|service| service.0);
            envelope.service_reach.dedup();
        }
        let (mut signature, _) = self.boundary_signature(context, &declared)?;
        signature.termination = match &envelope.termination {
            terminal_psi::TerminalCallableTermination::NotGuaranteed => {
                crate::body::Termination::Silent
            }
            terminal_psi::TerminalCallableTermination::Terminates { .. } => {
                crate::body::Termination::Promised
            }
        };
        let provider_symbol =
            crate::source_state::provider_declarations::satisfaction_provider_declaration(
                typed, machine,
            );
        let provider = provider_symbol
            .map(|symbol| -> Checked<ProviderOwnerSource> {
                Ok(ProviderOwnerSource {
                    nominal: symbol,
                    identity: typed
                        .normalized_hermetic_symbol_identity(symbol)
                        .map_err(|reason| foreign(context, reason))?,
                    package: typed.symbols.symbol_package_identity(symbol),
                })
            })
            .transpose()?;
        let callable = typed
            .machine_callable_identity_text(machine)
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| foreign(context, "native provider has no exact callable identity"))?;
        let declaration = crate::declare::boundary_source(
            typed,
            machine.symbol,
            provider_symbol.unwrap_or(machine.symbol),
            state.symbol,
            &declared,
            callable,
        )
        .map_err(|reason| foreign(context, reason))?;
        self.admitted_declarations.include(machine.symbol);
        self.admitted_declarations.include(owner.symbol);
        self.admitted_declarations.include(required.symbol);
        Ok(ExternalProviderSource {
            source: machine.symbol,
            satisfaction,
            state: state.symbol,
            requirement,
            signature,
            envelope,
            declaration,
            provider,
            package: typed.symbols.symbol_package_identity(machine.symbol),
            requirement_package: typed.symbols.symbol_package_identity(required.symbol),
            target: if let Some(terminal_psi::TerminalSealedNativeIntrinsic::FixedImage(_)) =
                sealed_intrinsic
            {
                Some(FixedImageOperation::TARGET.to_owned())
            } else {
                None
            },
            binding,
            sealed_intrinsic,
            boundary: None,
            completion: crate::source_state::boundary_completions::boundary_requirement_completion(
                typed,
                machine.symbol,
            ),
        })
    }

    pub(in crate::read) fn read_native_boundary_declaration(
        &mut self,
        context: MachineId,
        target: SymbolHandle,
    ) -> Checked<Option<(semantic_vocabulary::BoundaryMachineId, crate::Signature)>> {
        let typed = self.typed;
        let Some(machine) = typed.machine_by_own_or_state_symbol(target) else {
            return Ok(None);
        };
        if !has_native_provider_owner(self.typed, machine) {
            return Ok(None);
        }
        let target = machine.symbol;
        if typed.machine_trait_conformances(machine).is_empty() {
            return Ok(None);
        }
        let mut source =
            self.native_provider_source(context, machine, machine.satisfies.start())?;
        let owner = source
            .provider
            .as_ref()
            .map_or(target, |provider| provider.nominal);
        let existing_index = self
            .external_providers
            .rows
            .iter()
            .position(|row| row.source == target && row.satisfaction == source.satisfaction);
        let (signature, boundary) = if let Some(index) = existing_index {
            let signature = source.signature.clone();
            let boundary = self
                .boundaries
                .rows
                .push(crate::declare::boundaries::BoundarySource {
                    source: target,
                    owner,
                    signature: source.signature,
                    envelope: source.envelope,
                    completion: source.completion,
                    owning_service: None,
                    declaration: source.declaration,
                    kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
                    accessor: None,
                    names: crate::MachineNames::default(),
                });
            self.external_providers.rows[index].boundary = Some(boundary);
            (signature, boundary)
        } else {
            let signature = source.signature.clone();
            let boundary = self
                .boundaries
                .rows
                .push(crate::declare::boundaries::BoundarySource {
                    source: target,
                    owner,
                    signature: signature.clone(),
                    envelope: source.envelope.clone(),
                    completion: source.completion,
                    owning_service: None,
                    declaration: source.declaration.clone(),
                    kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
                    accessor: None,
                    names: crate::MachineNames::default(),
                });
            source.boundary = Some(boundary);
            self.external_providers.rows.push(source);
            (signature, boundary)
        };
        if !self.external_providers.selected.contains(&target) {
            self.external_providers.selected.push(target);
        }
        Ok(Some((boundary, signature)))
    }
}

/// Nominate only declarations with a native supply owner. A bodyless
/// `satisfies` header alone supplies neither a binding nor compiler custody.
/// Compiler primitives use the ordinary sealed-primitive reader; copied user
/// declarations remain subject to the checked-body supply judgment.
fn has_native_provider_owner(typed: &crate::source_state::TypedTrees, machine: &Machine) -> bool {
    if machine.body_is_present {
        return false;
    }
    match machine.supply_mode {
        MachineSupplyMode::ExternalRealization { .. } => true,
        MachineSupplyMode::Boundary => matches!(
            typed
                .symbols
                .sealed_declaration(machine.symbol, machine.name.as_str()),
            Some(SealedIntrinsic::FixedImageRealization(_) | SealedIntrinsic::WasmRealization(_))
        ),
        MachineSupplyMode::CheckedBody
        | MachineSupplyMode::Requirement
        | MachineSupplyMode::TopLevelRequirement
        | MachineSupplyMode::AdmissionClaim
        | MachineSupplyMode::CompilerProvided => false,
    }
}

fn native_binding(
    typed: &crate::source_state::TypedTrees,
    context: MachineId,
    machine: &Machine,
    owner: SymbolHandle,
    required: &StateSignature,
    retained: Option<semantic_vocabulary::ExternalBindingId>,
) -> Checked<(
    ExternalBindingIdentity,
    Option<terminal_psi::TerminalSealedNativeIntrinsic>,
)> {
    if let MachineSupplyMode::ExternalRealization {
        binding: Some(binding),
        mechanism: Some(mechanism),
    } = machine.supply_mode
    {
        let identity = typed
            .external_bindings
            .identity(binding)
            .filter(|identity| identity.mechanism() == mechanism)
            .ok_or_else(|| {
                foreign(
                    context,
                    "native provider lost its exact retained binding identity",
                )
            })?;
        if retained != Some(binding) {
            return Err(foreign(
                context,
                "native provider and conformance name different bindings",
            ));
        }
        return Ok((identity.clone(), None));
    }
    let realization = typed
        .symbols
        .sealed_declaration(machine.symbol, machine.name.as_str());
    let requirement = typed
        .symbols
        .sealed_member_intrinsic(owner, required.name.as_str());
    let intrinsic = match (realization, requirement) {
        (
            Some(SealedIntrinsic::FixedImageRealization(actual)),
            Some(SealedIntrinsic::FixedImageRequirement(expected)),
        ) if actual == expected => terminal_psi::TerminalSealedNativeIntrinsic::FixedImage(actual),
        (
            Some(SealedIntrinsic::WasmRealization(actual)),
            Some(SealedIntrinsic::WasmRequirement(expected)),
        ) if actual == expected => {
            let _: WasmOperation = actual;
            terminal_psi::TerminalSealedNativeIntrinsic::Wasm(actual)
        }
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only matched FixedImage or Wasm realization/requirement pairs carry a sealed native intrinsic.
        _ => {
            return Err(foreign(
                context,
                "native source declaration has no exact retained binding owner",
            ));
        }
    };
    if retained.is_some() {
        return Err(foreign(
            context,
            "native source declaration has no exact retained binding owner",
        ));
    }
    Ok((ExternalBindingIdentity::CompilerIntrinsic, Some(intrinsic)))
}
