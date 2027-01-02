// Initializes `TerminalExecution` from an admitted program and entry inputs, reserves projected host identities, and provides scalar/structural lookup helpers.

use super::*;

/// Mirrors `terminal_semantics::validate_empty_erased_invocation_inputs` over
/// [`crate::embedding::program::body_view::MachineBodyView`] so startup never
/// reads `TerminalMachine::blocks` once `wave_bodies` is populated.
fn validate_empty_erased_invocation_inputs_on_body(
    module: &terminal_psi::TerminalModule,
    target: MachineId,
) -> Result<(), &'static str> {
    let mut targets = module
        .machines
        .iter()
        .enumerate()
        .filter(|(_, machine)| machine.id == target);
    let (slot, machine) = targets
        .next()
        .ok_or("empty erased invocation target is absent")?;
    if targets.next().is_some() {
        return Err("empty erased invocation target is ambiguous");
    }
    if !machine.contract.membership_requires.is_empty() {
        return Err(
            "external invocation supplied no evidence of the required input domain memberships",
        );
    }
    if module.proofs.evidence_contract_lanes.iter().any(|lane| {
        lane.owner == terminal_psi::EvidenceCallableOwner::Machine(target)
            && lane.kind == terminal_psi::EvidenceContractLaneKind::Requires
    }) {
        return Err("empty erased actual lane cannot supply declared requires evidence");
    }
    if !machine.contract.erased_scalar_formals.is_empty()
        || !machine.contract.erased_proof_formals.is_empty()
    {
        return Err("empty erased actual lane cannot supply declared proof formals");
    }
    let body = crate::embedding::program::body_view::machine_body_in_module(module, slot)
        .ok_or("empty erased invocation has no exact entry block")?;
    let mut entry_slot = None;
    for block_index in 0..body.block_count() {
        if body.block_id_at(block_index) == Some(machine.entry) {
            if entry_slot.is_some() {
                return Err("empty erased invocation entry block is ambiguous");
            }
            entry_slot = Some(block_index);
        }
    }
    let entry = body
        .block_fields(entry_slot.ok_or("empty erased invocation has no exact entry block")?)
        .ok_or("empty erased invocation has no exact entry block")?;
    if !entry.erased_scalar_formals.is_empty() || !entry.erased_proof_formals.is_empty() {
        return Err("empty erased actual lane cannot supply entry proof formals");
    }
    Ok(())
}

impl<'artifact> TerminalExecution<'artifact> {
    #[inline]
    pub(crate) fn scalar_trace_enabled() -> bool {
        static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *ENABLED.get_or_init(|| std::env::var_os("OMEGA_TERMINAL_TRACE").is_some())
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn trace_scalar_state(&self, event: std::fmt::Arguments<'_>) {
        eprintln!(
            "Terminal trace machine={:?} block={:?} {event} scalar_values(first 128)={:?}",
            self.current_machine,
            self.current,
            self.values.iter().take(128).collect::<Vec<_>>(),
        );
    }

    /// Runtime geometry uses the descriptors retained by this execution's publication.
    pub(crate) fn closed_scalar(
        &self,
        scalar: semantic_vocabulary::ScalarType,
    ) -> Result<semantic_vocabulary::ClosedScalarType, TerminalInterpretError> {
        #[cfg(test)]
        if matches!(
            self.program.catalogs.as_ref(),
            crate::embedding::program::ProgramStorage::Fixture(_)
        ) {
            // Unsealed engine fixtures have no publication owner and never
            // enter production. They still must use a concrete descriptor.
            return semantic_vocabulary::ClosedScalarType::try_from(scalar)
                .map_err(|_| crate::boundary::errors::malformed());
        }
        self.program
            .catalogs
            .closed_types()?
            .scalar(scalar)
            .map_err(
                |cause| TerminalInterpretError::ScalarDescriptorNotRetained {
                    scalar_type: scalar,
                    cause,
                },
            )
    }

    pub(crate) fn closed_integer(
        &self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<semantic_vocabulary::ClosedIntegerType, TerminalInterpretError> {
        let semantic_vocabulary::ClosedScalarType::Integer(integer) =
            self.closed_scalar(semantic_vocabulary::ScalarType::Integer(integer))?
        else {
            return Err(crate::boundary::errors::malformed());
        };
        Ok(integer)
    }

    pub(crate) fn structural_types(&self) -> ProgramDeclarations<'_, StructuralTypeDeclaration> {
        self.program.structural_types()
    }

    pub(crate) fn structural_declaration(
        &self,
        structural_type: StructuralTypeId,
    ) -> Result<&StructuralTypeDeclaration, TerminalInterpretError> {
        self.program.structural_declaration(structural_type)
    }

    pub(crate) fn start_with_program(
        program: std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
        scalar_arguments: &[TerminalScalarValue],
        inputs: crate::boundary::structural_inputs::TerminalStructuralInputs<'_>,
        installation: Option<&TerminalRuntimeSupplies>,
        account: Option<EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        // Validate entry erased inputs, reserve the root frame's storage lease,
        // and bind all scalar/structural arguments before constructing the
        // live execution state so a startup refusal never leaks half-bound tables.
        let current_machine = program.resolve_entry(installation)?;
        validate_empty_erased_invocation_inputs_on_body(&program.catalogs, current_machine)
            .map_err(
                |reason| TerminalInterpretError::UnsuppliedErasedEntryInputs {
                    machine: current_machine,
                    reason,
                },
            )?;
        let frame_storage = account
            .as_ref()
            .map(|account| account.reserve_storage(1, 0))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        let access_view_occurrences = establish_access_view_inputs(
            &program.catalogs,
            current_machine,
            inputs.access_view_establishments,
            inputs.arguments,
        )?;
        let supplied_identities = inputs
            .arguments
            .iter()
            .chain(
                inputs
                    .access_view_establishments
                    .iter()
                    .map(|entry| &entry.referent),
            )
            .map(|root| root.opaque_identity);
        let mut local_structural_identities =
            if let Some(reserved) = program.reserved_structural_identities() {
                LocalStructuralIdentities::from_reserved(reserved, supplied_identities)
            } else {
                LocalStructuralIdentities::new(
                    program
                        .machines()
                        .values()
                        .flat_map(|machine| machine.structural_places.iter()),
                    supplied_identities,
                )
            };
        Self::reserve_projected_host_identities(
            &program,
            inputs.projected_host_atoms,
            &mut local_structural_identities,
        )?;
        let machine = program
            .machines()
            .get(&current_machine)
            .ok_or(TerminalInterpretError::VerifiedEntryMachineMissing)?;
        let current = machine.entry;
        if machine
            .parameters
            .iter()
            .any(|parameter| !parameter.qualifications.is_empty())
        {
            return Err(TerminalInterpretError::ScalarEntryQualificationUnsupported);
        }
        let local_account = LocalAccount::from_option(account.as_ref());
        let values = bind_arguments(&machine.parameters, scalar_arguments, account.as_ref())?;
        let structural_values = bind_structural_arguments(
            &machine.structural_parameters,
            inputs.arguments,
            account.as_ref(),
        )?;
        let live_affine_frontier = bind_affine_frontier(
            &machine.structural_parameters,
            &structural_values,
            &program.structural_types(),
        )?;
        let live_claims = bind_entry_claims(
            &machine.entry_claims,
            &machine.content_entry_claims,
            &machine.structural_parameters,
            &structural_values,
        )?;
        let borrowed_arguments = machine
            .structural_parameters
            .iter()
            .zip(inputs.arguments)
            .enumerate()
            .filter(|(_, (parameter, _))| {
                parameter.access != terminal_psi::StructuralAccess::Owned
            });
        let mut borrowed_entry_storage = Vec::with_capacity(borrowed_arguments.clone().count());
        for (index, (parameter, value)) in borrowed_arguments {
            let argument_index = u32::try_from(index).map_err(|_| malformed())?;
            borrowed_entry_storage.push((argument_index, parameter.place, value.clone()));
        }
        let mut execution = Self {
            failure: None,
            x86_flags: installation.and_then(|supplies| supplies.x86_flags),
            aarch64_dit_state: 0,
            aarch64_dit_owned_depth: 0,
            memory_ordering: installation.and_then(|supplies| supplies.memory_ordering),
            processor_state: installation.and_then(|supplies| supplies.processor_state.clone()),
            activation_storage: RuntimeActivationStorage::new_local(local_account.as_ref()),
            program: std::sync::Arc::clone(&program),
            boundary_supplies: installation
                .map(|installation| installation.supplies.clone())
                .unwrap_or_default(),
            native_code_layouts: installation
                .and_then(|supplies| supplies.native_code_layouts.clone()),
            values,
            free_scalar_slabs: Default::default(),
            scratch: Default::default(),
            free_bindings: Default::default(),
            borrowed_entry_storage: std::sync::Arc::from(borrowed_entry_storage),
            structural_values,
            linear_homes: DensePlaceRows::new_local(local_account.as_ref()),
            aggregate_argument_backings: DensePlaceRows::new_local(local_account.as_ref()),
            original_storage_roots: RuntimeRows::new_local(local_account.as_ref()),
            original_byte_cells: RuntimeRows::new_local(local_account.as_ref()),
            reference_referents: RuntimeRows::new_local(local_account.as_ref())
                .tracking_owners(|key| key.opaque_identity),
            structural_element_view_fields: RuntimeRows::new_local(local_account.as_ref())
                .tracking_owners(|key| key.opaque_identity),
            structural_byte_descriptors: RuntimeRows::new_local(local_account.as_ref())
                .tracking_owners(|key| key.opaque_identity),
            structural_primitive_storage: ScalarStorageRows::new_local(local_account.as_ref()),
            scratch_array_place: StructuralRuntimePlace {
                opaque_identity: 0,
                path: Vec::with_capacity(2),
            },
            fast_field_table: Default::default(),
            fast_array_table: Default::default(),
            structural_primitive_entry_places: RuntimeRows::new_local(local_account.as_ref()),
            local_structural_identities,
            storage_lifetimes: Default::default(),
            retired_storage_dirty: false,
            retired_on_block_entry: crate::SortedIdMap::new(),
            retired_structural_homes: Vec::new(),
            structural_scalar_fields: ScalarStorageRows::new_local(local_account.as_ref()),
            private_entry_ram: Vec::new(),
            provider_storage: RuntimeProviderStorage::new_local(local_account.as_ref()),
            entry_storage_open: true,
            entry_reference_backings: None,
            structural_byte_sequence_fields: RuntimeRows::new_local(local_account.as_ref())
                .tracking_owners(|key| key.parent.opaque_identity),
            structural_byte_storage: RuntimeRows::new_local(local_account.as_ref()),
            byte_storage_may_have_residents: false,
            array_initialization: ArrayInitialization::new_local(local_account.as_ref()),
            structural_cases: RuntimeRows::new_local(local_account.as_ref()),
            package_owner_storage: RuntimeRows::new_local(local_account.as_ref()),
            structural_host_atoms: RuntimeRows::new_local(local_account.as_ref()),
            component_byte_arrays: RuntimeRows::new_local(local_account.as_ref()),
            component_lent_host_atoms: RuntimeRows::new_local(local_account.as_ref()),
            component_borrowed_addresses: RuntimeRows::new_local(local_account.as_ref()),
            guest_address_table: Default::default(),
            core_residents: Default::default(),
            mem_arena: crate::memory::mem_arena::LeafPsiMemArena::new(),
            scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings::new_local(
                local_account.as_ref(),
            ),
            byte_sequence_values: DensePlaceRows::new_local(local_account.as_ref()),
            primitive_loan_values: DensePlaceRows::new_local(local_account.as_ref()),
            element_view_values: DensePlaceRows::new_local(local_account.as_ref()),
            live_affine_frontier,
            live_claims,
            access_view_occurrences,
            current_machine,
            current,
            opened_call_references: RuntimeRows::new_local(local_account.as_ref()),
            next_operation: 0,
            entry_results: None,
            scalar_applications: None,
            scalar_entry_checks: None,
            call_stack: crate::frame_store::Frames::new(),
            tail_return_edges: arena::IdTable::default(),
            draining_tail_returns: None,
            awaiting_effect: None,
            last_park: 0,
            owned_activations: crate::activation::OwnedActivations::new_local(
                local_account.as_ref(),
            ),
            owned_step: None,
            result: None,
            returned_byte_sequence: None,
            returned_element_view: None,
            returned_claims: Vec::new(),
            crash: None,
            external_completion: None,
            external_demands: Vec::new(),
            external_bindings: crate::SortedIdMap::new(),
            runtime_provider_callables: crate::SortedIdMap::new(),
            process_domain: None,
            established_erased_fields: inputs.established_erased_fields.to_vec(),
            effects: Default::default(),
            call_observations: None,
            float_evaluation: Default::default(),
            issued_layout_target: None,
            failed_call_result: None,
            failed_return: None,
            _frame_storage: frame_storage,
            account,
            local_account,
        };
        execution.bind_entry_storage(inputs, &program, machine)?;
        Ok(execution)
    }

    /// Resolve an empty inline record without lending authority from a
    /// descriptor crossing, active case or unproved runtime coordinate.
    pub(crate) fn projected_empty_host_value(
        &self,
        root: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        if path
            .iter()
            .any(|step| !matches!(step, StructuralPathSegment::Field(_)))
        {
            return Err(malformed());
        }
        self.inline_empty_host_value(root, path)
    }

    /// The caller establishes every active case before reading a projected host value.
    pub(crate) fn inline_empty_host_value(
        &self,
        root: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        let types = self.structural_types();
        if !terminal_semantics::projection_stays_in_inline_storage(
            types,
            root.structural_type,
            path,
        ) {
            return Err(malformed());
        }
        let structural_type = crate::engine::custody::resolve_structural_path_type(
            &types,
            root.structural_type,
            path,
        )?;
        let declaration = types.declaration(&structural_type)?;
        if !matches!(
            &declaration.shape,
            terminal_psi::StructuralTypeShape::Record {
                fields,
                storage: terminal_psi::StructuralRecordStorage::Packed,
            } if fields.is_empty()
        ) || !declaration.no_code_affine_cleanup
            || declaration.owns_linear_claim
            || declaration.nominal_cleanup.is_some()
        {
            return Err(malformed());
        }
        let (qualifications, projected_qualifications) =
            terminal_psi::StructuralPathQualification::select(
                &root.qualifications,
                &root.projected_qualifications,
                path,
            );
        let mut full_path = Vec::with_capacity(root.path.len() + path.len());
        full_path.extend_from_slice(&root.path);
        full_path.extend_from_slice(path);
        let selected = TerminalStructuralValue {
            opaque_identity: root.opaque_identity,
            structural_type,
            qualifications,
            projected_qualifications,
            path: full_path,
        };
        let described = crate::storage::structural_storage::contents::describe(
            self,
            &selected,
            terminal_psi::StructuralAccess::SharedBorrow,
            None,
        )?;
        if !described.leaves.is_empty()
            || described.requires_atomic_storage
            || described.requires_erased_establishment
        {
            return Err(malformed());
        }
        Ok(selected)
    }

    fn reserve_projected_host_identities(
        program: &crate::embedding::program::AdmittedTerminalProgram<'_>,
        atoms: &[crate::TerminalProjectedHostAtom],
        identities: &mut LocalStructuralIdentities,
    ) -> Result<(), TerminalInterpretError> {
        if atoms.is_sorted_by_key(|atom| atom.value.opaque_identity) {
            return Self::reserve_sorted_host_values(program, identities, atoms, |atom| {
                &atom.value
            });
        }
        let mut payloads: Vec<_> = atoms.iter().map(|atom| &atom.value).collect();
        payloads.sort_unstable_by_key(|value| value.opaque_identity);
        Self::reserve_sorted_host_values(program, identities, &payloads, |value| value)
    }

    fn reserve_sorted_host_values<T>(
        program: &crate::embedding::program::AdmittedTerminalProgram<'_>,
        identities: &mut LocalStructuralIdentities,
        rows: &[T],
        value: impl Fn(&T) -> &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        // Copies share one issued identity, but each has its own storage home.
        for copies in
            rows.chunk_by(|left, right| value(left).opaque_identity == value(right).opaque_identity)
        {
            let first = value(&copies[0]);
            if copies.len() > 1
                && (program
                    .structural_declaration(first.structural_type)?
                    .multiplicity
                    != StructuralMultiplicity::Unrestricted
                    || copies[1..].iter().any(|copy| value(copy) != first))
            {
                return Err(TerminalInterpretError::StructuralArgumentAliasing(
                    first.opaque_identity,
                ));
            }
            identities.reserve_projected_host_at_entry(first)?;
        }
        Ok(())
    }

    pub(crate) fn retain_host_structural_payloads(
        &mut self,
        inputs: crate::boundary::structural_inputs::TerminalStructuralInputs<'_>,
    ) -> Result<(), TerminalInterpretError> {
        if inputs.arguments.is_empty() {
            return Ok(());
        }
        let machine = self.program.machine(self.current_machine)?;
        let types = self.program.structural_types();
        for (index, (parameter, value)) in machine
            .structural_parameters
            .iter()
            .zip(inputs.arguments)
            .enumerate()
        {
            let index = index as u32;
            if parameter.access != terminal_psi::StructuralAccess::Owned
                || inputs.zero_initialized_arguments.contains(&index)
                || crate::boundary::effects::results::requires_materialized_host_custody(
                    &types,
                    parameter.structural_type,
                )
            {
                continue;
            }
            let materialized = inputs
                .contents
                .iter()
                .any(|contents| contents.argument_index == index)
                || inputs
                    .scalar_fields
                    .iter()
                    .any(|field| field.argument_index == index)
                || inputs
                    .primitive_values
                    .iter()
                    .any(|value| value.argument_index == index)
                || inputs
                    .byte_arrays
                    .iter()
                    .any(|value| value.argument_index == index);
            let payload = if materialized {
                HostStructuralPayload::Materialized(value.opaque_identity)
            } else {
                HostStructuralPayload::Opaque(value.opaque_identity)
            };
            self.structural_host_atoms
                .insert(StructuralRuntimePlace::from(value), payload)?;
        }
        Ok(())
    }

    pub fn effects(&self) -> &[TerminalEffect] {
        self.effects.recorded()
    }

    pub(crate) fn is_finished(&self) -> bool {
        self.result.is_some() || self.crash.is_some() || self.external_completion.is_some()
    }

    pub(crate) fn result(&self) -> Option<&TerminalExecutionResult> {
        self.result.as_ref()
    }

    pub(crate) fn scalar_value(
        &self,
        value: ValueId,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        self.scalar_value_ref(value).cloned()
    }

    pub(crate) fn register_runtime_provider_callable(
        &mut self,
        descriptor: semantic_vocabulary::MachineDescriptorId,
        contract: semantic_vocabulary::CallableContractId,
    ) -> Result<(), TerminalInterpretError> {
        if !crate::is_runtime_provider_descriptor(descriptor)
            || self
                .program
                .catalogs
                .execution
                .callables
                .contract(contract)
                .is_none()
        {
            return Err(malformed());
        }
        if let Some(&existing) = self.runtime_provider_callables.get(&descriptor) {
            if existing != contract {
                return Err(malformed());
            }
            return Ok(());
        }
        self.runtime_provider_callables.insert(descriptor, contract);
        Ok(())
    }

    pub(crate) fn is_registered_runtime_callable(
        &self,
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    ) -> bool {
        crate::is_runtime_provider_descriptor(descriptor)
            && self.runtime_provider_callables.get(&descriptor) == Some(&contract)
    }

    pub(crate) fn scalar_value_ref(
        &self,
        value: ValueId,
    ) -> Result<&TerminalScalarValue, TerminalInterpretError> {
        let scalar = self
            .values
            .get(&value)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(value))?;
        if let TerminalScalarValue::Callable {
            contract,
            descriptor,
        } = *scalar
        {
            let callables = &self.program.catalogs.execution.callables;
            let static_valid = callables
                .descriptor(descriptor)
                .is_some_and(|selected| selected.contract == contract);
            let runtime_valid = self.is_registered_runtime_callable(contract, descriptor);
            if callables.contract(contract).is_none() || (!static_valid && !runtime_valid) {
                return Err(malformed());
            }
        }
        Ok(scalar)
    }

    pub(crate) fn unsigned_integer_value(
        &self,
        value: ValueId,
        expected_type: IntegerType,
    ) -> Result<u64, TerminalInterpretError> {
        let TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(value),
        } = *self
            .values
            .get(&value)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(value))?
        else {
            return Err(malformed());
        };
        if scalar_type != expected_type {
            return Err(malformed());
        }
        u64::try_from(value).map_err(|_| malformed())
    }

    pub(crate) fn structural_value(
        &self,
        place: PlaceId,
    ) -> Result<&TerminalStructuralValue, TerminalInterpretError> {
        self.structural_values.require(&place)
    }

    pub(crate) fn live_structural_values(&self) -> impl Iterator<Item = &TerminalStructuralValue> {
        self.structural_values
            .values()
            .chain(
                self.call_stack
                    .values()
                    .flat_map(|frame| frame.structural_values.values()),
            )
            .chain(self.result.iter().filter_map(|result| match result {
                crate::TerminalExecutionResult::Structural(result) => Some(&result.value),
                crate::TerminalExecutionResult::Unit
                | crate::TerminalExecutionResult::Scalar(_)
                | crate::TerminalExecutionResult::ScalarCase(_)
                | crate::TerminalExecutionResult::ScalarArray(_) => None,
            }))
    }

    // Keep the slice separate from the active frame while the continuation
    // suspends it. Restore the empty table even when validation or funding fails.
    pub(crate) fn with_scalar_arguments<Output>(
        &mut self,
        arguments: &[ValueId],
        execute: impl FnOnce(
            &mut Self,
            Result<&[TerminalScalarValue], TerminalInterpretError>,
        ) -> Result<Output, TerminalInterpretError>,
    ) -> Result<Output, TerminalInterpretError> {
        let mut staged = std::mem::take(&mut self.scratch.scalars);
        let read = arguments.iter().try_for_each(|&argument| {
            staged.push(self.scalar_value(argument)?);
            Ok(())
        });
        let output = execute(self, read.map(|()| staged.values().as_slice()));
        while staged.pop().is_some() {}
        self.scratch.scalars = staged;
        output
    }

    pub fn live_affine_frontier(&self) -> impl Iterator<Item = &StructuralAffineDiscard> + '_ {
        self.live_affine_frontier.iter()
    }

    pub fn live_affine_discard_at(&self, place: PlaceId) -> Option<&StructuralAffineDiscard> {
        self.live_affine_frontier
            .range(crate::engine::custody::frontier_place_start(place)..)
            .next()
            .filter(|entry| entry.place == place)
    }

    pub(crate) fn mint_staged(
        &self,
        cursor: &mut Option<u64>,
        structural_type: StructuralTypeId,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        Ok(TerminalStructuralValue::minted(
            self.local_structural_identities.allocate_staged(cursor)?,
            structural_type,
            Vec::new(),
        ))
    }
}
