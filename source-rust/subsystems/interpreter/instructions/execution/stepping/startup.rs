use super::*;

impl<'artifact> TerminalExecution<'artifact> {
    pub(super) fn trace_scalar_state(&self, event: std::fmt::Arguments<'_>) {
        static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if !*ENABLED.get_or_init(|| std::env::var_os("OMEGA_TERMINAL_TRACE").is_some()) {
            return;
        }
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
        let current_machine = program.resolve_entry(installation)?;
        validate_empty_erased_invocation_inputs(&program.catalogs, current_machine).map_err(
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
        let identity_roots = inputs
            .arguments
            .iter()
            .chain(
                inputs
                    .access_view_establishments
                    .iter()
                    .map(|establishment| &establishment.referent),
            )
            .cloned()
            .collect::<Vec<_>>();
        let mut local_structural_identities = LocalStructuralIdentities::new(
            program
                .machines()
                .values()
                .flat_map(|machine| machine.structural_places.iter()),
            &identity_roots,
        );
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
        let mut borrowed_entry_storage = Vec::new();
        for (index, (parameter, value)) in machine
            .structural_parameters
            .iter()
            .zip(inputs.arguments)
            .enumerate()
        {
            if parameter.access == terminal_psi::StructuralAccess::Owned {
                continue;
            }
            let argument_index = u32::try_from(index).map_err(|_| malformed())?;
            borrowed_entry_storage.push((argument_index, parameter.place, value.clone()));
        }
        let mut execution = Self {
            failure: None,
            x86_flags: installation.and_then(|supplies| supplies.x86_flags),
            memory_ordering: installation.and_then(|supplies| supplies.memory_ordering),
            processor_state: installation.and_then(|supplies| supplies.processor_state.clone()),
            activation_storage: RuntimeActivationStorage::new(account.as_ref()),
            program: std::sync::Arc::clone(&program),
            boundary_supplies: installation
                .map(|installation| installation.supplies.clone())
                .unwrap_or_default(),
            native_code_layouts: installation
                .and_then(|supplies| supplies.native_code_layouts.clone()),
            values,
            borrowed_entry_storage,
            structural_values,
            linear_homes: RuntimeRows::new(account.as_ref()),
            aggregate_argument_backings: RuntimeRows::new(account.as_ref()),
            original_storage_roots: RuntimeRows::new(account.as_ref()),
            original_byte_cells: RuntimeRows::new(account.as_ref()),
            reference_referents: RuntimeRows::new(account.as_ref()),
            structural_element_view_fields: RuntimeRows::new(account.as_ref()),
            structural_byte_descriptors: RuntimeRows::new(account.as_ref()),
            structural_primitive_storage: ScalarStorageRows::new(account.as_ref()),
            structural_primitive_entry_places: RuntimeRows::new(account.as_ref()),
            local_structural_identities,
            next_scalar_collection_identity: 1024,
            retired_descriptor_homes: Vec::new(),
            retired_structural_homes: Vec::new(),
            structural_scalar_fields: ScalarStorageRows::new(account.as_ref()),
            private_entry_ram: Vec::new(),
            provider_storage: RuntimeProviderStorage::new(account.as_ref()),
            entry_storage_open: true,
            entry_reference_backings: None,
            structural_byte_sequence_fields: RuntimeRows::new(account.as_ref()),
            structural_byte_storage: RuntimeRows::new(account.as_ref()),
            array_initialization: ArrayInitialization::new(account.as_ref()),
            structural_cases: RuntimeRows::new(account.as_ref()),
            package_owner_storage: RuntimeRows::new(account.as_ref()),
            structural_host_atoms: RuntimeRows::new(account.as_ref()),
            component_byte_arrays: RuntimeRows::new(account.as_ref()),
            component_lent_host_atoms: RuntimeRows::new(account.as_ref()),
            component_borrowed_addresses: RuntimeRows::new(account.as_ref()),
            next_host_atom_collection_size: 1024,
            scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings::new(
                account.as_ref(),
            ),
            byte_sequence_values: RuntimeRows::new(account.as_ref()),
            primitive_loan_values: RuntimeRows::new(account.as_ref()),
            element_view_values: RuntimeRows::new(account.as_ref()),
            live_affine_frontier,
            live_claims,
            access_view_occurrences,
            current_machine,
            current,
            opened_call_references: RuntimeRows::new(account.as_ref()),
            next_operation: 0,
            entry_results: None,
            scalar_applications: None,
            scalar_entry_checks: None,
            call_stack: crate::frame_store::Frames::new(),
            awaiting_effect: None,
            last_park: 0,
            owned_activations: crate::activation::OwnedActivations::new(account.as_ref()),
            owned_step: None,
            supported_activation_storage: crate::activation::SupportedActivationStoragePlans::all(),
            result: None,
            returned_byte_sequence: None,
            returned_element_view: None,
            returned_claims: Vec::new(),
            crash: None,
            external_completion: None,
            external_demands: Vec::new(),
            external_bindings: BTreeMap::new(),
            process_domain: None,
            established_erased_fields: inputs.established_erased_fields.to_vec(),
            effects: Vec::new(),
            call_observations: None,
            float_evaluation: Default::default(),
            issued_layout_target: None,
            failed_call_result: None,
            failed_return: None,
            _frame_storage: frame_storage,
            account,
        };
        for argument_index in inputs.zero_initialized_arguments {
            let parameter = machine
                .structural_parameters
                .get(*argument_index as usize)
                .ok_or(TerminalInterpretError::ZeroInitializedArgumentInvalid {
                    argument_index: *argument_index,
                })?;
            let value = verified_structural_place(&execution.structural_values, parameter.place)
                .cloned()?;
            let identities = &program.catalogs.identities;
            let established_fields = inputs
                .established_erased_fields
                .iter()
                .filter(|field| field.argument_index == *argument_index)
                .map(|field| -> Result<_, TerminalInterpretError> {
                    let field_path = field
                        .field_path
                        .iter()
                        .map(|segment| identities.index_of(segment))
                        .collect::<Option<Vec<_>>>()
                        .ok_or(malformed())?;
                    let carrier_type_identity = identities
                        .index_of(&field.carrier_type_identity)
                        .ok_or(malformed())?;
                    Ok(terminal_semantics::EstablishedErasedStructuralField {
                        field_path,
                        carrier_type_identity,
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            execution.materialize_zeroed_structural_storage_with_established_fields(
                parameter.place,
                &value,
                &established_fields,
            )?;
        }
        if !inputs.zero_initialized_scalar_overrides.is_empty() {
            scalar_fields::apply_zero_initialized_overrides(
                machine,
                &program.structural_types(),
                &execution.structural_values,
                inputs.zero_initialized_scalar_overrides,
                &mut execution.structural_scalar_fields,
                inputs.zero_initialized_arguments,
            )?;
        }
        execution.bind_structural_contents(inputs.contents)?;
        let initialized_arguments = inputs
            .zero_initialized_arguments
            .iter()
            .copied()
            .chain(
                inputs
                    .contents
                    .iter()
                    .map(|contents| contents.argument_index),
            )
            .collect::<Vec<_>>();
        let primitive_storage = execution.structural_primitive_storage.take();
        let (storage, entry_places) = bind_structural_primitive_values(
            machine,
            &program.structural_types(),
            &execution.structural_values,
            inputs.primitive_values,
            primitive_storage,
            &initialized_arguments,
            execution.account.as_ref(),
        )?;
        execution.structural_primitive_storage = storage;
        execution.structural_primitive_entry_places = entry_places;
        let scalar_fields = execution.structural_scalar_fields.take();
        execution.structural_scalar_fields = scalar_fields::bind(
            machine,
            &program.structural_types(),
            &execution.structural_values,
            inputs.scalar_fields,
            scalar_fields,
            &initialized_arguments,
        )?;
        execution.establish_private_entry_ram(
            inputs.private_entry_ram,
            inputs.access_view_establishments,
        )?;
        execution.bind_projected_host_atoms(machine, inputs.projected_host_atoms)?;
        // The static claims protected argument storage while it was being
        // installed. Only claims under its selected cases enter execution.
        for entry in &machine.entry_claims {
            if !crate::boundary::structural_inputs::case_membership::case_projection_is_active(
                &program.structural_types(),
                &execution.structural_values,
                &execution
                    .array_initialization
                    .cases(&execution.structural_cases),
                entry.input,
                &entry.path,
            )? {
                execution.live_claims.remove(&entry.claim);
            }
        }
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
        if !terminal_semantics::projection_stays_in_inline_storage(
            self.structural_types().values(),
            root.structural_type,
            path,
        ) {
            return Err(malformed());
        }
        let structural_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root.structural_type,
            path,
        )?;
        let declaration = self.structural_declaration(structural_type)?;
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
        let mut selected = TerminalStructuralValue {
            opaque_identity: root.opaque_identity,
            structural_type,
            qualifications,
            projected_qualifications,
            path: root.path.clone(),
        };
        selected.path.extend_from_slice(path);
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
        // A single token or a list already in strictly increasing order needs no scratch.
        if atoms
            .windows(2)
            .all(|pair| pair[0].value.opaque_identity < pair[1].value.opaque_identity)
        {
            for atom in atoms {
                identities.reserve_projected_host_at_entry(&atom.value)?;
            }
            return Ok(());
        }
        // Copies can share an issued value, while each copy has its own storage home.
        let mut payloads: Vec<_> = atoms.iter().map(|atom| &atom.value).collect();
        payloads.sort_unstable_by_key(|value| value.opaque_identity);
        for copies in payloads.chunk_by(|left, right| left.opaque_identity == right.opaque_identity)
        {
            let first = copies[0];
            if copies.len() > 1
                && (program
                    .structural_declaration(first.structural_type)?
                    .multiplicity
                    != StructuralMultiplicity::Unrestricted
                    || copies[1..].iter().any(|copy| *copy != first))
            {
                return Err(TerminalInterpretError::StructuralArgumentAliasing(
                    first.opaque_identity,
                ));
            }
            identities.reserve_projected_host_at_entry(first)?;
        }
        Ok(())
    }

    fn bind_projected_host_atoms(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
        atoms: &[crate::TerminalProjectedHostAtom],
    ) -> Result<(), TerminalInterpretError> {
        fn host_home_overlaps<Value>(
            rows: &RuntimeRows<StructuralRuntimePlace, Value>,
            home: &StructuralRuntimePlace,
        ) -> bool {
            if crate::storage::structural_storage::cells(rows, home)
                .next()
                .is_some()
            {
                return true;
            }
            let mut ancestor = home.clone();
            while ancestor.path.pop().is_some() {
                if rows.contains_key(&ancestor) {
                    return true;
                }
            }
            false
        }

        if atoms.is_empty() {
            return Ok(());
        }
        // The owned arguments can acquire whole-value payloads later.
        // Index their homes before admitting any projected payload.
        let mut owned_homes = RuntimeRows::new(self.account.as_ref());
        for parameter in &machine.structural_parameters {
            if parameter.access == terminal_psi::StructuralAccess::Owned {
                let value = verified_structural_place(&self.structural_values, parameter.place)?;
                owned_homes.insert(StructuralRuntimePlace::from(value), ())?;
            }
        }

        for atom in atoms {
            let parameter = machine
                .structural_parameters
                .get(atom.argument_index as usize)
                .ok_or_else(malformed)?;
            if parameter.access == terminal_psi::StructuralAccess::Owned {
                return Err(malformed());
            }
            let root = verified_structural_place(&self.structural_values, parameter.place)?;
            let selected = self.projected_empty_host_value(root, &atom.path)?;
            if !atom.value.path.is_empty()
                || atom.value.structural_type != selected.structural_type
                || atom.value.qualifications != selected.qualifications
                || atom.value.projected_qualifications != selected.projected_qualifications
            {
                return Err(malformed());
            }
            let home = StructuralRuntimePlace::from(&selected);
            if host_home_overlaps(&owned_homes, &home)
                || host_home_overlaps(&self.structural_host_atoms, &home)
            {
                return Err(malformed());
            }
            self.structural_host_atoms.insert(
                home,
                HostStructuralPayload::Opaque(atom.value.opaque_identity),
            )?;
        }
        Ok(())
    }

    pub(crate) fn retain_host_structural_payloads(
        &mut self,
        inputs: crate::boundary::structural_inputs::TerminalStructuralInputs<'_>,
    ) -> Result<(), TerminalInterpretError> {
        let machine = self.program.machine(self.current_machine)?;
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
                    &self.structural_types(),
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
                    .boolean_fields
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
        &self.effects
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
        let scalar = self
            .values
            .get(&value)
            .cloned()
            .ok_or(TerminalInterpretError::VerifiedValueMissing(value))?;
        if let TerminalScalarValue::Callable {
            contract,
            descriptor,
        } = scalar
            && (self
                .program
                .catalogs
                .execution
                .callables
                .contract(contract)
                .is_none()
                || self
                    .program
                    .catalogs
                    .execution
                    .callables
                    .descriptor(descriptor)
                    .is_none_or(|selected| selected.contract != contract))
        {
            return Err(malformed());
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
        } = self.scalar_value(value)?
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
                _ => None,
            }))
    }

    pub(crate) fn scalar_values_at(
        &self,
        arguments: &[ValueId],
    ) -> Result<Vec<TerminalScalarValue>, TerminalInterpretError> {
        arguments
            .iter()
            .map(|argument| self.scalar_value(*argument))
            .collect()
    }

    pub fn live_affine_frontier(&self) -> impl Iterator<Item = &StructuralAffineDiscard> + '_ {
        self.live_affine_frontier.iter()
    }

    pub fn live_affine_discard_at(&self, place: PlaceId) -> Option<&StructuralAffineDiscard> {
        self.live_affine_frontier
            .iter()
            .find(|entry| entry.place == place)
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
