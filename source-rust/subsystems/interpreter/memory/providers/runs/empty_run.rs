use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::engine::custody::bind_result_claim;
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::record::storage::{ConstructorStorage, ConstructorValue};
use semantic_vocabulary::{IntegerValue, StructuralFieldId};
use std::collections::BTreeSet;
use terminal_psi::{BoundaryMachineDeclaration, Operation, OperationKind, StructuralPathSegment};

impl TerminalExecution<'_> {
    pub(crate) fn release_empty_run(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            structural_arguments, completion_receipts, ..
        });
        let [source] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let program = std::sync::Arc::clone(&self.program);
        let contract = terminal_semantics::empty_run_release_contract(
            &program.catalogs.types.structural_types,
            boundary,
        )
        .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
        let result = self.require_fresh_access_result(operation)?;
        super::validate_access_result_contract(result, contract.result, None)?;
        let owner = self.resolve_live_projection(source.place, &source.path, source.access)?;
        if crate::engine::custody::has_live_loan(self.reference_referents.as_map(), &owner) {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let mut backing_source = source.clone();
        backing_source
            .path
            .push(StructuralPathSegment::Field(contract.storage));
        let child = ConstructorValue::resolve(self, &backing_source)?;
        let ConstructorValue::Access(backing) = &child else {
            return Err(malformed());
        };
        for requirement in &boundary.requires {
            let mut path = source.path.clone();
            path.extend_from_slice(&requirement.path);
            let subject = self.resolve_live_projection(source.place, &path, source.access)?;
            if requirement.argument_index != 0
                || !subject.qualifications.contains(&requirement.domain)
            {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        if !self.empty_run_zero_field(&StructuralRuntimePlace::from(&owner), contract.count)?
            || !self
                .empty_run_zero_field(&StructuralRuntimePlace::from(backing), contract.length)?
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "empty-run release requires zero cells and zero occupied bytes",
            ));
        }
        if self
            .provider_storage
            .descriptors
            .get(&StructuralRuntimePlace::from(backing))
            .is_some_and(|binding| binding.resident != arena::Handle::default())
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "empty-run release cannot discard retained resident custody",
            ));
        }
        let mut identity_cursor = self.local_structural_identities.cursor();
        let parameter = &boundary.structural_parameters[0];
        let retained = self.stage_owned_value(
            source,
            parameter.structural_type,
            parameter.multiplicity,
            &mut identity_cursor,
        )?;
        let expected_run_claims =
            BTreeSet::from([vec![StructuralPathSegment::Field(contract.storage)]]);
        let actual_run_claims: BTreeSet<_> = retained.claim_paths.iter().cloned().collect();
        if actual_run_claims != expected_run_claims
            || completion_receipts.len() != retained.claim_paths.len()
            || backing
                .qualifications
                .iter()
                .any(|domain| !result.qualifications.contains(domain))
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let mut claims = crate::engine::custody::complete_claims(
            &self.live_claims,
            structural_arguments,
            completion_receipts,
        )?;
        let [binding] = result.claims.as_slice() else {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        };
        if !binding.path.is_empty() {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        bind_result_claim(&mut claims, binding, result)?;
        let mut value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        value.qualifications = result.qualifications.clone();
        value.projected_qualifications = backing.projected_qualifications.clone();
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        storage.stage(
            self,
            &backing_source,
            &child,
            &StructuralRuntimePlace::from(&value),
            true,
        )?;
        storage.validate_projected_memberships(self, &value, &result.projected_qualifications)?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(source, &mut frontier, &mut consumed)? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        storage.into_detached()?.install(self)?;
        self.structural_values.insert(result.place, value)?;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }

    fn empty_run_zero_field(
        &self,
        home: &StructuralRuntimePlace,
        field: StructuralFieldId,
    ) -> Result<bool, TerminalInterpretError> {
        let value =
            self.scalar_field_contents(&StructuralScalarRuntimeField::member(home.clone(), field))?;
        Ok(matches!(
            value,
            Some(TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(0),
                ..
            })
        ))
    }

    pub(crate) fn partition_run(
        &mut self,
        operation: &Operation,
        partition: language_core::sealed_intrinsics::RunPartitionOperation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        match partition {
            language_core::sealed_intrinsics::RunPartitionOperation::Split => {
                self.split_run(operation, boundary)
            }
            language_core::sealed_intrinsics::RunPartitionOperation::Merge => {
                self.merge_run(operation, boundary)
            }
        }
    }

    fn read_run_descriptor_values(
        &self,
        source: &terminal_psi::StructuralArgument,
        fields: terminal_semantics::RunDescriptorFields,
    ) -> Result<
        (
            StructuralRuntimePlace,
            (semantic_vocabulary::IntegerType, u64),
            (semantic_vocabulary::IntegerType, u64),
            (semantic_vocabulary::IntegerType, u64),
        ),
        TerminalInterpretError,
    > {
        let owner = self.resolve_live_projection(source.place, &source.path, source.access)?;
        if crate::engine::custody::has_live_loan(self.reference_referents.as_map(), &owner) {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let owner_place = StructuralRuntimePlace::from(&owner);
        let mut backing_source = source.clone();
        backing_source
            .path
            .push(StructuralPathSegment::Field(fields.storage));
        let child = ConstructorValue::resolve(self, &backing_source)?;
        let ConstructorValue::Access(backing) = &child else {
            return Err(malformed());
        };
        let backing_place = StructuralRuntimePlace::from(backing);
        let read_u64 = |home: &StructuralRuntimePlace, field: StructuralFieldId| {
            let value = self
                .scalar_field_contents(&StructuralScalarRuntimeField::member(home.clone(), field))?
                .ok_or(malformed())?;
            let TerminalScalarValue::Integer { scalar_type, value } = value else {
                return Err(malformed());
            };
            let bits = match value {
                IntegerValue::Unsigned(v) => u64::try_from(v).map_err(|_| malformed())?,
                IntegerValue::Signed(v) => u64::try_from(v).map_err(|_| malformed())?,
            };
            Ok((scalar_type, bits))
        };
        let count = read_u64(&owner_place, fields.count)?;
        let base = read_u64(&backing_place, fields.base)?;
        let length = read_u64(&backing_place, fields.length)?;
        Ok((backing_place, base, length, count))
    }

    fn stage_run_descriptor_fields(
        storage: &mut ConstructorStorage,
        run_home: &StructuralRuntimePlace,
        fields: terminal_semantics::RunDescriptorFields,
        base: (semantic_vocabulary::IntegerType, u64),
        length: (semantic_vocabulary::IntegerType, u64),
        count: (semantic_vocabulary::IntegerType, u64),
        binding: Option<super::ProviderStorageBinding>,
    ) -> Result<(), TerminalInterpretError> {
        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
        let mut backing_home = run_home.clone();
        backing_home
            .path
            .push(StructuralPathSegment::Field(fields.storage));
        storage.stage_scalar_endpoint(
            &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
                backing_home.clone(),
                fields.base,
            )),
            TerminalScalarValue::Integer {
                scalar_type: base.0,
                value: IntegerValue::Unsigned(u128::from(base.1)),
            },
        )?;
        storage.stage_scalar_endpoint(
            &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
                backing_home.clone(),
                fields.length,
            )),
            TerminalScalarValue::Integer {
                scalar_type: length.0,
                value: IntegerValue::Unsigned(u128::from(length.1)),
            },
        )?;
        storage.stage_scalar_endpoint(
            &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
                run_home.clone(),
                fields.count,
            )),
            TerminalScalarValue::Integer {
                scalar_type: count.0,
                value: IntegerValue::Unsigned(u128::from(count.1)),
            },
        )?;
        if let Some(binding) = binding {
            storage.stage_provider_descriptor(backing_home, binding)?;
        }
        Ok(())
    }

    fn check_partition_requires(
        &self,
        boundary: &BoundaryMachineDeclaration,
        structural_arguments: &[terminal_psi::StructuralArgument],
    ) -> Result<(), TerminalInterpretError> {
        for requirement in &boundary.requires {
            let Some(source) = structural_arguments.get(requirement.argument_index as usize) else {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            };
            let mut path = source.path.clone();
            path.extend_from_slice(&requirement.path);
            let subject = self.resolve_live_projection(source.place, &path, source.access)?;
            if !subject.qualifications.contains(&requirement.domain) {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        Ok(())
    }

    fn split_run(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments, structural_arguments, completion_receipts, ..
        });
        let [source] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let scalar_args = self.scalar_values_at(arguments)?;
        let [
            TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(cut_raw),
                ..
            },
        ] = scalar_args.as_slice()
        else {
            return Err(malformed());
        };
        let cut = u64::try_from(*cut_raw).map_err(|_| malformed())?;
        let program = std::sync::Arc::clone(&self.program);
        let contract = terminal_semantics::run_split_contract(
            &program.catalogs.types.structural_types,
            boundary,
        )
        .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
        let result = self.require_fresh_access_result(operation)?;
        super::validate_access_result_contract(result, contract.result, None)?;
        self.check_partition_requires(boundary, structural_arguments)?;
        let (backing_place, base, length, count) =
            self.read_run_descriptor_values(source, contract.run)?;
        if cut > count.1 {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "run split cut exceeds run count",
            ));
        }
        let (left_len, right_len) = if count.1 == 0 {
            if length.1 != 0 {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "empty run has nonzero byte length",
                ));
            }
            (0u64, 0u64)
        } else {
            if length.1 % count.1 != 0 {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "run byte length is not divisible by its cell count",
                ));
            }
            let stride = length.1 / count.1;
            let left_len = stride.checked_mul(cut).ok_or(malformed())?;
            let right_len = length.1.checked_sub(left_len).ok_or(malformed())?;
            (left_len, right_len)
        };
        let left_base = base.1;
        let right_base = if right_len == 0 {
            base.1
        } else {
            base.1.checked_add(left_len).ok_or(malformed())?
        };
        let mut identity_cursor = self.local_structural_identities.cursor();
        let parameter = &boundary.structural_parameters[0];
        let retained = self.stage_owned_value(
            source,
            parameter.structural_type,
            parameter.multiplicity,
            &mut identity_cursor,
        )?;
        let expected_run_claims =
            BTreeSet::from([vec![StructuralPathSegment::Field(contract.run.storage)]]);
        let actual_run_claims: BTreeSet<_> = retained.claim_paths.iter().cloned().collect();
        if actual_run_claims != expected_run_claims
            || completion_receipts.len() != retained.claim_paths.len()
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let (left_binding, right_binding) =
            if let Some(&binding) = self.provider_storage.descriptors.get(&backing_place) {
                if !self.provider_storage.binding_is_live(binding) || binding.length != length.1 {
                    return Err(TerminalInterpretError::ContentTransformationMismatch(
                        "run split lost its live backing descriptor",
                    ));
                }
                self.provider_storage.require_complete_resident(binding)?;
                if count.1 == 0 {
                    let empty = super::ProviderStorageBinding {
                        length: 0,
                        resident: arena::Handle::default(),
                        ..binding
                    };
                    (Some(empty), Some(empty))
                } else if cut == 0 {
                    let empty = super::ProviderStorageBinding {
                        length: 0,
                        resident: arena::Handle::default(),
                        ..binding
                    };
                    (Some(empty), Some(binding))
                } else if cut == count.1 {
                    let empty = super::ProviderStorageBinding {
                        length: 0,
                        resident: arena::Handle::default(),
                        ..binding
                    };
                    (Some(binding), Some(empty))
                } else {
                    let left_window = super::ProviderStorageBinding {
                        offset: binding.offset,
                        length: left_len,
                        resident: arena::Handle::default(),
                        ..binding
                    };
                    let right_offset = if right_len == 0 {
                        binding.offset
                    } else {
                        binding.offset.checked_add(left_len).ok_or(malformed())?
                    };
                    let right_window = super::ProviderStorageBinding {
                        offset: right_offset,
                        length: right_len,
                        resident: arena::Handle::default(),
                        ..binding
                    };
                    let (left_resident, right_resident) =
                        if binding.resident != arena::Handle::default() {
                            let super::ResidentStorageSlot::Live {
                                initialized_by,
                                mut cells,
                                compatibility,
                                _lease,
                                ..
                            } = std::mem::take(
                                self.provider_storage.residents.get_mut(binding.resident),
                            )
                            else {
                                return Err(malformed());
                            };
                            let cut_index = usize::try_from(cut).map_err(|_| malformed())?;
                            if cells.len() != usize::try_from(count.1).map_err(|_| malformed())?
                                || cut_index > cells.len()
                            {
                                return Err(TerminalInterpretError::ContentTransformationMismatch(
                                    "run split cell custody count does not match run count",
                                ));
                            }
                            let right_cells = cells.split_off(cut_index);
                            let right_lease = self
                                .account
                                .as_ref()
                                .map(|account| account.reserve_storage(1, 0))
                                .transpose()
                                .map_err(TerminalInterpretError::Storage)?;
                            let left_handle = self.provider_storage.residents.insert(
                                super::ResidentStorageSlot::Live {
                                    window: left_window,
                                    initialized_by,
                                    cells,
                                    compatibility: compatibility.clone(),
                                    _lease,
                                },
                            );
                            let right_handle = self.provider_storage.residents.insert(
                                super::ResidentStorageSlot::Live {
                                    window: right_window,
                                    initialized_by,
                                    cells: right_cells,
                                    compatibility,
                                    _lease: right_lease,
                                },
                            );
                            (left_handle, right_handle)
                        } else {
                            (arena::Handle::default(), arena::Handle::default())
                        };
                    (
                        Some(super::ProviderStorageBinding {
                            resident: left_resident,
                            ..left_window
                        }),
                        Some(super::ProviderStorageBinding {
                            resident: right_resident,
                            ..right_window
                        }),
                    )
                }
            } else {
                (None, None)
            };
        let mut claims = crate::engine::custody::complete_claims(
            &self.live_claims,
            structural_arguments,
            completion_receipts,
        )?;
        for claim in &result.claims {
            bind_result_claim(&mut claims, claim, result)?;
        }
        let mut value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        value.qualifications = result.qualifications.clone();
        value.projected_qualifications = result.projected_qualifications.clone();
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        let parts_home = StructuralRuntimePlace::from(&value);
        let mut left_home = parts_home.clone();
        left_home
            .path
            .push(StructuralPathSegment::Field(contract.left));
        let mut right_home = parts_home;
        right_home
            .path
            .push(StructuralPathSegment::Field(contract.right));
        Self::stage_run_descriptor_fields(
            &mut storage,
            &left_home,
            contract.run,
            (base.0, left_base),
            (length.0, left_len),
            (count.0, cut),
            left_binding,
        )?;
        Self::stage_run_descriptor_fields(
            &mut storage,
            &right_home,
            contract.run,
            (base.0, right_base),
            (length.0, right_len),
            (count.0, count.1 - cut),
            right_binding,
        )?;
        storage.validate_projected_memberships(self, &value, &result.projected_qualifications)?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(source, &mut frontier, &mut consumed)? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        storage.into_detached()?.install(self)?;
        self.structural_values.insert(result.place, value)?;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }

    fn merge_run(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            structural_arguments, completion_receipts, ..
        });
        let [left_source, right_source] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let program = std::sync::Arc::clone(&self.program);
        let contract = terminal_semantics::run_merge_contract(
            &program.catalogs.types.structural_types,
            boundary,
        )
        .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
        let result = self.require_fresh_access_result(operation)?;
        super::validate_access_result_contract(result, contract.result, None)?;
        self.check_partition_requires(boundary, structural_arguments)?;
        let (left_backing, left_base, left_len, left_count) =
            self.read_run_descriptor_values(left_source, contract.run)?;
        let (right_backing, right_base, right_len, right_count) =
            self.read_run_descriptor_values(right_source, contract.run)?;
        let total_count = left_count.1.checked_add(right_count.1).ok_or(
            TerminalInterpretError::ContentTransformationMismatch("run merge cell count overflow"),
        )?;
        let total_len = left_len.1.checked_add(right_len.1).ok_or(
            TerminalInterpretError::ContentTransformationMismatch("run merge byte length overflow"),
        )?;
        if left_len.1 != 0
            && right_len.1 != 0
            && left_base.1.checked_add(left_len.1) != Some(right_base.1)
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "run merge requires adjacent backing ranges",
            ));
        }
        let merged_base = if left_len.1 == 0 {
            right_base.1
        } else {
            left_base.1
        };
        let left_desc = self
            .provider_storage
            .descriptors
            .get(&left_backing)
            .copied();
        let right_desc = self
            .provider_storage
            .descriptors
            .get(&right_backing)
            .copied();
        let mut identity_cursor = self.local_structural_identities.cursor();
        let expected_run_claims =
            BTreeSet::from([vec![StructuralPathSegment::Field(contract.run.storage)]]);
        let mut expected_receipts = 0usize;
        for (source, parameter) in structural_arguments
            .iter()
            .zip(&boundary.structural_parameters)
        {
            let retained = self.stage_owned_value(
                source,
                parameter.structural_type,
                parameter.multiplicity,
                &mut identity_cursor,
            )?;
            let actual_claims: BTreeSet<_> = retained.claim_paths.iter().cloned().collect();
            if actual_claims != expected_run_claims {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            expected_receipts += retained.claim_paths.len();
        }
        if completion_receipts.len() != expected_receipts {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let merged_binding = match (left_desc, right_desc) {
            (Some(lb), Some(rb)) => {
                if !self.provider_storage.binding_is_live(lb)
                    || !self.provider_storage.binding_is_live(rb)
                    || lb.length != left_len.1
                    || rb.length != right_len.1
                {
                    return Err(TerminalInterpretError::ContentTransformationMismatch(
                        "run merge lost live backing descriptors",
                    ));
                }
                self.provider_storage.require_complete_resident(lb)?;
                self.provider_storage.require_complete_resident(rb)?;
                if left_count.1 == 0 && right_count.1 == 0 {
                    Some(if left_len.1 == 0 { rb } else { lb })
                } else if left_count.1 == 0 {
                    Some(rb)
                } else if right_count.1 == 0 {
                    Some(lb)
                } else {
                    if lb.allocation != rb.allocation
                        || (lb.length != 0
                            && rb.length != 0
                            && lb.offset.checked_add(lb.length) != Some(rb.offset))
                    {
                        return Err(TerminalInterpretError::ContentTransformationMismatch(
                            "run merge requires compatible adjacent backing allocations",
                        ));
                    }
                    let merged_window = super::ProviderStorageBinding {
                        allocation: lb.allocation,
                        offset: if lb.length == 0 { rb.offset } else { lb.offset },
                        length: total_len,
                        resident: arena::Handle::default(),
                    };
                    let merged_resident = if lb.resident != arena::Handle::default()
                        && rb.resident != arena::Handle::default()
                    {
                        let super::ResidentStorageSlot::Live {
                            initialized_by: left_init,
                            mut cells,
                            compatibility: left_compat,
                            _lease: left_lease,
                            ..
                        } = std::mem::take(self.provider_storage.residents.get_mut(lb.resident))
                        else {
                            return Err(malformed());
                        };
                        let super::ResidentStorageSlot::Live {
                            initialized_by: right_init,
                            cells: right_cells,
                            ..
                        } = std::mem::take(self.provider_storage.residents.get_mut(rb.resident))
                        else {
                            return Err(malformed());
                        };
                        if left_init != right_init {
                            return Err(TerminalInterpretError::ContentTransformationMismatch(
                                "run merge requires matching cell initialization plans",
                            ));
                        }
                        cells.extend(right_cells);
                        self.provider_storage
                            .residents
                            .insert(super::ResidentStorageSlot::Live {
                                window: merged_window,
                                initialized_by: left_init,
                                cells,
                                compatibility: left_compat,
                                _lease: left_lease,
                            })
                    } else if lb.resident != arena::Handle::default()
                        || rb.resident != arena::Handle::default()
                    {
                        return Err(TerminalInterpretError::ContentTransformationMismatch(
                            "run merge cannot combine an occupied resident run with an untracked run",
                        ));
                    } else {
                        arena::Handle::default()
                    };
                    Some(super::ProviderStorageBinding {
                        resident: merged_resident,
                        ..merged_window
                    })
                }
            }
            (Some(lb), None) if right_count.1 == 0 && right_len.1 == 0 => Some(lb),
            (None, Some(rb)) if left_count.1 == 0 && left_len.1 == 0 => Some(rb),
            (None, None) => None,
            _ => {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "run merge cannot combine incompatible backing descriptors",
                ));
            }
        };
        let mut claims = crate::engine::custody::complete_claims(
            &self.live_claims,
            structural_arguments,
            completion_receipts,
        )?;
        for claim in &result.claims {
            bind_result_claim(&mut claims, claim, result)?;
        }
        let mut value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        value.qualifications = result.qualifications.clone();
        value.projected_qualifications = result.projected_qualifications.clone();
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        let run_home = StructuralRuntimePlace::from(&value);
        Self::stage_run_descriptor_fields(
            &mut storage,
            &run_home,
            contract.run,
            (left_base.0, merged_base),
            (left_len.0, total_len),
            (left_count.0, total_count),
            merged_binding,
        )?;
        storage.validate_projected_memberships(self, &value, &result.projected_qualifications)?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        for source in structural_arguments {
            if !self.stage_constructor_operand(source, &mut frontier, &mut consumed)? {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        storage.into_detached()?.install(self)?;
        self.structural_values.insert(result.place, value)?;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }
}
