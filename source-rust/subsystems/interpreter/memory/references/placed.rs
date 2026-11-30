use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalStructuralValue,
};
use crate::engine::custody::whole_path_discard;
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{MachineId, PlaceId};
use terminal_psi::{
    Operation, StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralTypeShape,
};

pub(crate) mod view;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AccessReference {
    storage: AccessStorage,
    pub(crate) presentation: TerminalStructuralValue,
    pub(crate) access: StructuralAccess,
    pub(crate) selected_field: Option<u32>,
    projection: Vec<terminal_psi::StructuralPathSegment>,
    pub(crate) source: TerminalStructuralValue,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AccessStorage {
    Ram {
        correspondence: terminal_semantics::AccessRamCorrespondence,
        home: AccessRamHome,
        byte_offset: u64,
    },
    Resident {
        carrier: semantic_vocabulary::StructuralTypeId,
        owner: StructuralRuntimePlace,
        binding: crate::storage::provider_storage::ProviderStorageBinding,
    },
    External {
        carrier: semantic_vocabulary::StructuralTypeId,
        owner: StructuralRuntimePlace,
        binding: crate::storage::provider_storage::ProviderStorageBinding,
        compatibility: access_admission::AccessResourceCompatibility,
    },
}

impl AccessReference {
    pub(crate) fn carrier(&self) -> semantic_vocabulary::StructuralTypeId {
        match &self.storage {
            AccessStorage::Ram { correspondence, .. } => correspondence.carrier,
            AccessStorage::Resident { carrier, .. } | AccessStorage::External { carrier, .. } => {
                *carrier
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AccessRamHome {
    Frame {
        depth: usize,
        machine: MachineId,
        place: PlaceId,
        allocation: TerminalStructuralValue,
    },
    PrivateEntry {
        recipe: psi_entry_memory::CheckedPrivateEntryRamRecipe,
        allocation: TerminalStructuralValue,
    },
}

pub(crate) struct PrivateEntryRamAllocation {
    pub(crate) recipe: psi_entry_memory::CheckedPrivateEntryRamRecipe,
    pub(crate) allocation: TerminalStructuralValue,
}

impl TerminalExecution<'_> {
    pub(crate) fn retain_returned_access_interpretation(
        &self,
        projected: &mut super::ResolvedStructuralProjection,
        actual: &super::ReferenceReferent,
        referent: semantic_vocabulary::StructuralTypeId,
        access: StructuralAccess,
    ) -> Result<(), TerminalInterpretError> {
        let Some(captured) = &actual.placed else {
            return Ok(());
        };
        self.validate_access_backing(captured)?;
        if projected.placed.is_some() {
            return Ok(());
        }
        if captured.selected_field.is_none()
            && captured.presentation.structural_type == referent
            && captured.carrier() == referent
            && captured.source == actual.view
            && projected.value == captured.source
            && projected.view_tip.is_none()
            && actual.aggregate_view.is_none()
            && super::access_covers(captured.access, access)
        {
            projected.placed = Some(captured.clone());
        }
        Ok(())
    }

    pub(crate) fn validate_access_backing(
        &self,
        captured: &AccessReference,
    ) -> Result<(), TerminalInterpretError> {
        let home = match &captured.storage {
            AccessStorage::Ram { home, .. } => home,
            AccessStorage::Resident { owner, binding, .. }
            | AccessStorage::External { owner, binding, .. } => {
                return if self.provider_storage.descriptors.get(owner) == Some(binding)
                    && self.is_live_provider_descriptor(owner, binding)
                {
                    Ok(())
                } else {
                    Err(TerminalInterpretError::ContentTransformationMismatch(
                        "resident reference lost its original live owner or backing",
                    ))
                };
            }
        };
        match home {
            AccessRamHome::Frame {
                depth,
                machine,
                place,
                allocation,
            } => {
                let (actual_machine, values) = crate::storage_primitives::frame_fields!(
                    self,
                    *depth => current_machine, structural_values
                );
                if *actual_machine != *machine || values.get(place) != Some(allocation) {
                    return Err(malformed());
                }
            }
            AccessRamHome::PrivateEntry { recipe, allocation } => {
                if self.result.is_some()
                    || !self.private_entry_ram.iter().any(|original| {
                        original.recipe == *recipe && original.allocation == *allocation
                    })
                {
                    return Err(malformed());
                }
            }
        }
        Ok(())
    }

    pub(crate) fn establish_private_entry_ram(
        &mut self,
        recipes: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
        establishments: &[terminal_semantics::entry_values::TerminalAccessViewEstablishment],
    ) -> Result<(), TerminalInterpretError> {
        for recipe in recipes {
            if recipe.terminal() != self.program.identity.semantic()
                || recipe.input().machine != self.current_machine
            {
                return Err(malformed());
            }
            let establishment = establishments
                .iter()
                .find(|loan| loan.input == *recipe.input())
                .ok_or(malformed())?;
            if establishment.referent.structural_type != recipe.schema()
                || !establishment.referent.path.is_empty()
                || !establishment.referent.qualifications.is_empty()
                || self.private_entry_ram.iter().any(|original| {
                    original.allocation.opaque_identity == establishment.referent.opaque_identity
                })
            {
                return Err(malformed());
            }
            let allocation = establishment.referent.clone();
            for field in recipe.fields() {
                let value = match field.value {
                    semantic_vocabulary::ScalarTerm::Boolean(value) => {
                        crate::TerminalScalarValue::Boolean(value)
                    }
                    semantic_vocabulary::ScalarTerm::Integer { scalar_type, value } => {
                        crate::TerminalScalarValue::Integer { scalar_type, value }
                    }
                    _ => return Err(malformed()),
                };
                if self
                    .structural_scalar_fields
                    .insert(
                        StructuralScalarRuntimeField::member(
                            StructuralRuntimePlace::from(&allocation),
                            field.field,
                        ),
                        value,
                    )?
                    .is_some()
                {
                    return Err(malformed());
                }
            }
            let occurrence = self
                .access_view_occurrences
                .get_mut(recipe.input())
                .ok_or(malformed())?;
            let parameter = terminal_semantics::access_view_input_parameter(
                &self.program.catalogs,
                recipe.input(),
            )
            .map_err(|_| malformed())?;
            let presentation = self.structural_values.require(&parameter.place)?.clone();
            occurrence.ram = Some(AccessReference {
                storage: AccessStorage::Ram {
                    correspondence: recipe.correspondence().clone(),
                    home: AccessRamHome::PrivateEntry {
                        recipe: recipe.clone(),
                        allocation: allocation.clone(),
                    },
                    byte_offset: 0,
                },
                presentation,
                access: recipe.input().access,
                selected_field: None,
                projection: Vec::new(),
                source: allocation.clone(),
            });
            self.private_entry_ram.push(PrivateEntryRamAllocation {
                recipe: recipe.clone(),
                allocation,
            });
        }
        Ok(())
    }

    pub(crate) fn observe_private_entry_ram(
        &self,
    ) -> Result<Vec<(u32, Vec<u8>)>, TerminalInterpretError> {
        if self.private_entry_ram.is_empty() {
            return Ok(Vec::new());
        }
        if self.result != Some(crate::TerminalExecutionResult::Unit) || !self.call_stack.is_empty()
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "private entry RAM observation requires normal Unit return and retired loans",
            ));
        }
        self.private_entry_ram
            .iter()
            .map(|original| {
                let mut bytes = vec![0; original.recipe.contents().len()];
                for field in original.recipe.fields() {
                    let value = self
                        .scalar_field_contents(&StructuralScalarRuntimeField::member(
                            StructuralRuntimePlace::from(&original.allocation),
                            field.field,
                        ))?
                        .ok_or(malformed())?;
                    let bits = match value {
                        crate::TerminalScalarValue::Boolean(value) => u128::from(value),
                        crate::TerminalScalarValue::Integer {
                            value: semantic_vocabulary::IntegerValue::Unsigned(value),
                            ..
                        } => value,
                        crate::TerminalScalarValue::Integer {
                            value: semantic_vocabulary::IntegerValue::Signed(value),
                            ..
                        } => value as u128,
                        _ => return Err(malformed()),
                    };
                    let end = field
                        .byte_offset
                        .checked_add(field.byte_width)
                        .ok_or(malformed())?;
                    bytes
                        .get_mut(field.byte_offset..end)
                        .ok_or(malformed())?
                        .copy_from_slice(&bits.to_le_bytes()[..field.byte_width]);
                }
                Ok((original.recipe.input().position, bytes))
            })
            .collect()
    }

    fn capture_access_ram_home(
        &self,
        source: TerminalStructuralValue,
        access: StructuralAccess,
        correspondence: terminal_semantics::AccessRamCorrespondence,
    ) -> Result<AccessReference, TerminalInterpretError> {
        let original = self.original_owned_allocation(&source)?;
        let depth = original.depth;
        let machine = original.machine;
        let place = original.place;
        let allocation = original.value;
        if terminal_semantics::contains_access_carrier(
            &self.program.catalogs,
            allocation.structural_type,
        ) {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placed RAM original allocation contains placed backing",
            ));
        }
        let path = &source.path[allocation.path.len()..];
        let types = self.structural_types();
        let (size, alignment) = terminal_semantics::reference_storage_layout(
            types.values(),
            allocation.structural_type,
        )
        .ok_or(malformed())?;
        let region = terminal_semantics::reference_storage_region(
            types.values(),
            allocation.structural_type,
            path,
        )
        .ok_or(malformed())?;
        let tip = terminal_semantics::runtime_structural_path_tip(
            types,
            allocation.structural_type,
            path,
        )
        .ok_or(malformed())?;
        if tip.id != correspondence.schema
            || region.scalar.is_some()
            || region.byte_length != correspondence.source_byte_length
            || region
                .byte_offset
                .checked_add(region.byte_length)
                .is_none_or(|end| end > size)
            || alignment % correspondence.required_base.modulus() != 0
            || !correspondence.required_base.admits(region.byte_offset)
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placed RAM source does not meet its captured allocation geometry",
            ));
        }
        let mut presentation = source.clone();
        presentation.structural_type = correspondence.carrier;
        presentation.qualifications.clear();
        presentation.projected_qualifications.clear();
        let captured = AccessReference {
            storage: AccessStorage::Ram {
                correspondence,
                home: AccessRamHome::Frame {
                    depth,
                    machine,
                    place,
                    allocation,
                },
                byte_offset: region.byte_offset,
            },
            presentation,
            access,
            selected_field: None,
            projection: Vec::new(),
            source: source.clone(),
        };
        let StructuralTypeShape::Record { fields, .. } =
            &self.structural_declaration(source.structural_type)?.shape
        else {
            return Err(malformed());
        };
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            let Some(scalar) = field.field_type.scalar_type() else {
                let root = field.field_type.as_structural().ok_or(malformed())?;
                let (scalar, count) = terminal_semantics::scalar_array_leaf_shape(
                    self.structural_types().values(),
                    root,
                )
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "placed RAM initialization requires a supported scalar storage tree",
                ))?;
                let AccessStorage::Ram {
                    home:
                        AccessRamHome::Frame {
                            depth,
                            machine,
                            place,
                            allocation,
                        },
                    ..
                } = &captured.storage
                else {
                    return Err(malformed());
                };
                let home = crate::storage::primitive_storage::PrimitiveStorageHome::captured_frame(
                    *depth,
                    *machine,
                    *place,
                    allocation.structural_type,
                );
                let mut path = source.path[allocation.path.len()..].to_vec();
                path.push(terminal_psi::StructuralPathSegment::Field(field.identity));
                let prefix_length = path.len();
                for ordinal in 0..count {
                    path.truncate(prefix_length);
                    path.extend(
                        terminal_semantics::scalar_array_leaf_path(
                            self.structural_types().values(),
                            root,
                            ordinal,
                        )
                        .ok_or(malformed())?,
                    );
                    let value = self.read_primitive_home(home, &path, scalar)?;
                    if !crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&value) {
                        return Err(malformed());
                    }
                }
                continue;
            };
            let value = self
                .scalar_field_contents(&StructuralScalarRuntimeField::member(
                    StructuralRuntimePlace::from(&source),
                    field.id,
                ))?
                .ok_or(malformed())?;
            if value.scalar_type() != scalar || !value.satisfies_field(&field.field_type) {
                return Err(malformed());
            }
        }
        self.validate_access_backing(&captured)?;
        Ok(captured)
    }

    fn capture_resident_reference(
        &self,
        source: &TerminalStructuralValue,
        access: StructuralAccess,
        result_type: semantic_vocabulary::StructuralTypeId,
        roles: terminal_psi::ResidentReferenceSource,
    ) -> Result<AccessReference, TerminalInterpretError> {
        let plan = terminal_semantics::resident_reference_plan(
            &self.program.catalogs,
            source.structural_type,
            result_type,
            access,
            roles,
        )
        .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
        let owner = StructuralRuntimePlace::from(source);
        let binding = self
            .provider_storage
            .descriptors
            .get(&owner)
            .copied()
            .ok_or(TerminalInterpretError::ContentTransformationMismatch(
                "resident reference has no actual provider backing",
            ))?;
        if binding.resident == arena::Handle::default()
            || !self.is_live_provider_descriptor(&owner, &binding)
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "resident reference has no live original resident claim",
            ));
        }
        let (initialized, custody, compatibility) = self.live_resident_custody(binding.resident)?;
        if source.structural_type != initialized.storage.carrier
            || !source.qualifications.contains(&roles.granted)
            || !source.qualifications.contains(&roles.resident)
            || initialized
                .storage
                .vacant
                .is_some_and(|vacant| source.qualifications.contains(&vacant))
            || initialized.storage.granted != roles.granted
            || initialized.storage.resident != Some(roles.resident)
            || initialized.storage.base != roles.base
            || initialized.storage.length != roles.length
            || !terminal_semantics::access_view_matches_lifecycle(plan, initialized)
            || custody.value.structural_type != plan.schema
            || plan.placement.layout().size != Some(compatibility.byte_length())
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "resident reference changed its original owner, policy or schema",
            ));
        }
        let (_, _, base) = self.provider_storage.live_provider_allocation(&binding)?;
        if !self.provider_storage_geometry_matches(
            &owner,
            &initialized.storage,
            base,
            binding.length,
        )? {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "resident reference changed its original allocation geometry",
            ));
        }
        let mut presentation = source.clone();
        presentation.structural_type = plan.carrier;
        presentation.qualifications.clear();
        presentation.projected_qualifications.clear();
        let (_, result_access) = self.reference_contract(result_type)?;
        Ok(AccessReference {
            storage: AccessStorage::Resident {
                carrier: plan.carrier,
                owner,
                binding,
            },
            presentation,
            access: result_access,
            selected_field: None,
            projection: Vec::new(),
            source: source.clone(),
        })
    }

    pub(crate) fn establish_access_reference(
        &mut self,
        operation: &Operation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let backing = self
            .resolve_reference_call_arguments(std::slice::from_ref(source))?
            .pop()
            .ok_or(malformed())?;
        if result.multiplicity != StructuralMultiplicity::Affine
            || !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || !result.claims.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        let (_, access) = self.reference_contract(result.structural_type)?;
        let terminal_psi::OperationKind::EstablishAccessReference { resident, .. } = operation.kind
        else {
            return Err(malformed());
        };
        let captured = if let Some(resident) = resident {
            self.capture_resident_reference(
                &backing,
                source.access,
                result.structural_type,
                resident,
            )?
        } else {
            let correspondence = terminal_semantics::access_reference_correspondence(
                &self.program.catalogs,
                backing.structural_type,
                result.structural_type,
                source.access,
            )
            .map_err(TerminalInterpretError::AccessReference)?;
            self.capture_access_ram_home(backing.clone(), access, correspondence)?
        };
        let carrier = TerminalStructuralValue::minted(
            self.local_structural_identities.allocate()?,
            result.structural_type,
            Vec::new(),
        );
        self.reference_referents.insert(
            StructuralRuntimePlace::from(&carrier),
            super::ReferenceReferent {
                placed: Some(captured),
                ..super::ReferenceReferent::from_view(backing)
            },
        )?;
        self.structural_values.insert(result.place, carrier)?;
        self.live_affine_frontier
            .insert(whole_path_discard(result.place, result.structural_type));
        Ok(())
    }
    pub(crate) fn project_access_presentation(
        &self,
        captured: &mut AccessReference,
        prefix: &[terminal_psi::StructuralPathSegment],
        presentation: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        self.validate_access_backing(captured)?;
        if !prefix.is_empty() {
            let plan = self
                .program
                .catalogs
                .access
                .access_view_plans
                .iter()
                .find(|plan| plan.carrier == captured.carrier())
                .ok_or(malformed())?;
            let (field, relative) = if let Some(slot) = captured.selected_field {
                (
                    plan.fields
                        .iter()
                        .find(|field| field.access_slot == slot)
                        .ok_or(malformed())?,
                    prefix,
                )
            } else {
                let Some((terminal_psi::StructuralPathSegment::Field(identity), relative)) =
                    prefix.split_first()
                else {
                    return Err(malformed());
                };
                (
                    plan.fields
                        .iter()
                        .find(|field| field.view_field == *identity)
                        .ok_or(malformed())?,
                    relative,
                )
            };
            let mut projection = captured.projection.clone();
            projection.extend_from_slice(relative);
            let selected = terminal_semantics::runtime_structural_path_tip(
                self.structural_types(),
                field.accessor,
                &projection,
            )
            .ok_or(malformed())?;
            if presentation.structural_type != selected.id {
                return Err(malformed());
            }
            captured.selected_field = Some(field.access_slot);
            captured.projection = projection;
        }
        captured.presentation = presentation.clone();
        Ok(())
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_access_boundary(
        &mut self,
        operation: &Operation,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        arguments: &[crate::boundary::values::TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
    ) -> Result<bool, TerminalInterpretError> {
        let program = std::sync::Arc::clone(&self.program);
        let mut operations = program
            .catalogs
            .access
            .access_view_plans
            .iter()
            .flat_map(|plan| {
                plan.fields.iter().flat_map(move |field| {
                    field
                        .operations
                        .iter()
                        .filter(move |accessor| accessor.boundary == declaration.id)
                        .map(move |accessor| (plan, field, accessor.kind))
                })
            });
        let Some((plan, field, kind)) = operations.next() else {
            return Ok(false);
        };
        if operations.next().is_some() {
            return Err(malformed());
        }
        let [argument] = structural_arguments else {
            return Err(malformed());
        };
        let (presentation, Some(ram)) = self.resolve_live_access_projection(argument)? else {
            return Ok(false);
        };
        self.validate_access_backing(&ram)?;
        let terminal_psi::OperationKind::BoundaryCall {
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        if !completion_receipts.is_empty() {
            return Err(malformed());
        }
        let required = match kind {
            terminal_psi::TerminalAccessorKind::Read => StructuralAccess::SharedBorrow,
            terminal_psi::TerminalAccessorKind::Write => StructuralAccess::MutableBorrow,
            terminal_psi::TerminalAccessorKind::Take => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "ordinary RAM does not establish destructive External supply",
                ));
            }
        };
        if argument.access != required
            || !super::access_covers(ram.access, required)
            || ram.carrier() != plan.carrier
            || ram.selected_field != Some(field.access_slot)
            || declaration
                .structural_parameters
                .first()
                .is_none_or(|parameter| presentation.structural_type != parameter.structural_type)
        {
            return Err(malformed());
        }
        crate::engine::custody::bind_structural_arguments(
            &declaration.structural_parameters,
            std::slice::from_ref(&presentation),
            self.account.as_ref(),
        )?;
        crate::engine::custody::validate_boundary_requirements(declaration, |index| {
            (index == 0).then_some(&presentation)
        })?;
        self.preflight_boundary_result(declaration, &operation.result)?;
        if kind == terminal_psi::TerminalAccessorKind::Write
            && (declaration.result != terminal_psi::BoundaryMachineResult::Unit
                || operation.result != terminal_psi::OperationResult::Unit)
        {
            return Err(malformed());
        }
        let returned = match &ram.storage {
            AccessStorage::Resident { binding, .. } => self.execute_provider_field(
                *binding,
                crate::storage::provider_storage::field_access::ProviderFieldContent::Resident,
                plan,
                field,
                &ram.projection,
                kind,
                ram.access,
                arguments,
            )?,
            AccessStorage::External {
                binding,
                compatibility,
                ..
            } => self.execute_provider_field(
                *binding,
                crate::storage::provider_storage::field_access::ProviderFieldContent::Borrowed(
                    compatibility,
                ),
                plan,
                field,
                &ram.projection,
                kind,
                ram.access,
                arguments,
            )?,
            AccessStorage::Ram {
                correspondence,
                byte_offset,
                home,
            } => {
                let source = correspondence
                    .fields
                    .iter()
                    .find(|source| source.access_slot == field.access_slot)
                    .ok_or(malformed())?;
                let selected_projection = if ram.projection.is_empty() {
                    terminal_semantics::ReferenceStorageProjection {
                        byte_offset: source.byte_offset,
                        logical_scalar: source.logical_scalar,
                        stored_scalar: source.stored_scalar,
                    }
                } else {
                    terminal_semantics::access_region_projection(
                        &program.catalogs.types.structural_types,
                        plan,
                        field,
                        &ram.projection,
                    )
                    .map_err(TerminalInterpretError::AccessReference)?
                };
                let width = u64::from(source.transfer_width_bits)
                    .checked_div(8)
                    .ok_or(malformed())?;
                if width == 0
                    || source.transfer_width_bits % 8 != 0
                    || selected_projection
                        .byte_offset
                        .checked_add(width)
                        .is_none_or(|end| end > correspondence.source_byte_length)
                    || byte_offset
                        .checked_add(selected_projection.byte_offset)
                        .is_none()
                {
                    return Err(malformed());
                }
                let StructuralTypeShape::Record { fields, .. } = &program
                    .structural_declaration(ram.source.structural_type)?
                    .shape
                else {
                    return Err(malformed());
                };
                let source_field = fields
                    .iter()
                    .find(|field| field.id == source.source_field)
                    .ok_or(malformed())?;
                let storage = if !ram.projection.is_empty() {
                    let AccessRamHome::Frame {
                        depth,
                        machine,
                        place,
                        allocation,
                    } = home
                    else {
                        return Err(malformed());
                    };
                    let mut path = ram.source.path[allocation.path.len()..].to_vec();
                    path.push(terminal_psi::StructuralPathSegment::Field(
                        source_field.identity,
                    ));
                    path.extend_from_slice(&ram.projection);
                    let (storage, scalar, _) = self.primitive_home_access(
                        crate::storage::primitive_storage::PrimitiveStorageHome::captured_frame(
                            *depth,
                            *machine,
                            *place,
                            allocation.structural_type,
                        ),
                        kind == terminal_psi::TerminalAccessorKind::Write,
                        &path,
                    )?;
                    if scalar != selected_projection.logical_scalar {
                        return Err(malformed());
                    }
                    storage
                } else {
                    let cell = StructuralScalarRuntimeField::member(
                        StructuralRuntimePlace::from(&ram.source),
                        source.source_field,
                    );
                    crate::storage::primitive_storage::PrimitiveStorage {
                        endpoint:
                            crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(
                                cell,
                            ),
                        encoding: Some(
                            crate::storage::primitive_storage::PrimitiveStorageEncoding {
                                source: source.stored_scalar,
                                view: source.stored_scalar,
                            },
                        ),
                    }
                };
                let value_type = if ram.projection.is_empty() {
                    source_field.field_type.clone()
                } else {
                    terminal_psi::StructuralFieldType::Scalar(selected_projection.logical_scalar)
                };
                let write = match (kind, arguments) {
                    (terminal_psi::TerminalAccessorKind::Read, []) => None,
                    (terminal_psi::TerminalAccessorKind::Write, [value])
                        if value.scalar_type() == source.logical_scalar
                            && value.satisfies_field(&value_type) =>
                    {
                        Some(value.clone())
                    }
                    _ => return Err(malformed()),
                };
                if write.is_some()
                    && (!ram.source.qualifications.is_empty()
                        || !ram.source.projected_qualifications.is_empty())
                {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "qualified RAM writes require source frame correspondence",
                    ));
                }
                if let Some(value) = write {
                    self.store_primitive_storage(
                        argument.place,
                        storage,
                        source.logical_scalar,
                        value,
                    )?;
                    crate::boundary::effects::results::TerminalEffectResult::Unit
                } else {
                    let value = self.read_primitive_storage(
                        argument.place,
                        storage,
                        source.logical_scalar,
                        source.logical_scalar,
                        false,
                    )?;
                    if !value.satisfies_field(&value_type) {
                        return Err(malformed());
                    }
                    crate::boundary::effects::results::TerminalEffectResult::Scalar(value)
                }
            }
        };
        self.commit_host_boundary_result(declaration, &operation.result, returned)?;
        self.effects
            .push(crate::boundary::effects::TerminalEffect::BoundaryCall {
                float_evaluation: self.float_evaluation,
                site: crate::TerminalEffectWait {
                    program: self.program.identity.clone(),
                    machine: self.current_machine,
                    block: self.current,
                    operation: operation.id,
                    boundary: declaration.id,
                },
                arguments: arguments.to_vec(),
                structural_arguments: vec![presentation],
                byte_sequence_arguments: vec![None],
                completion_receipts: Vec::new(),
                result: declaration.result.clone(),
            });
        Ok(true)
    }
}
