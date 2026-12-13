use super::*;

fn structural_type_index(
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<usize> {
    if let Some(probe) = usize::try_from(id.get())
        .ok()
        .and_then(|raw| raw.checked_sub(1))
        && structural_types
            .get(probe)
            .is_some_and(|decl| decl.id == id)
    {
        return Some(probe);
    }
    structural_types.iter().position(|decl| decl.id == id)
}

impl Program<'_> {
    /// Patch `StructuralRecordStorage::AccessView` / `Accessor` and field direct byte offsets
    /// onto `module.types.structural_types`.
    pub(crate) fn publish_access_view_storage(
        &self,
        diagnostic: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        if self.access_views.is_empty() {
            return Ok(());
        }
        let malformed = |detail| foreign(diagnostic, detail);
        for view in &self.access_views {
            let layout_size = view
                .placement
                .layout()
                .size
                .ok_or_else(|| malformed("access view placement lost its fixed byte size"))?;
            let layout_align = view.placement.layout().align;
            let carrier_index = structural_type_index(&module.types.structural_types, view.carrier)
                .ok_or_else(|| malformed("access view carrier is absent from structural types"))?;
            let carrier_decl = &mut module.types.structural_types[carrier_index];
            let StructuralTypeShape::Record { fields, storage } = &mut carrier_decl.shape else {
                return Err(malformed("access view carrier is not a record"));
            };
            *storage = StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                byte_size: layout_size,
                byte_alignment: layout_align,
            });
            if fields.len() > 16 && view.fields.len() > 2 {
                let capacity = fields.len().saturating_mul(2).max(32).next_power_of_two();
                let mask = capacity - 1;
                let mut field_slots: Vec<Option<usize>> = vec![None; capacity];
                let hasher = arena::BuildIndexHasher;
                for (field_index, row) in fields.iter().enumerate() {
                    use std::hash::BuildHasher;
                    let mut slot_position = (hasher.hash_one(row.id) as usize) & mask;
                    loop {
                        match field_slots[slot_position] {
                            None => {
                                field_slots[slot_position] = Some(field_index);
                                break;
                            }
                            Some(existing_index) if fields[existing_index].id == row.id => break,
                            Some(_) => {
                                slot_position = (slot_position + 1) & mask;
                            }
                        }
                    }
                }
                for field in &view.fields {
                    use std::hash::BuildHasher;
                    let mut slot_position = (hasher.hash_one(field.view_field_id) as usize) & mask;
                    let mut found_index = None;
                    while let Some(field_index) = field_slots[slot_position] {
                        if fields[field_index].id == field.view_field_id {
                            found_index = Some(field_index);
                            break;
                        }
                        slot_position = (slot_position + 1) & mask;
                    }
                    let field_index = found_index
                        .ok_or_else(|| malformed("access view field is absent from carrier"))?;
                    fields[field_index].storage = Some(AuthoredFieldStorage::Direct {
                        byte_offset: field.byte_offset,
                    });
                }
            } else {
                for field in &view.fields {
                    let target = fields
                        .iter_mut()
                        .find(|row| row.id == field.view_field_id)
                        .ok_or_else(|| malformed("access view field is absent from carrier"))?;
                    target.storage = Some(AuthoredFieldStorage::Direct {
                        byte_offset: field.byte_offset,
                    });
                }
            }
            for field in &view.fields {
                let accessor_index =
                    structural_type_index(&module.types.structural_types, field.accessor_leaf)
                        .ok_or_else(|| {
                            malformed("accessor leaf is absent from structural types")
                        })?;
                let accessor_decl = &mut module.types.structural_types[accessor_index];
                let StructuralTypeShape::Record { storage, .. } = &mut accessor_decl.shape else {
                    return Err(malformed("accessor leaf is not a record"));
                };
                *storage = StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                    byte_size: field.leaf_byte_size,
                    byte_alignment: 1,
                });
            }
        }
        Ok(())
    }

    /// Publish `TerminalAccessViewPlan` rows onto `module` before machine declarations
    /// derive static-reach operational contracts.
    pub(crate) fn publish_access_view_plans(&self, module: &mut TerminalModule) {
        if self.access_views.is_empty() {
            return;
        }
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        for view in &self.access_views {
            let policy_identity = identities.intern(&view.policy_identity);
            let policy_plan_machine_identity =
                identities.intern(&view.policy_plan_machine_identity);
            let schema_identity = identities.intern(&view.schema_identity);
            let view_identity = identities.intern(&view.view_identity);
            let mut fields = Vec::with_capacity(view.fields.len());
            for field in &view.fields {
                let schema_field = identities.intern(&field.schema_field_identity);
                let view_field = identities.intern(&field.view_field_identity);
                fields.push(TerminalAccessFieldPlan {
                    access_slot: field.access_slot,
                    schema_field,
                    view_field,
                    accessor: field.accessor,
                    operations: field.operations.clone(),
                });
            }
            module
                .access
                .access_view_plans
                .push(TerminalAccessViewPlan {
                    carrier: view.carrier,
                    schema: view.schema,
                    view_identity,
                    policy_identity,
                    policy_plan_machine_identity,
                    schema_identity,
                    placement: view.placement.clone(),
                    fields,
                });
        }
        module.identities = identities.build();
    }

    /// Publish sorted `TerminalAccessViewInput` rows onto `module` after machine declarations
    /// are attached.
    pub(crate) fn publish_access_view_inputs(
        &self,
        diagnostic: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        if self.access_views.is_empty() || module.access.access_view_plans.is_empty() {
            return Ok(());
        }
        let malformed = |detail| foreign(diagnostic, detail);
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let result = (|| {
            // Collect TerminalAccessViewInput rows for every machine formal borrowing an AccessView.
            let mut inputs = Vec::new();
            for machine in &module.machines {
                let Some(declaration) = &machine.declaration else {
                    continue;
                };
                if !machine.structural_parameters.iter().any(|parameter| {
                    parameter.access != StructuralAccess::Owned
                        && module
                            .access
                            .access_view_plans
                            .iter()
                            .any(|plan| plan.carrier == parameter.structural_type)
                }) {
                    continue;
                }
                let machine_symbol = self.symbols.get(machine.id).copied();
                let source_params = machine_symbol
                    .and_then(|sym| self.typed.machine_by_symbol(sym))
                    .and_then(|m| self.typed.machine_states(m).first())
                    .map(|state| self.typed.state_parameters(state));

                // Map runtime structural parameter position back to source formal position.
                let sig_borrowed: Vec<_> = self
                    .signatures
                    .get(machine.id)
                    .map(|sig| {
                        sig.parameters
                            .iter()
                            .enumerate()
                            .filter(|(pos, ty)| {
                                !sig.erased.contains(pos)
                                    && (matches!(ty, ValueType::Record(..))
                                        || sig.borrowed.iter().any(|b| b.position == *pos))
                            })
                            .map(|(pos, _)| pos)
                            .collect()
                    })
                    .unwrap_or_default();

                for (runtime_position, parameter) in
                    machine.structural_parameters.iter().enumerate()
                {
                    if parameter.access == StructuralAccess::Owned {
                        continue;
                    }
                    let Some(plan) = module
                        .access
                        .access_view_plans
                        .iter()
                        .find(|plan| plan.carrier == parameter.structural_type)
                    else {
                        continue;
                    };
                    let carrier_index = structural_type_index(
                        &module.types.structural_types,
                        parameter.structural_type,
                    )
                    .ok_or_else(|| malformed("access view input carrier is missing"))?;
                    let carrier_decl = &module.types.structural_types[carrier_index];
                    let source_pos = sig_borrowed
                        .get(runtime_position)
                        .copied()
                        .unwrap_or(runtime_position);
                    let source_param = source_params.and_then(|params| params.get(source_pos));
                    let source_param_text = source_param
                        .map(|p| {
                            self.typed
                                .normalized_hermetic_symbol_identity(p.symbol)
                                .unwrap_or_else(|_| self.typed.symbols.name(p.symbol).to_owned())
                        })
                        .unwrap_or_else(|| format!("param#{source_pos}"));
                    let source_parameter_identity = identities.intern(&source_param_text);
                    inputs.push(TerminalAccessViewInput {
                        machine: machine.id,
                        position: u32::try_from(source_pos)
                            .map_err(|_| malformed("access view input position overflow"))?,
                        runtime_position: u32::try_from(runtime_position)
                            .map_err(|_| malformed("access view runtime position overflow"))?,
                        carrier_identity: carrier_decl.identity,
                        source_machine_identity: declaration.machine.identity(),
                        source_state_identity: declaration.state.identity(),
                        source_parameter_identity,
                        access: parameter.access,
                        binding_is_const: source_param.is_some_and(|p| p.is_const),
                        binding_is_mutable: source_param.is_some_and(|p| p.is_mutable),
                        view_identity: plan.view_identity,
                        policy_identity: plan.policy_identity,
                        policy_plan_machine_identity: plan.policy_plan_machine_identity,
                        schema_identity: plan.schema_identity,
                        placement_report_fingerprint: plan
                            .placement
                            .identity()
                            .compatibility_fingerprint(),
                        placement_commitment: plan.placement.content_interpretation().commitment(),
                    });
                }
            }
            if inputs.len() > 1 {
                inputs.sort_unstable_by_key(|row| (row.machine, row.runtime_position));
            }
            module.access.access_view_inputs = inputs;
            Ok(())
        })();
        module.identities = identities.build();
        result
    }

    /// Records a specialized `PlacementLifecycle` boundary (`view_from_profile`,
    /// `view_mut_from_profile`, `initialize_from_profile`, `extract_resident`) with
    /// its placement, extent/profile types, and `Role`.
    pub(in crate::read) fn record_access_lifecycle(
        &mut self,
        context: MachineId,
        boundary: BoundaryMachineId,
        target: SymbolHandle,
        signature: &Signature,
    ) -> Checked<()> {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        use language_core::sealed_intrinsics::{
            PlacementContent, PlacementOperation, SealedIntrinsic,
        };
        use terminal_psi::TerminalAccessLifecycleOperation;

        if self
            .access_lifecycles
            .iter()
            .any(|row| row.boundary == boundary)
        {
            return Ok(());
        }
        let Some(SealedIntrinsic::PlacementLifecycle {
            operation: placement_op,
            content,
        }) = self.typed.sealed_callable(target)
        else {
            return Err(foreign(
                context,
                "access lifecycle lost its sealed declaration",
            ));
        };
        let operation = match placement_op {
            PlacementOperation::View => TerminalAccessLifecycleOperation::View,
            PlacementOperation::Initialize => TerminalAccessLifecycleOperation::Initialize,
            PlacementOperation::MoveOut => TerminalAccessLifecycleOperation::MoveOut,
            PlacementOperation::Relocate => TerminalAccessLifecycleOperation::Relocate,
        };
        let instantiation = self
            .typed
            .machine_instantiation(target)
            .map_err(|reason| foreign(context, reason))?
            .ok_or_else(|| foreign(context, "access lifecycle lost its specialization receipt"))?;
        let template_symbol = instantiation.template();
        let template_machine = self
            .typed
            .machine(template_symbol)
            .ok_or_else(|| foreign(context, "access lifecycle lost its template declaration"))?;
        let type_params = self.typed.machine_type_parameters(template_machine);
        let bindings = self
            .typed
            .expression_table
            .static_machine_application_bindings(instantiation.binding_application());
        let bound_type =
            |param: SymbolHandle| -> Option<crate::source_state::types::TypeReferenceHandle> {
                bindings.iter().find_map(|binding| match binding.value {
                    StaticMachineBindingValue::Type(reference) if binding.parameter == param => {
                        Some(reference)
                    }
                    _ => None,
                })
            };
        let source = SourceOrigin::of(
            self.typed
                .symbols
                .symbol_source_span(target)
                .unwrap_or_default(),
        );

        let profile_param_index = match operation {
            TerminalAccessLifecycleOperation::Initialize => 2,
            TerminalAccessLifecycleOperation::MoveOut | TerminalAccessLifecycleOperation::View => 1,
            TerminalAccessLifecycleOperation::Relocate => 2,
        };
        let Some(ValueType::Record(profile_carrier, _, _)) =
            signature.parameters.get(profile_param_index).copied()
        else {
            return Err(foreign(
                context,
                "access lifecycle lost its ResourceProfile carrier",
            ));
        };

        let (lifecycle_target, role_refs) = match content {
            PlacementContent::Resident => {
                let (view_index, role_ref) = match operation {
                    TerminalAccessLifecycleOperation::View => {
                        let Some([view_param, role_param]) = type_params.as_array() else {
                            return Err(foreign(
                                context,
                                "borrowed access lifecycle lost its View and Role binders",
                            ));
                        };
                        let (Some(view_ref), Some(role_ref)) =
                            (bound_type(view_param.symbol), bound_type(role_param.symbol))
                        else {
                            return Err(foreign(
                                context,
                                "borrowed access lifecycle needs concrete View and Role arguments",
                            ));
                        };
                        let view_value = self.value_type(context, view_ref)?;
                        let ValueType::Record(view_carrier, _, _) = view_value else {
                            return Err(crate::reject(
                                context,
                                source,
                                "borrowed placement View argument must name a placed access view",
                            ));
                        };
                        let view_index = self
                            .access_views
                            .iter()
                            .position(|view| view.carrier == view_carrier)
                            .ok_or_else(|| {
                                crate::reject(
                                    context,
                                    source,
                                    "borrowed placement View argument must name a LayoutStorage type qualified by an observation-backed access policy",
                                )
                            })?;
                        (view_index, role_ref)
                    }
                    TerminalAccessLifecycleOperation::Initialize
                    | TerminalAccessLifecycleOperation::MoveOut => {
                        let Some([placement_param, schema_param, storage_param, role_param]) =
                            type_params.as_array()
                        else {
                            return Err(foreign(
                                context,
                                "resident access lifecycle lost its P, T, Storage, and Role binders",
                            ));
                        };
                        let (Some(p_ref), Some(t_ref), Some(storage_ref), Some(role_ref)) = (
                            bound_type(placement_param.symbol),
                            bound_type(schema_param.symbol),
                            bound_type(storage_param.symbol),
                            bound_type(role_param.symbol),
                        ) else {
                            return Err(foreign(
                                context,
                                "resident access lifecycle needs concrete P, T, Storage, and Role arguments",
                            ));
                        };
                        let Some(layout_args) = self.typed.layout_storage_arguments(storage_ref)
                        else {
                            return Err(crate::reject(
                                context,
                                source,
                                format!(
                                    "resident placement requires LayoutStorage<T, Layout> for its storage argument, but `{}` is an ordinary value type",
                                    self.typed.display_type_reference(storage_ref)
                                ),
                            ));
                        };
                        if self
                            .typed
                            .normalized_type_identity(layout_args.semantic_type)
                            != self.typed.normalized_type_identity(t_ref)
                        {
                            return Err(crate::reject(
                                context,
                                source,
                                format!(
                                    "resident placement storage represents `{}`, but the operation requires `{}`",
                                    self.typed.display_type_reference(layout_args.semantic_type),
                                    self.typed.display_type_reference(t_ref)
                                ),
                            ));
                        }
                        let p_value = self.value_type(context, p_ref)?;
                        let t_value = self.value_type(context, t_ref)?;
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
                                "resident placement index P must qualify the semantic type T",
                            ));
                        }
                        let storage_value = self.value_type(context, storage_ref)?;
                        let view_value = self
                            .try_placed_access_view(
                                context,
                                storage_value,
                                p_value.qualification(),
                                Regions::NONE,
                            )?
                            .ok_or_else(|| {
                                crate::reject(
                                    context,
                                    source,
                                    "resident placement index P must carry an evaluated observation-backed access policy",
                                )
                            })?;
                        let ValueType::Record(view_carrier, _, _) = view_value else {
                            return Err(foreign(
                                context,
                                "resident placement view did not form a record carrier",
                            ));
                        };
                        let view_index = self
                            .access_views
                            .iter()
                            .position(|view| view.carrier == view_carrier)
                            .ok_or_else(|| {
                                foreign(context, "resident placement lost its access view")
                            })?;
                        (view_index, role_ref)
                    }
                    TerminalAccessLifecycleOperation::Relocate => {
                        return Err(foreign(
                            context,
                            "run relocation lifecycle is outside resident placement",
                        ));
                    }
                };
                let Some(ValueType::Record(extent_carrier, _, _)) =
                    signature.parameters.first().copied()
                else {
                    return Err(foreign(context, "access lifecycle lost its Extent carrier"));
                };
                (
                    ReadAccessLifecycleTarget::Resident {
                        view_index,
                        extent_carrier,
                    },
                    vec![role_ref],
                )
            }
            PlacementContent::Run => {
                let (p_ref, t_ref, role_refs) = match operation {
                    TerminalAccessLifecycleOperation::Initialize
                    | TerminalAccessLifecycleOperation::MoveOut => {
                        let Some([placement_param, schema_param, role_param]) =
                            type_params.as_array()
                        else {
                            return Err(foreign(
                                context,
                                "run access lifecycle lost its P, T, and Role binders",
                            ));
                        };
                        let (Some(p_ref), Some(t_ref), Some(role_ref)) = (
                            bound_type(placement_param.symbol),
                            bound_type(schema_param.symbol),
                            bound_type(role_param.symbol),
                        ) else {
                            return Err(foreign(
                                context,
                                "run access lifecycle needs concrete P, T, and Role arguments",
                            ));
                        };
                        (p_ref, t_ref, vec![role_ref])
                    }
                    TerminalAccessLifecycleOperation::Relocate => {
                        let Some(
                            [
                                placement_param,
                                schema_param,
                                source_role_param,
                                destination_role_param,
                            ],
                        ) = type_params.as_array()
                        else {
                            return Err(foreign(
                                context,
                                "run relocation lifecycle lost its P, T, SourceRole, and DestinationRole binders",
                            ));
                        };
                        let (
                            Some(p_ref),
                            Some(t_ref),
                            Some(source_role_ref),
                            Some(destination_role_ref),
                        ) = (
                            bound_type(placement_param.symbol),
                            bound_type(schema_param.symbol),
                            bound_type(source_role_param.symbol),
                            bound_type(destination_role_param.symbol),
                        )
                        else {
                            return Err(foreign(
                                context,
                                "run relocation lifecycle needs concrete P, T, SourceRole, and DestinationRole arguments",
                            ));
                        };
                        (p_ref, t_ref, vec![source_role_ref, destination_role_ref])
                    }
                    TerminalAccessLifecycleOperation::View => {
                        return Err(foreign(
                            context,
                            "borrowed view lifecycle is outside typed run placement",
                        ));
                    }
                };
                let p_value = self.value_type(context, p_ref)?;
                let t_value = self.value_type(context, t_ref)?;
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
                        "run placement index P must qualify the semantic type T",
                    ));
                }
                let ValueType::Record(schema, _, _) = t_value else {
                    return Err(crate::reject(
                        context,
                        source,
                        format!(
                            "run placement requires a record element type, but `{}` is not a record",
                            self.typed.display_type_reference(t_ref)
                        ),
                    ));
                };
                let p_display = self.typed.display_type_reference(p_ref);
                let t_display = self.typed.display_type_reference(t_ref);
                (
                    ReadAccessLifecycleTarget::Run {
                        schema,
                        schema_identity: format!("run-schema:{t_display}"),
                        policy_identity: format!("run-placement:{p_display}"),
                        policy_plan_machine_identity: format!("run-placement-plan:{p_display}"),
                    },
                    role_refs,
                )
            }
        };
        let role_identities = role_refs
            .into_iter()
            .map(|role_ref| self.typed.normalized_type_identity(role_ref))
            .collect();
        self.access_lifecycles.push(ReadAccessLifecycle {
            boundary,
            operation,
            target: lifecycle_target,
            profile_carrier,
            role_identities,
        });
        Ok(())
    }

    /// Publish `TerminalAccessLifecyclePlan` entries onto `module.access.access_lifecycle_plans`
    /// after boundaries, domains, and access view plans have been published.
    pub(crate) fn publish_access_lifecycles(
        &self,
        machine: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        use terminal_psi::{
            BoundaryMachineResult, StructuralPathQualification, StructuralPathSegment,
            TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
            TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessProfileRequirement,
            TerminalAccessStorage,
        };

        if self.access_lifecycles.is_empty() {
            return Ok(());
        }
        let malformed = |detail: &'static str| foreign(machine, detail);
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let result = (|| -> Checked<()> {
            let mut plans = Vec::with_capacity(self.access_lifecycles.len());
            for lifecycle in &self.access_lifecycles {
                let boundary_decl = module
                    .boundary_machine(lifecycle.boundary)
                    .ok_or_else(|| malformed("access lifecycle boundary was not published"))?;
                let mut profile_requirements = Vec::with_capacity(lifecycle.role_identities.len());
                for role_identity in &lifecycle.role_identities {
                    // Locate the exact `ResourceProfileSupply::<Role>::profile` boundary for this Role.
                    let mut supply_matches =
                        self.boundaries.rows.iter().filter_map(|(supply_id, row)| {
                            if row.kind != BoundaryRequirementKind::Trait {
                                return None;
                            }
                            let closed = self.typed.closed_requirement_application(row.source)?;
                            let (trait_def, method_sig) =
                                self.typed.trait_machine_signature(closed.template)?;
                            if trait_def.name.as_str() != "ResourceProfileSupply"
                                || method_sig.name.as_str() != "profile"
                            {
                                return None;
                            }
                            let is_core_layout = self
                                .typed
                                .symbols
                                .symbol_source_span(trait_def.symbol)
                                .and_then(|span| self.typed.symbols.bundled_core_file(span))
                                == Some(language_core::bundled_files::BundledFile::CoreLayout);
                            if !is_core_layout {
                                return None;
                            }
                            let [role_arg] = closed.trait_arguments else {
                                return None;
                            };
                            (self.typed.normalized_type_identity(*role_arg) == *role_identity)
                                .then_some(supply_id)
                        });
                    let supply_id = match (supply_matches.next(), supply_matches.next()) {
                        (Some(id), None) => id,
                        (None, _) => {
                            return Err(malformed(
                                "access lifecycle has no published ResourceProfileSupply::<Role>::profile boundary",
                            ));
                        }
                        (Some(_), Some(_)) => {
                            return Err(malformed(
                                "access lifecycle matched multiple ResourceProfileSupply::<Role>::profile boundaries",
                            ));
                        }
                    };
                    let supply_decl = module
                        .boundary_machine(supply_id)
                        .ok_or_else(|| malformed("profile supply boundary was not published"))?;
                    profile_requirements.push(TerminalAccessProfileRequirement {
                        boundary: supply_id,
                        owner: supply_decl.owner.clone(),
                        callable: supply_decl.identity,
                    });
                }

                match &lifecycle.target {
                    ReadAccessLifecycleTarget::Resident {
                        view_index,
                        extent_carrier,
                    } => {
                        let view = &self.access_views[*view_index];
                        let storage_param =
                            boundary_decl.structural_parameters.first().ok_or_else(|| {
                                malformed("access lifecycle lost its extent parameter")
                            })?;
                        let (granted, vacant, resident) = match lifecycle.operation {
                            TerminalAccessLifecycleOperation::View => {
                                let [granted] = storage_param.qualifications.as_slice() else {
                                    return Err(malformed(
                                        "borrowed placement extent must carry exactly Extent::Granted",
                                    ));
                                };
                                (*granted, None, None)
                            }
                            TerminalAccessLifecycleOperation::Initialize
                            | TerminalAccessLifecycleOperation::MoveOut => {
                                let BoundaryMachineResult::Structural(result_decl) =
                                    &boundary_decl.result
                                else {
                                    return Err(malformed(
                                        "resident lifecycle must return an owned structural outcome",
                                    ));
                                };
                                let result_type = module
                                    .structural_type(result_decl.structural_type)
                                    .ok_or_else(|| {
                                        malformed("resident lifecycle outcome type is absent")
                                    })?;
                                let StructuralTypeShape::Sum { cases } = &result_type.shape else {
                                    return Err(malformed(
                                        "resident lifecycle outcome is not a sum",
                                    ));
                                };
                                let ready_case = cases.first().ok_or_else(|| {
                                    malformed("resident lifecycle outcome has no case")
                                })?;
                                let ready_field = ready_case.fields.first().ok_or_else(|| {
                                    malformed("resident lifecycle outcome case has no extent field")
                                })?;
                                let (ready_domains, _) = StructuralPathQualification::select(
                                    &result_decl.qualifications,
                                    &result_decl.projected_qualifications,
                                    &[
                                        StructuralPathSegment::Case(ready_case.id),
                                        StructuralPathSegment::Field(ready_field.identity),
                                    ],
                                );
                                let shared: Vec<_> = storage_param
                                    .qualifications
                                    .iter()
                                    .copied()
                                    .filter(|domain| ready_domains.contains(domain))
                                    .collect();
                                let [granted] = shared.as_slice() else {
                                    return Err(malformed(
                                        "resident lifecycle extent lost its unique shared Granted domain",
                                    ));
                                };
                                let input_other: Vec<_> = storage_param
                                    .qualifications
                                    .iter()
                                    .copied()
                                    .filter(|domain| *domain != *granted)
                                    .collect();
                                let output_other: Vec<_> = ready_domains
                                    .iter()
                                    .copied()
                                    .filter(|domain| *domain != *granted)
                                    .collect();
                                let ([input_other], [output_other]) =
                                    (input_other.as_slice(), output_other.as_slice())
                                else {
                                    return Err(malformed(
                                        "resident lifecycle extent must transition between Vacant and Resident",
                                    ));
                                };
                                if lifecycle.operation
                                    == TerminalAccessLifecycleOperation::Initialize
                                {
                                    (*granted, Some(*input_other), Some(*output_other))
                                } else {
                                    (*granted, Some(*output_other), Some(*input_other))
                                }
                            }
                            TerminalAccessLifecycleOperation::Relocate => {
                                return Err(malformed(
                                    "run relocation is not supported in resident lifecycles",
                                ));
                            }
                        };
                        let (base, length) =
                            self.extent_geometry_fields(machine, *extent_carrier)?;
                        let policy_identity = identities.intern(&view.policy_identity);
                        let policy_plan_machine_identity =
                            identities.intern(&view.policy_plan_machine_identity);
                        let schema_identity = identities.intern(&view.schema_identity);
                        plans.push(TerminalAccessLifecyclePlan {
                            boundary: lifecycle.boundary,
                            target: None,
                            operation: lifecycle.operation,
                            execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                                profile_type: Some(lifecycle.profile_carrier),
                                profile_requirements,
                            },
                            storage: TerminalAccessStorage {
                                carrier: *extent_carrier,
                                owner: TerminalAccessOwner::Extent,
                                base,
                                length,
                                granted,
                                vacant,
                                resident,
                            },
                            schema: view.schema,
                            image_fields: view.image_fields.clone(),
                            policy_identity,
                            policy_plan_machine_identity,
                            schema_identity,
                            placement: view.placement.clone(),
                        });
                    }
                    ReadAccessLifecycleTarget::Run {
                        schema,
                        schema_identity,
                        policy_identity,
                        policy_plan_machine_identity,
                    } => {
                        let (run_carrier, extent_carrier, granted, vacant, live, singleton) =
                            match lifecycle.operation {
                                TerminalAccessLifecycleOperation::Initialize => {
                                    let storage_param = boundary_decl
                                        .structural_parameters
                                        .first()
                                        .ok_or_else(|| {
                                            malformed("run initialization lost its extent input")
                                        })?;
                                    let extent_carrier = storage_param.structural_type;
                                    let BoundaryMachineResult::Structural(result_decl) =
                                        &boundary_decl.result
                                    else {
                                        return Err(malformed(
                                            "run initialization must return an owned structural outcome",
                                        ));
                                    };
                                    let result_type = module
                                        .structural_type(result_decl.structural_type)
                                        .ok_or_else(|| {
                                            malformed("run initialization outcome type is absent")
                                        })?;
                                    let StructuralTypeShape::Sum { cases } = &result_type.shape
                                    else {
                                        return Err(malformed(
                                            "run initialization outcome is not a sum",
                                        ));
                                    };
                                    let ready_case = cases.first().ok_or_else(|| {
                                        malformed("run initialization outcome has no Ready case")
                                    })?;
                                    let view_field =
                                        ready_case.fields.first().ok_or_else(|| {
                                            malformed(
                                                "run initialization Ready case has no view field",
                                            )
                                        })?;
                                    let run_carrier =
                                        view_field.field_type.as_structural().ok_or_else(|| {
                                            malformed("run initialization view is not a Run record")
                                        })?;
                                    let (run_storage_field_ident, _) = run_record_field_identities(
                                        module,
                                        run_carrier,
                                        extent_carrier,
                                    )
                                    .ok_or_else(|| {
                                        malformed("run initialization lost its Run fields")
                                    })?;
                                    let (view_domains, _) = StructuralPathQualification::select(
                                        &result_decl.qualifications,
                                        &result_decl.projected_qualifications,
                                        &[
                                            StructuralPathSegment::Case(ready_case.id),
                                            StructuralPathSegment::Field(view_field.identity),
                                        ],
                                    );
                                    let (storage_domains, _) = StructuralPathQualification::select(
                                        &result_decl.qualifications,
                                        &result_decl.projected_qualifications,
                                        &[
                                            StructuralPathSegment::Case(ready_case.id),
                                            StructuralPathSegment::Field(view_field.identity),
                                            StructuralPathSegment::Field(run_storage_field_ident),
                                        ],
                                    );
                                    let [granted] = storage_domains.as_slice() else {
                                        return Err(malformed(
                                            "run initialization lost its unique Granted domain",
                                        ));
                                    };
                                    let input_vacant: Vec<_> = storage_param
                                        .qualifications
                                        .iter()
                                        .copied()
                                        .filter(|domain| *domain != *granted)
                                        .collect();
                                    let [vacant] = input_vacant.as_slice() else {
                                        return Err(malformed(
                                            "run initialization lost its unique Vacant domain",
                                        ));
                                    };
                                    let (live, singleton) =
                                        classify_run_init_domains(module, run_carrier, &view_domains)
                                            .ok_or_else(|| {
                                                malformed(
                                                    "run initialization Ready view must carry Live and Singleton domains",
                                                )
                                            })?;
                                    (
                                        run_carrier,
                                        extent_carrier,
                                        *granted,
                                        *vacant,
                                        live,
                                        Some(singleton),
                                    )
                                }
                                TerminalAccessLifecycleOperation::MoveOut => {
                                    let run_param =
                                        boundary_decl.structural_parameters.first().ok_or_else(
                                            || malformed("run extraction lost its Run input"),
                                        )?;
                                    let run_carrier = run_param.structural_type;
                                    let [live] = run_param.qualifications.as_slice() else {
                                        return Err(malformed(
                                            "run extraction input must carry exactly Run::Live",
                                        ));
                                    };
                                    let BoundaryMachineResult::Structural(result_decl) =
                                        &boundary_decl.result
                                    else {
                                        return Err(malformed(
                                            "run extraction must return an owned structural outcome",
                                        ));
                                    };
                                    let result_type = module
                                        .structural_type(result_decl.structural_type)
                                        .ok_or_else(|| {
                                            malformed("run extraction outcome type is absent")
                                        })?;
                                    let StructuralTypeShape::Sum { cases } = &result_type.shape
                                    else {
                                        return Err(malformed(
                                            "run extraction outcome is not a sum",
                                        ));
                                    };
                                    let moved_case = cases.first().ok_or_else(|| {
                                        malformed("run extraction outcome has no Moved case")
                                    })?;
                                    let storage_field =
                                        moved_case.fields.first().ok_or_else(|| {
                                            malformed(
                                                "run extraction Moved case has no storage field",
                                            )
                                        })?;
                                    let extent_carrier = storage_field
                                        .field_type
                                        .as_structural()
                                        .ok_or_else(|| {
                                        malformed("run extraction storage is not an Extent record")
                                    })?;
                                    let (run_storage_field_ident, _) = run_record_field_identities(
                                        module,
                                        run_carrier,
                                        extent_carrier,
                                    )
                                    .ok_or_else(|| {
                                        malformed("run extraction lost its Run fields")
                                    })?;
                                    let (in_storage_domains, _) =
                                        StructuralPathQualification::select(
                                            &run_param.qualifications,
                                            &run_param.projected_qualifications,
                                            &[StructuralPathSegment::Field(
                                                run_storage_field_ident,
                                            )],
                                        );
                                    let [granted] = in_storage_domains.as_slice() else {
                                        return Err(malformed(
                                            "run extraction lost its unique Granted domain",
                                        ));
                                    };
                                    let (out_storage_domains, _) =
                                        StructuralPathQualification::select(
                                            &result_decl.qualifications,
                                            &result_decl.projected_qualifications,
                                            &[
                                                StructuralPathSegment::Case(moved_case.id),
                                                StructuralPathSegment::Field(
                                                    storage_field.identity,
                                                ),
                                            ],
                                        );
                                    let out_vacant: Vec<_> = out_storage_domains
                                        .iter()
                                        .copied()
                                        .filter(|domain| *domain != *granted)
                                        .collect();
                                    let [vacant] = out_vacant.as_slice() else {
                                        return Err(malformed(
                                            "run extraction lost its unique Vacant domain",
                                        ));
                                    };
                                    (run_carrier, extent_carrier, *granted, *vacant, *live, None)
                                }
                                TerminalAccessLifecycleOperation::Relocate => {
                                    let [run_param, dest_param, _, _] =
                                        boundary_decl.structural_parameters.as_slice()
                                    else {
                                        return Err(malformed(
                                            "run relocation lost its four structural parameters",
                                        ));
                                    };
                                    let run_carrier = run_param.structural_type;
                                    let extent_carrier = dest_param.structural_type;
                                    let [live] = run_param.qualifications.as_slice() else {
                                        return Err(malformed(
                                            "run relocation source must carry exactly Run::Live",
                                        ));
                                    };
                                    let (run_storage_field_ident, _) = run_record_field_identities(
                                        module,
                                        run_carrier,
                                        extent_carrier,
                                    )
                                    .ok_or_else(|| {
                                        malformed("run relocation lost its Run fields")
                                    })?;
                                    let (in_storage_domains, _) =
                                        StructuralPathQualification::select(
                                            &run_param.qualifications,
                                            &run_param.projected_qualifications,
                                            &[StructuralPathSegment::Field(
                                                run_storage_field_ident,
                                            )],
                                        );
                                    let [granted] = in_storage_domains.as_slice() else {
                                        return Err(malformed(
                                            "run relocation lost its unique Granted domain",
                                        ));
                                    };
                                    let dest_vacant: Vec<_> = dest_param
                                        .qualifications
                                        .iter()
                                        .copied()
                                        .filter(|domain| *domain != *granted)
                                        .collect();
                                    let [vacant] = dest_vacant.as_slice() else {
                                        return Err(malformed(
                                            "run relocation destination lost its unique Vacant domain",
                                        ));
                                    };
                                    (run_carrier, extent_carrier, *granted, *vacant, *live, None)
                                }
                                TerminalAccessLifecycleOperation::View => {
                                    return Err(malformed(
                                        "borrowed view is not supported in typed run lifecycles",
                                    ));
                                }
                            };
                        let (run_storage_field, run_count_field) =
                            run_record_field_ids(module, run_carrier, extent_carrier)
                                .ok_or_else(|| malformed("run lifecycle lost its Run fields"))?;
                        let (base, length) =
                            self.extent_geometry_fields(machine, extent_carrier)?;
                        let policy_identity = identities.intern(policy_identity);
                        let policy_plan_machine_identity =
                            identities.intern(policy_plan_machine_identity);
                        let schema_identity = identities.intern(schema_identity);
                        let storage = TerminalAccessStorage {
                            carrier: extent_carrier,
                            owner: TerminalAccessOwner::Run {
                                carrier: run_carrier,
                                storage: run_storage_field,
                                count: run_count_field,
                                singleton,
                            },
                            base,
                            length,
                            granted,
                            vacant: Some(vacant),
                            resident: Some(live),
                        };
                        let realizations = build_native_run_placements(
                            module,
                            &identities,
                            *schema,
                        )
                        .map_err(|error| match error {
                            NativeRunError::Unsupported(detail) => {
                                refuse(machine, Construct::Machine, Unserved::Declaration(detail))
                            }
                            NativeRunError::Malformed(detail) => malformed(detail),
                        })?;
                        for (target_input, image_fields, placement) in realizations {
                            plans.push(TerminalAccessLifecyclePlan {
                                boundary: lifecycle.boundary,
                                target: target_input,
                                operation: lifecycle.operation,
                                execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                                    profile_type: Some(lifecycle.profile_carrier),
                                    profile_requirements: profile_requirements.clone(),
                                },
                                storage: storage.clone(),
                                schema: *schema,
                                image_fields,
                                policy_identity,
                                policy_plan_machine_identity,
                                schema_identity,
                                placement,
                            });
                        }
                    }
                }
            }
            plans.sort_unstable_by(|left, right| {
                (
                    left.boundary,
                    left.target.as_ref().map(|target| target.target.as_str()),
                )
                    .cmp(&(
                        right.boundary,
                        right.target.as_ref().map(|target| target.target.as_str()),
                    ))
            });
            module.access.access_lifecycle_plans = plans;
            Ok(())
        })();
        module.identities = identities.build();
        result
    }
}

fn run_record_field_ids(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    extent_carrier: StructuralTypeId,
) -> Option<(StructuralFieldId, StructuralFieldId)> {
    let StructuralTypeShape::Record { fields, .. } = &module.structural_type(run_carrier)?.shape
    else {
        return None;
    };
    let storage = fields.iter().find(|field| {
        !field.relevance.is_erased() && field.field_type.as_structural() == Some(extent_carrier)
    })?;
    let count = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                })
    })?;
    Some((storage.id, count.id))
}

fn run_record_field_identities(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    extent_carrier: StructuralTypeId,
) -> Option<(
    terminal_psi::TerminalIdentityIndex,
    terminal_psi::TerminalIdentityIndex,
)> {
    let StructuralTypeShape::Record { fields, .. } = &module.structural_type(run_carrier)?.shape
    else {
        return None;
    };
    let storage = fields.iter().find(|field| {
        !field.relevance.is_erased() && field.field_type.as_structural() == Some(extent_carrier)
    })?;
    let count = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                })
    })?;
    Some((storage.identity, count.identity))
}

fn classify_run_init_domains(
    module: &TerminalModule,
    run_carrier: StructuralTypeId,
    domains: &[semantic_vocabulary::StructuralDomainId],
) -> Option<(
    semantic_vocabulary::StructuralDomainId,
    semantic_vocabulary::StructuralDomainId,
)> {
    let [first, second] = domains else {
        return None;
    };
    let is_singleton = |id: semantic_vocabulary::StructuralDomainId| {
        module
            .types
            .structural_domains
            .iter()
            .find(|domain| domain.id == id && domain.carrier == run_carrier)
            .is_some_and(|domain| {
                domain.establishment_routes.is_none() && domain.predicate.is_some()
            })
    };
    match (is_singleton(*first), is_singleton(*second)) {
        (false, true) => Some((*first, *second)),
        (true, false) => Some((*second, *first)),
        _ => None,
    }
}

pub(super) enum NativeRunError {
    Unsupported(&'static str),
    Malformed(&'static str),
}

pub(super) fn build_native_run_placements(
    module: &TerminalModule,
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    schema: StructuralTypeId,
) -> Result<
    Vec<(
        Option<terminal_psi::TargetLayoutInput>,
        Vec<StructuralFieldId>,
        ValidatedPlacement,
    )>,
    NativeRunError,
> {
    match build_native_run_placement_for_target(module, identities, schema, None) {
        Ok((image_fields, placement)) => Ok(vec![(None, image_fields, placement)]),
        Err(NativeAccessError::NeedsTarget) => {
            const HOSTED_TARGETS: [&str; 7] = [
                "linux_arm64",
                "linux_x86_64",
                "macos_arm64",
                "macos_x86_64",
                "uefi_x86_64",
                "windows_arm64",
                "windows_x86_64",
            ];
            let mut results = Vec::with_capacity(HOSTED_TARGETS.len());
            for target_name in HOSTED_TARGETS {
                let input = terminal_psi::TargetLayoutInput {
                    target: target_name.to_owned(),
                    pointer_size: 8,
                    pointer_alignment: 8,
                    case_tag_size: 4,
                    case_tag_alignment: 4,
                    little_endian: true,
                };
                let (image_fields, placement) =
                    build_native_run_placement_for_target(module, identities, schema, Some(&input))
                        .map_err(|error| match error {
                            NativeAccessError::Unsupported(detail) => {
                                NativeRunError::Unsupported(detail)
                            }
                            NativeAccessError::Malformed(detail) => {
                                NativeRunError::Malformed(detail)
                            }
                            NativeAccessError::NeedsTarget => NativeRunError::Malformed(
                                "run placement could not derive target layout",
                            ),
                        })?;
                results.push((Some(input), image_fields, placement));
            }
            Ok(results)
        }
        Err(NativeAccessError::Unsupported(detail)) => Err(NativeRunError::Unsupported(detail)),
        Err(NativeAccessError::Malformed(detail)) => Err(NativeRunError::Malformed(detail)),
    }
}

enum NativeAccessError {
    NeedsTarget,
    Unsupported(&'static str),
    Malformed(&'static str),
}

fn build_native_run_placement_for_target(
    module: &TerminalModule,
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    schema: StructuralTypeId,
    target_input: Option<&terminal_psi::TargetLayoutInput>,
) -> Result<(Vec<StructuralFieldId>, ValidatedPlacement), NativeAccessError> {
    use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};

    let carriers = target_input
        .map(|target| {
            let descriptor_byte_size =
                target
                    .pointer_size
                    .checked_mul(2)
                    .ok_or(NativeAccessError::Malformed(
                        "run placement target carrier geometry overflowed",
                    ))?;
            Ok(semantic_vocabulary::TargetCarrierLayout {
                pointer_byte_size: target.pointer_size,
                pointer_byte_alignment: target.pointer_alignment,
                descriptor_byte_size,
                descriptor_byte_alignment: target.pointer_alignment,
                case_tag_byte_size: target.case_tag_size,
                case_tag_byte_alignment: target.case_tag_alignment,
            })
        })
        .transpose()?;
    let mut geometry = terminal_semantics::ReferenceStorageGeometry::new(
        module.types.structural_types.iter(),
        |application| {
            Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                application,
            ))
        },
    )
    .with_target_carriers(carriers);
    let map_geometry_error = |error: terminal_semantics::StorageGeometryError| match error {
        terminal_semantics::StorageGeometryError::MissingCarrierLayout => {
            NativeAccessError::NeedsTarget
        }
        terminal_semantics::StorageGeometryError::UnsupportedType(_)
        | terminal_semantics::StorageGeometryError::UnsupportedScalar(_)
        | terminal_semantics::StorageGeometryError::UnsupportedField
        | terminal_semantics::StorageGeometryError::UnsupportedByteSequence(_)
        | terminal_semantics::StorageGeometryError::UnresolvedExtent(_)
        | terminal_semantics::StorageGeometryError::UnresolvedLayout(_) => {
            NativeAccessError::Unsupported("run placement could not compute record layout")
        }
        _ => NativeAccessError::Malformed("run placement encountered malformed record geometry"),
    };
    let (total_size, total_align) = geometry.layout(schema).map_err(map_geometry_error)?;
    let record_fields = geometry.record_fields(schema).map_err(map_geometry_error)?;

    let mut entries = Vec::new();
    let mut offsets = Vec::new();
    let mut image_fields = Vec::new();
    let mut field_accesses = Vec::new();
    for (index, field) in record_fields.iter().enumerate() {
        if field.byte_size == 0 {
            continue;
        }
        let offset = field.byte_offset.ok_or(NativeAccessError::Malformed(
            "run placement field has no fixed byte offset",
        ))?;
        let name = identities
            .text(field.declaration.identity)
            .map(str::to_owned)
            .unwrap_or_else(|| format!("field_{index}"));
        entries.push(LayoutFieldEntryReport {
            field: name,
            member_identity: None,
            placement: LayoutPlacementReport::At { offset },
        });
        offsets.push(offset);
        image_fields.push(field.declaration.id);
        let access = if field.declaration.field_type.scalar_type().is_some() {
            let transfer_width_bits =
                u16::try_from(field.byte_size.saturating_mul(8)).map_err(|_| {
                    NativeAccessError::Malformed("run placement scalar field width overflowed")
                })?;
            FieldAccess::Stable {
                transfer_width_bits,
                operations: StablePermissions {
                    read: true,
                    write: true,
                    ..Default::default()
                },
                exposure: AccessExposure::Exported,
            }
        } else {
            let transfer_bytes = field.byte_alignment.clamp(1, 8);
            let transfer_width_bits = u16::try_from(transfer_bytes * 8).map_err(|_| {
                NativeAccessError::Malformed("run placement region transfer width overflowed")
            })?;
            FieldAccess::Region {
                byte_length: field.byte_size,
                byte_alignment: field.byte_alignment,
                transfer_width_bits,
                observation: ObservationModel::Stable,
                permissions: AccessPermissions {
                    read: true,
                    take: false,
                    swap: false,
                    write: true,
                    atomic: Default::default(),
                },
                exposure: AccessExposure::Exported,
            }
        };
        field_accesses.push(access);
    }

    let layout_report = LayoutPlanReport {
        schema_report_fingerprint: 0,
        entries,
        offsets: Some(offsets),
        size: Some(total_size),
        align: total_align,
    };
    let mut access_fields = AccessFields::inaccessible(&layout_report)
        .map_err(|_| NativeAccessError::Malformed("run placement failed to build access fields"))?;
    for (slot_index, access) in field_accesses.into_iter().enumerate() {
        let key = access_fields
            .key_at(slot_index)
            .ok_or(NativeAccessError::Malformed(
                "run placement lost its access field slot key",
            ))?;
        access_fields
            .set(key, access)
            .map_err(|_| NativeAccessError::Malformed("run placement rejected field access"))?;
    }
    let placement = validate_placement(
        layout_report,
        access_fields,
        access_vocabulary::BoundaryReach::default(),
    )
    .map_err(|_| NativeAccessError::Malformed("run placement failed validation"))?;
    Ok((image_fields, placement))
}
