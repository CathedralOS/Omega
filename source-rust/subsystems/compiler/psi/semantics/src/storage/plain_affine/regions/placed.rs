// Routes local stable-field boundary accessors (`Read`, `Write`, `Take`, `Swap`)
// to their backing occurrence region or delegates remote extents to `resident.rs`.

use super::*;
use terminal_psi::{OperationKind, TerminalAccessorKind as Kind};

#[derive(Clone, Copy)]
pub(super) struct StableAccessor {
    pub(super) kind: Kind,                // Read, Write, Take, or Swap.
    pub(super) carrier: StructuralTypeId, // Placed access-view carrier type.
    pub(super) schema: StructuralTypeId,  // Underlying schema type declaring `field`.
    pub(super) field: terminal_psi::TerminalIdentityIndex, // Schema field identity targeted by the boundary call.
}

pub(super) fn stable_accessor(
    module: &terminal_psi::TerminalModule,
    operation: &OperationKind,
) -> Option<StableAccessor> {
    let OperationKind::BoundaryCall { boundary, .. } = operation else {
        return None;
    };
    for plan in &module.access.access_view_plans {
        for field in &plan.fields {
            let Some(operation) = field
                .operations
                .iter()
                .find(|entry| entry.boundary == *boundary)
            else {
                continue;
            };
            let entry = plan
                .placement
                .access()
                .plan()
                .entries()
                .get(field.access_slot as usize)?;
            if matches!(
                entry.access(),
                access_vocabulary::FieldAccess::Stable { .. }
                    | access_vocabulary::FieldAccess::Region {
                        observation: access_vocabulary::ObservationModel::Stable,
                        ..
                    }
            ) {
                return Some(StableAccessor {
                    kind: operation.kind,
                    schema: plan.schema,
                    carrier: plan.carrier,
                    field: field.schema_field,
                });
            }
        }
    }
    None
}

pub(super) fn needs_custody(
    module: &terminal_psi::TerminalModule,
    operation: &terminal_psi::Operation,
) -> bool {
    stable_accessor(module, &operation.kind).is_some_and(|accessor| {
        matches!(accessor.kind, Kind::Take | Kind::Swap)
            || operation.result.as_structural().is_some()
            || terminal_psi::call_structural_arguments(&operation.kind).len() > 1
    })
}

impl Analysis<'_> {
    /// Returns false when the operation is an ordinary scalar access on
    /// proven resident storage and must retain the ordinary call checks.
    pub(super) fn placed_operation(
        &mut self,
        state: &mut WorkState,
        operation: &terminal_psi::Operation,
        accessor: StableAccessor,
        settled: bool,
    ) -> Result<bool, Error> {
        let site = Site::Operation(operation.id);
        let (receiver, replacements) = terminal_psi::call_structural_arguments(&operation.kind)
            .split_first()
            .ok_or(Error::malformed(
                "stable accessor requires its generated receiver",
            ))?;
        let mutates = accessor.kind != Kind::Read;
        if mutates {
            let declared = self
                .root(receiver.place)?
                .map(|root| root.structural_type)
                .ok_or(Error::malformed(
                    "stable field transfer has no typed receiver",
                ))?;
            if receiver.access != StructuralAccess::MutableBorrow
                || receiver.path.iter().enumerate().any(|(at, segment)| {
                    *segment == StructuralPathSegment::Referent
                        && !crate::runtime_structural_path_tip(
                            self.type_index,
                            declared,
                            &receiver.path[..at],
                        )
                        .is_some_and(|ty| {
                            matches!(
                                ty.shape,
                                StructuralTypeShape::Reference {
                                    access: StructuralAccess::MutableBorrow,
                                    ..
                                }
                            )
                        })
                })
            {
                return Err(Error::malformed(
                    "stable field transfer needs an exclusive accessor",
                ));
            }
        }
        let (place, path) =
            match self.backings(state, receiver.place, &receiver.path, site, None)? {
                WindowBacking::Exact(target) => target,
                WindowBacking::Resident(Some(target)) => {
                    self.resident_operation(
                        state,
                        operation,
                        accessor,
                        replacements,
                        target,
                        settled,
                    )?;
                    return Ok(true);
                }
                WindowBacking::Resident(None)
                    if state.residents.is_empty()
                        && matches!(accessor.kind, Kind::Read | Kind::Write)
                        && replacements.is_empty()
                        && operation.result.as_structural().is_none() =>
                {
                    // A resident scalar operation cannot open or fill a local
                    // vacancy. Preserve its ordinary call fence and argument uses.
                    let fenced = self.fenced(state, fences::operation(&operation.kind), site)?;
                    self.plan.unavailable.extend(fenced);
                    return Ok(false);
                }
                WindowBacking::Resident(None) | WindowBacking::Alternatives(_) => {
                    return Err(Error::unsupported(
                        "a stable field transfer has no exact live backing correspondence",
                    ));
                }
            };
        for replacement in replacements {
            self.restore_reference_leaves(
                state,
                replacement.place,
                &replacement.path,
                site,
                ReferenceExit::Handed,
            )?;
            self.argument(state, replacement, site, true)?;
        }
        let root = self.root(place)?.ok_or(Error::unsupported(
            "stable field transfer has no tracked lender",
        ))?;
        if mutates && !root.owned && !root.exclusive {
            return Err(Error::Violation {
                detail: "stable field transfer has no exclusive lender",
                site: Some(site),
            });
        }
        let incoming = root.parameter && root.exclusive;
        let root_type = root.structural_type;
        let field_position = path
            .iter()
            .enumerate()
            .find_map(|(index, segment)| {
                (*segment == StructuralPathSegment::Field(accessor.field)
                    && crate::runtime_structural_path_tip(
                        self.type_index,
                        root_type,
                        &path[..index],
                    )
                    .is_some_and(|ty| ty.id == accessor.schema || ty.id == accessor.carrier)
                    && path[index + 1..].iter().all(|step| {
                        matches!(
                            step,
                            StructuralPathSegment::FixedIndex(_)
                                | StructuralPathSegment::RuntimeIndex { .. }
                        )
                    }))
                .then_some(index)
            })
            .ok_or(Error::malformed(
                "stable field transfer lost its declared schema or field",
            ))?;
        let value = crate::runtime_structural_path_tip(
            self.type_index,
            accessor.schema,
            &path[field_position..],
        );
        let selected_raw = self.affine_path(place, &path)?;
        let selected = self.resolve_affine_indices(&selected_raw);
        match accessor.kind {
            Kind::Read => {
                if value.is_some_and(|value| !value.is_copyable()) {
                    return Err(Error::malformed(
                        "stable read cannot copy the resident field",
                    ));
                }
                self.read(state, place, &selected, site)?;
            }
            Kind::Take | Kind::Swap => {
                // A transfer has to supply the resident value's claims now.
                // A reachable arrival without that value already refutes the
                // transfer; meeting more arrivals can only shrink availability.
                if let Some(reason) = self.unavailable_at(state, place, &selected)? {
                    return Err(Error::Unavailable(Unavailable {
                        site,
                        place,
                        reason,
                    }));
                }
                if accessor.kind == Kind::Take {
                    if !self.nominal_ancestors_partitioned(state, place, &selected)? {
                        return Err(Error::Violation {
                            detail: "stable take crosses an intact nominal wrapper",
                            site: Some(site),
                        });
                    }
                    self.vacate_contents(state, place, &selected)?;
                }
            }
            Kind::Write => {
                let block = self.position.map(|(block, _)| block);
                let raw = index(place.get())?;
                let region = state.regions[raw];
                if region.is_none() {
                    self.read(state, place, &selected, site)?;
                    return Ok(true);
                }
                let mut rel = Self::relation_fn(
                    &mut self.index_relations,
                    self.body,
                    self.body_view,
                    self.module,
                    block,
                );
                if !self.regions.base(region)
                    || self
                        .regions
                        .contains_partition_with(region, &selected, &mut rel)
                {
                    return Err(Error::Violation {
                        detail: "stable write cannot reconstruct an ended owner",
                        site: Some(site),
                    });
                }
                match classify_store(
                    self.type_index,
                    root_type,
                    &self.regions,
                    region,
                    &selected,
                    &mut rel,
                )? {
                    StoreTarget::Occupied
                        if settled
                            && value.is_some_and(|value| {
                                value.multiplicity == terminal_psi::StructuralMultiplicity::Linear
                            }) =>
                    {
                        return Err(Error::LinearReplacement(operation.id));
                    }
                    StoreTarget::Occupied
                        if settled
                            && value.is_some_and(|value| {
                                !crate::discardable_store_value(
                                    self.type_index,
                                    value.id,
                                    value.multiplicity,
                                    value.owns_linear_claim,
                                )
                            }) =>
                    {
                        return Err(Error::Violation {
                            detail: "stable write displaces a nondiscardable value; use swap",
                            site: Some(site),
                        });
                    }
                    StoreTarget::Occupied => (),
                    StoreTarget::Vacant => {
                        let updated = self.regions.set_with(region, &selected, true, &mut rel);
                        state.set_region(raw, updated);
                    }
                    StoreTarget::AmbiguousIndex if settled => {
                        self.plan.unavailable.push(Unavailable {
                            site,
                            place,
                            reason: UnavailableReason::AmbiguousIndexStore,
                        })
                    }
                    StoreTarget::Partial if settled => {
                        return Err(Error::unsupported(
                            "stable write targets a partially moved value",
                        ));
                    }
                    StoreTarget::AmbiguousIndex | StoreTarget::Partial => (),
                }
            }
        }
        if let Some(flow) = &mut self.claim_flow {
            // Claim paths name fixed elements only. A runtime index makes the
            // whole array field the unit of claim custody.
            let indexed = path[field_position + 1..]
                .iter()
                .any(|step| matches!(step, StructuralPathSegment::RuntimeIndex { .. }))
                .then(|| {
                    crate::runtime_structural_path_tip(
                        self.type_index,
                        root_type,
                        &path[..=field_position],
                    )
                    .map(|array| claims::IndexedField {
                        length: field_position + 1,
                        structural_type: array.id,
                        multiplicity: array.multiplicity,
                    })
                    .ok_or(Error::malformed(
                        "indexed stable field has no declared array type",
                    ))
                })
                .transpose()?;
            flow.placed(
                &mut state.claims,
                operation,
                accessor.kind,
                claims::FieldCustody::Local {
                    resident: &StructuralArgument {
                        place,
                        path: path.into(),
                        access: StructuralAccess::Owned,
                    },
                    incoming,
                    indexed,
                },
                settled,
            )?;
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundaryMachineId, ScalarType, ValueId};
    use terminal_psi::{Operation, OperationResult, StructuralFieldType, TerminalIdentityIndex};

    #[test]
    fn stable_take_and_refill_change_only_the_selected_occurrence_field() {
        let mut types = super::super::tests::reconvergence_types();
        let StructuralTypeShape::Record { fields, .. } = &mut types[0].shape else {
            unreachable!()
        };
        for field in fields {
            field.field_type = StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ));
        }
        let place = PlaceId::new(1).unwrap();
        let mut state = WorkState {
            erased_sources: Default::default(),
            regions: vec![RegionHandle::WHOLE_AVAILABLE],
            active: vec![place],
            claims: Default::default(),
            residents: Default::default(),
            ..WorkState::default()
        };
        let check_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let mut check = super::super::tests::owned_analysis(&check_type_index);
        let apply = |check: &mut Analysis<'_>, state: &mut WorkState, kind, field, address| {
            let receiver = StructuralArgument {
                place,
                access: address,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(field))].into(),
            };
            let result = if kind == Kind::Write {
                OperationResult::Unit
            } else {
                OperationResult::Scalar(terminal_psi::ValueDeclaration {
                    id: ValueId::new(2).unwrap(),
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                })
            };
            let operation = Operation::unsuspended(
                OperationId::new(1).unwrap(),
                result,
                OperationKind::BoundaryCall {
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    arguments: if matches!(kind, Kind::Write | Kind::Swap) {
                        vec![ValueId::new(1).unwrap()].into()
                    } else {
                        vec![].into()
                    },
                    structural_arguments: vec![receiver].into(),
                    completion_receipts: vec![].into(),
                    requirement_obligations: vec![].into(),
                },
            );
            let accessor = StableAccessor {
                kind,
                carrier: types[0].id,
                schema: types[0].id,
                field: TerminalIdentityIndex(field),
            };
            check.placed_operation(state, &operation, accessor, true)
        };
        let exclusive = StructuralAccess::MutableBorrow;
        apply(&mut check, &mut state, Kind::Take, 1, exclusive).unwrap();
        assert!(!check.regions.available_static(state.regions[0], &[]));
        apply(&mut check, &mut state, Kind::Swap, 2, exclusive).unwrap();
        assert!(matches!(
            apply(&mut check, &mut state, Kind::Take, 1, exclusive),
            Err(Error::Unavailable(Unavailable {
                reason: UnavailableReason::Use,
                ..
            }))
        ));
        assert!(matches!(
            apply(&mut check, &mut state, Kind::Swap, 1, exclusive),
            Err(Error::Unavailable(Unavailable {
                reason: UnavailableReason::Use,
                ..
            }))
        ));
        apply(&mut check, &mut state, Kind::Write, 1, exclusive).unwrap();
        assert!(check.regions.available_static(state.regions[0], &[]));
        assert!(
            apply(
                &mut check,
                &mut state,
                Kind::Take,
                1,
                StructuralAccess::SharedBorrow
            )
            .is_err()
        );
    }

    #[test]
    fn placed_and_resident_operations_classify_violations_and_malformed_handoffs() {
        let mut types = super::super::tests::reconvergence_types();
        // Mark the second type (field 1's structural payload) as affine with an owned linear claim
        // so overwriting it via stable write is nondiscardable without being directly Linear.
        types[1].multiplicity = terminal_psi::StructuralMultiplicity::Affine;
        types[1].owns_linear_claim = true;

        let place = PlaceId::new(1).unwrap();
        let make_op = |field| {
            let receiver = StructuralArgument {
                place,
                access: StructuralAccess::MutableBorrow,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(field))].into(),
            };
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::BoundaryCall {
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    arguments: vec![ValueId::new(1).unwrap()].into(),
                    structural_arguments: vec![receiver].into(),
                    completion_receipts: vec![].into(),
                    requirement_obligations: vec![].into(),
                },
            )
        };
        let make_accessor = |kind, field| StableAccessor {
            kind,
            carrier: types[0].id,
            schema: types[0].id,
            field: TerminalIdentityIndex(field),
        };
        let fresh_state = || WorkState {
            erased_sources: Default::default(),
            regions: vec![RegionHandle::WHOLE_AVAILABLE],
            active: vec![place],
            claims: Default::default(),
            residents: Default::default(),
            ..WorkState::default()
        };

        // 1. Non-exclusive lender refuses as Violation.
        let check_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let mut check = super::super::tests::owned_analysis(&check_type_index);
        check.roots[0].as_mut().unwrap().owned = false;
        check.roots[0].as_mut().unwrap().exclusive = false;
        assert!(matches!(
            check.placed_operation(
                &mut fresh_state(),
                &make_op(1),
                make_accessor(Kind::Write, 1),
                true,
            ),
            Err(Error::Violation {
                detail: "stable field transfer has no exclusive lender",
                ..
            })
        ));

        // 2. Mismatched schema field refuses as Malformed.
        let check_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let mut check = super::super::tests::owned_analysis(&check_type_index);
        assert!(matches!(
            check.placed_operation(
                &mut fresh_state(),
                &make_op(1),
                make_accessor(Kind::Write, 2),
                true,
            ),
            Err(Error::Malformed {
                detail: "stable field transfer lost its declared schema or field",
                ..
            })
        ));

        // 3. Writing to an ended owner refuses as Violation.
        let mut ended_state = fresh_state();
        ended_state.regions[0] = RegionHandle::WHOLE_VACANT;
        assert!(matches!(
            check.placed_operation(
                &mut ended_state,
                &make_op(1),
                make_accessor(Kind::Write, 1),
                true,
            ),
            Err(Error::Violation {
                detail: "stable write cannot reconstruct an ended owner",
                ..
            })
        ));

        // 4. Displacing a nondiscardable occupied field refuses as Violation.
        assert!(matches!(
            check.placed_operation(
                &mut fresh_state(),
                &make_op(1),
                make_accessor(Kind::Write, 1),
                true,
            ),
            Err(Error::Violation {
                detail: "stable write displaces a nondiscardable value; use swap",
                ..
            })
        ));
    }
}
