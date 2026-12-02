//! A local stable field transfers custody from the schema occurrence aliased by
//! a placed view. External reads return snapshots and do not vacate the lender.
use super::*;
use terminal_psi::{OperationKind, TerminalAccessorKind as Kind};

#[derive(Clone, Copy)]
pub(super) struct StableAccessor {
    kind: Kind,
    carrier: StructuralTypeId,
    schema: StructuralTypeId,
    field: terminal_psi::TerminalIdentityIndex,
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
            let Some(operation) = field.operations.iter().find(|op| op.boundary == *boundary)
            else {
                continue;
            };
            let entry = plan
                .placement
                .access()
                .plan()
                .entries()
                .get(field.access_slot as usize)?;
            let transfers = match entry.access() {
                access_vocabulary::FieldAccess::Stable { operations, .. } => {
                    operations.take || operations.swap
                }
                access_vocabulary::FieldAccess::Region {
                    observation: access_vocabulary::ObservationModel::Stable,
                    permissions,
                    ..
                } => permissions.take || permissions.swap,
                _ => false,
            };
            if transfers {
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

impl Analysis<'_> {
    pub(super) fn placed_operation(
        &mut self,
        state: &mut State,
        operation: &terminal_psi::Operation,
        accessor: StableAccessor,
        settled: bool,
    ) -> Result<(), Error> {
        let site = Site::Operation(operation.id);
        let (receiver, replacements) = terminal_psi::call_structural_arguments(&operation.kind)
            .split_first()
            .ok_or(Error::malformed(
                "stable accessor requires its generated receiver",
            ))?;
        let mutates = accessor.kind != Kind::Read;
        if mutates && receiver.access != StructuralAccess::MutableBorrow {
            return Err(Error::malformed(
                "stable field transfer needs an exclusive accessor",
            ));
        }
        for replacement in replacements {
            self.restore_reference_leaves(state, replacement.place, &replacement.path, site)?;
            self.argument(state, replacement, site, true)?;
        }
        let (place, path) = self.backing(state, receiver.place, &receiver.path, site)?;
        let root = self.root(place)?.ok_or(Error::unsupported(
            "stable field transfer has no tracked lender",
        ))?;
        if mutates && !root.owned && !root.exclusive {
            return Err(Error::unsupported(
                "stable field transfer has no exclusive lender",
            ));
        }
        let root_type = root.structural_type;
        let field_position = path
            .iter()
            .enumerate()
            .find_map(|(index, segment)| {
                (*segment == StructuralPathSegment::Field(accessor.field)
                    && crate::runtime_structural_path_tip(
                        self.types.iter(),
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
            .ok_or(Error::unsupported(
                "stable field transfer lost its declared schema or field",
            ))?;
        let value = crate::runtime_structural_path_tip(
            self.types.iter(),
            accessor.schema,
            &path[field_position..],
        );
        let selected = self.affine_path(place, &path)?;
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
                self.read(state, place, &selected, site)?;
                if accessor.kind == Kind::Take {
                    if !self.nominal_ancestors_partitioned(state, place, &selected)? {
                        return Err(Error::unsupported(
                            "stable take crosses an intact nominal wrapper",
                        ));
                    }
                    self.vacate_contents(state, place, &selected)?;
                }
            }
            Kind::Write => {
                let block = self.position.map(|(block, _)| block);
                let Some(region) = &mut state.regions[index(place.get())?] else {
                    return self.read(state, place, &selected, site);
                };
                let mut rel = Self::relation_fn(&mut self.index_relations, self.body, block);
                if !region.base || region.contains_partition_with(&selected, &mut rel) {
                    return Err(Error::unsupported(
                        "stable write cannot reconstruct an ended owner",
                    ));
                }
                match classify_store(self.types, root_type, region, &selected, &mut rel)? {
                    StoreTarget::Occupied
                        if settled
                            && value.is_some_and(|value| {
                                !crate::discardable_store_value(
                                    self.types.iter(),
                                    value.id,
                                    value.multiplicity,
                                    value.owns_linear_claim,
                                )
                            }) =>
                    {
                        return Err(Error::unsupported(
                            "stable write displaces a nondiscardable value; use swap",
                        ));
                    }
                    StoreTarget::Occupied => (),
                    StoreTarget::Vacant => region.set_with(&selected, true, &mut rel),
                    StoreTarget::AmbiguousIndex if settled => self.unavailable.push(Unavailable {
                        site,
                        place,
                        reason: UnavailableReason::AmbiguousIndexStore,
                    }),
                    StoreTarget::Partial if settled => {
                        return Err(Error::unsupported(
                            "stable write targets a partially moved value",
                        ));
                    }
                    StoreTarget::AmbiguousIndex | StoreTarget::Partial => (),
                }
            }
        }
        Ok(())
    }
}
