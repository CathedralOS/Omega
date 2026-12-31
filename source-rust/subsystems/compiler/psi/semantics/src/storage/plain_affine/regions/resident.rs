// Tracks field vacancies and locally installed claims on remote resident extents
// separately from the extent descriptor's own geometry.

use super::*;
use crate::descriptor_results::DescriptorCallOrigin;
use terminal_psi::{StructuralResultClaimBinding, TerminalAccessorKind as Kind};

type Path = Vec<StructuralPathSegment>;
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Owner {
    place: PlaceId, // Local root place holding or lending the resident extent.
    path: Path,     // Path to the extent within `place`.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Slot {
    owner: Owner,              // Extent occurrence owning this resident slot.
    carrier: StructuralTypeId, // View carrier type interpreting the extent.
    path: Path,                // Schema field (plus any array indices) inside the extent.
}

impl Slot {
    fn same_location(&self, other: &Self) -> bool {
        self.owner.place == other.owner.place
            && self.carrier == other.carrier
            && crate::structural_paths_select_same_location(&self.owner.path, &other.owner.path)
            && crate::structural_paths_select_same_location(&self.path, &other.path)
    }

    fn intersects(&self, other: &Self) -> bool {
        self.owner.place == other.owner.place
            && crate::structural_paths_may_overlap(&self.owner.path, &other.owner.path)
            && (self.carrier != other.carrier
                || crate::structural_paths_may_overlap(&self.path, &other.path))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Location {
    slot: Slot,
    exclusive: bool,
}

impl Location {
    pub(super) fn agrees(&self, other: &Self) -> bool {
        self.exclusive == other.exclusive && self.slot.same_location(&other.slot)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Field {
    Vacant,
    Installed(Vec<StructuralResultClaimBinding>),
}

// Unmentioned fields retain their incoming resident value. Only entries with
// a vacancy or an activation-local claim name need representation. Kept sorted
// by `Slot` for deterministic equality and O(log N) lookup without BTree nodes.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub(super) struct Contents(Vec<(Slot, Field)>);

impl Contents {
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn clear(&mut self) {
        self.0.clear();
    }

    pub(super) fn copy_from(&mut self, other: &Self) {
        if other.0.is_empty() {
            self.0.clear();
        } else {
            self.0.clone_from(&other.0);
        }
    }

    fn get(&self, slot: &Slot) -> Option<&Field> {
        self.0
            .binary_search_by(|(key, _)| key.cmp(slot))
            .ok()
            .map(|position| &self.0[position].1)
    }

    fn insert(&mut self, slot: Slot, field: Field) {
        if self.0.last().is_some_and(|(last, _)| *last < slot) {
            self.0.push((slot, field));
            return;
        }
        match self.0.binary_search_by(|(key, _)| key.cmp(&slot)) {
            Ok(position) => self.0[position].1 = field,
            Err(position) => self.0.insert(position, (slot, field)),
        }
    }

    fn remove(&mut self, slot: &Slot) -> Option<Field> {
        self.0
            .binary_search_by(|(key, _)| key.cmp(slot))
            .ok()
            .map(|position| self.0.remove(position).1)
    }

    pub(super) fn installed_claims(&self) -> impl Iterator<Item = semantic_vocabulary::ClaimId> {
        self.0
            .iter()
            .filter_map(|(_, field)| match field {
                Field::Vacant => None,
                Field::Installed(bindings) => Some(bindings),
            })
            .flatten()
            .map(|binding| binding.claim)
    }

    pub(super) fn collect_runtime_selectors(&self, output: &mut Vec<semantic_vocabulary::ValueId>) {
        for (slot, _) in &self.0 {
            output.extend(
                slot.owner
                    .path
                    .iter()
                    .chain(&slot.path)
                    .filter_map(|part| part.runtime_index().map(|(index, _)| index)),
            );
        }
    }

    pub(super) fn vacant_owner(&self) -> Option<PlaceId> {
        self.0
            .iter()
            .find_map(|(slot, field)| (*field == Field::Vacant).then_some(slot.owner.place))
    }

    pub(super) fn verify_agrees(&self, other: &Self) -> Result<(), Error> {
        if self.0.len() != other.0.len() {
            return Err(Error::unsupported(
                "arrivals disagree on the resident field custody of a placed extent",
            ));
        }
        if self.0.is_empty() {
            return Ok(());
        }
        if self != other
            && !self.0.iter().all(|(slot, field)| {
                other
                    .0
                    .iter()
                    .any(|(candidate, value)| field == value && slot.same_location(candidate))
            })
        {
            return Err(Error::unsupported(
                "arrivals disagree on the resident field custody of a placed extent",
            ));
        }
        Ok(())
    }

    pub(super) fn handoff(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        site: Site,
    ) -> Result<(), Error> {
        self.expose(true, site, |slot| {
            slot.owner.place == place && crate::structural_paths_may_overlap(&slot.owner.path, path)
        })
    }

    fn expose(
        &mut self,
        may_replace: bool,
        site: Site,
        aliases: impl Fn(&Slot) -> bool,
    ) -> Result<(), Error> {
        if self.0.is_empty() {
            return Ok(());
        }
        if let Some((slot, _)) = self
            .0
            .iter()
            .find(|(slot, field)| aliases(slot) && *field == Field::Vacant)
        {
            return Err(Error::Unavailable(Unavailable {
                place: slot.owner.place,
                site,
                reason: UnavailableReason::Unrestored,
            }));
        }
        if may_replace {
            self.0.retain(|(slot, _)| !aliases(slot));
        }
        Ok(())
    }
}

impl Analysis<'_> {
    // Explicit ordinary call operands can expose the extent itself, a placed
    // view, or a reference nested inside an aggregate. A complete handback
    // closes the activation's knowledge of claims the callee can replace.
    pub(super) fn resident_call_argument(
        &mut self,
        state: &mut WorkState,
        argument: &StructuralArgument,
        site: Site,
    ) -> Result<(), Error> {
        if state.residents.0.is_empty() {
            return Ok(());
        }
        let body = self
            .body
            .ok_or(Error::malformed("resident transfer has no machine"))?;
        let value_type = body
            .structural_place_type(argument.place)
            .ok_or(Error::malformed("resident call operand has no type"))?;
        let may_replace = argument.access != StructuralAccess::SharedBorrow;
        self.resident_call_path(
            state,
            argument.place,
            &argument.path,
            value_type,
            may_replace,
            site,
        )?;
        if state.residents.0.is_empty() {
            return Ok(());
        }
        let Some(crate::Position::Declared(selected)) =
            crate::runtime_read_projection_tip(self.type_index, value_type, &argument.path)
        else {
            return Ok(());
        };
        let inventory = crate::ReferenceInventory::for_restoration(
            self.type_index,
            body,
            argument.place,
            &argument.path,
            selected,
        )
        .ok_or(Error::unsupported(
            "resident call has no complete reference inventory",
        ))?;
        for leaf in inventory.references {
            let mut path = argument.path.clone();
            path.extend(leaf.path);
            path.push(StructuralPathSegment::Referent);
            self.resident_call_path(state, argument.place, &path, value_type, may_replace, site)?;
        }
        if !inventory.unknown_contents.is_empty() {
            state.residents.expose(may_replace, site, |_| true)?;
        }
        Ok(())
    }

    fn resident_call_path(
        &mut self,
        state: &mut WorkState,
        place: PlaceId,
        path: &[StructuralPathSegment],
        root_type: StructuralTypeId,
        may_replace: bool,
        site: Site,
    ) -> Result<(), Error> {
        let may_replace = may_replace
            && path.iter().enumerate().all(|(at, part)| {
                *part != StructuralPathSegment::Referent
                    || !matches!(
                        crate::runtime_structural_path_tip(self.type_index, root_type, &path[..at])
                            .map(|ty| &ty.shape),
                        Some(StructuralTypeShape::Reference {
                            access: StructuralAccess::SharedBorrow,
                            ..
                        })
                    )
            });
        let expose_extent =
            |contents: &mut Contents, owner, extent_path: &[StructuralPathSegment]| {
                contents.expose(may_replace, site, |slot| {
                    slot.owner.place == owner
                        && crate::structural_paths_may_overlap(&slot.owner.path, extent_path)
                })
            };
        if !path.contains(&StructuralPathSegment::Referent) {
            return expose_extent(&mut state.residents, place, path);
        }
        match self.backings(state, place, path, site, None)? {
            WindowBacking::Exact((owner, path)) => {
                expose_extent(&mut state.residents, owner, &path)
            }
            WindowBacking::Resident(Some(target)) => {
                state
                    .residents
                    .expose(may_replace, site, |slot| slot.intersects(&target.slot))
            }
            WindowBacking::Alternatives(options) if !options.is_empty() => {
                for (owner, path) in options {
                    expose_extent(&mut state.residents, owner, &path)?;
                }
                Ok(())
            }
            _ => state.residents.expose(may_replace, site, |_| true),
        }
    }

    pub(super) fn resident_location(
        &mut self,
        origin: DescriptorCallOrigin,
        trailing: &[StructuralPathSegment],
    ) -> Result<Option<Location>, Error> {
        let DescriptorCallOrigin::AccessFormation {
            machine,
            operation,
            carrier,
            projection,
            ..
        } = origin
        else {
            return Ok(None);
        };
        let body = self
            .body
            .ok_or(Error::malformed("resident view has no machine"))?;
        if machine != body.id {
            return Ok(None);
        }
        let mut found: Option<(
            semantic_vocabulary::BlockId,
            usize,
            std::borrow::Cow<'_, StructuralArgument>,
        )> = None;
        'find_resident: for block_slot in 0..self.body_view.block_count() {
            let block_id = self.body_view.block_id_at(block_slot);
            for operation_index in 0..self.body_view.block_op_count(block_slot) {
                match self.body_view {
                    BodyView::Blocks(blocks) => {
                        let entry_operation = &blocks[block_slot].operations[operation_index];
                        if let terminal_psi::OperationKind::EstablishAccessReference {
                            source,
                            resident: Some(_),
                        } = &entry_operation.kind
                            && entry_operation.id == operation
                        {
                            found = Some((
                                block_id,
                                operation_index,
                                std::borrow::Cow::Borrowed(source),
                            ));
                            break 'find_resident;
                        }
                    }
                    BodyView::Slab { slab, span } => {
                        let row = &slab.block_ops(&slab.blocks(span)[block_slot])[operation_index];
                        if row.op_tag()
                            != Some(
                                terminal_psi::machines::body_slab::OpTag::EstablishAccessReference,
                            )
                            || row.header(slab).id != operation
                        {
                            continue;
                        }
                        if let terminal_psi::OperationKind::EstablishAccessReference {
                            source,
                            resident: Some(_),
                        } = row.decode_kind(slab)
                        {
                            found =
                                Some((block_id, operation_index, std::borrow::Cow::Owned(source)));
                            break 'find_resident;
                        }
                    }
                }
            }
        }
        let Some((block, position, source)) = found else {
            return Ok(None);
        };
        let Some(mut path) = projection.captured_storage_path() else {
            return Ok(None);
        };
        path.extend_from_slice(trailing);
        let owner = if source.path.contains(&StructuralPathSegment::Referent) {
            let Some(ty) = body.structural_place_type(source.place) else {
                return Ok(None);
            };
            let Some(query) =
                self.type_index
                    .descriptor_location(source.place, ty, &source.path, None)
            else {
                return Ok(None);
            };
            let at = (
                block,
                u32::try_from(position)
                    .map_err(|_| Error::malformed("resident formation position overflows"))?,
            );
            let Some(storage) = self.references.as_mut().and_then(|graph| {
                graph
                    .location(machine, at, &query)
                    .or_else(|| graph.projected_storage_location(machine, at, &query))
            }) else {
                return Ok(None);
            };
            let Some(path) = body
                .structural_place_type(storage.root)
                .and_then(|ty| self.type_index.descriptor_path(ty, &storage.path))
            else {
                return Ok(None);
            };
            Owner {
                place: storage.root,
                path,
            }
        } else {
            Owner {
                place: source.place,
                path: source.path.to_vec(),
            }
        };
        Ok(Some(Location {
            slot: Slot {
                owner,
                path,
                carrier,
            },
            exclusive: source.access == StructuralAccess::MutableBorrow,
        }))
    }

    pub(super) fn resident_operation(
        &mut self,
        state: &mut WorkState,
        operation: &terminal_psi::Operation,
        accessor: placed::StableAccessor,
        replacements: &[StructuralArgument],
        target: Location,
        settled: bool,
    ) -> Result<(), Error> {
        let site = Site::Operation(operation.id);
        let slot = target.slot;
        let place = slot.owner.place;
        if slot.carrier != accessor.carrier
            || slot.path.first() != Some(&StructuralPathSegment::Field(accessor.field))
            || !slot.path[1..].iter().all(|segment| {
                matches!(
                    segment,
                    StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::RuntimeIndex { .. }
                )
            })
        {
            return Err(Error::malformed(
                "resident field transfer lost its declared schema or field",
            ));
        }
        if accessor.kind != Kind::Read && !target.exclusive {
            return Err(Error::Violation {
                detail: "resident field transfer has no exclusive backing",
                site: Some(site),
            });
        }
        let value =
            crate::runtime_structural_path_tip(self.type_index, accessor.schema, &slot.path);
        // A bounds receipt authenticates use of its index. Renewing the
        // receipt does not select a different extent or resident element.
        let mut existing = None;
        for (other, _) in state
            .residents
            .0
            .iter()
            .filter(|(other, _)| other.intersects(&slot))
        {
            if !other.same_location(&slot) {
                return Err(Error::unsupported(
                    "resident transfer has an ambiguous overlap with existing field custody",
                ));
            }
            existing = Some(other);
        }
        let slot = existing.cloned().unwrap_or(slot);
        let vacant = matches!(state.residents.get(&slot), Some(Field::Vacant));
        if vacant && accessor.kind != Kind::Write {
            return Err(Error::Unavailable(Unavailable {
                place,
                site,
                reason: UnavailableReason::Use,
            }));
        }
        if accessor.kind == Kind::Read
            && value.is_some_and(|stored_value| !stored_value.is_copyable())
        {
            return Err(Error::malformed(
                "stable read cannot copy the resident field",
            ));
        }
        if !vacant
            && settled
            && accessor.kind == Kind::Write
            && let Some(stored_value) = value
        {
            if stored_value.multiplicity == terminal_psi::StructuralMultiplicity::Linear {
                return Err(Error::LinearReplacement(operation.id));
            }
            if !crate::discardable_store_value(
                self.type_index,
                stored_value.id,
                stored_value.multiplicity,
                stored_value.owns_linear_claim,
            ) {
                return Err(Error::Violation {
                    detail: "stable write displaces a nondiscardable value; use swap",
                    site: Some(site),
                });
            }
        }
        if accessor.kind == Kind::Take {
            let path = canonical_affine_inline_region(self.type_index, accessor.schema, &slot.path)
                .ok_or(Error::malformed(
                    "stable take lacks an exact resident payload path",
                ))?;
            if !self.check_nominal_ancestors(accessor.schema, RegionHandle::NONE, &path)? {
                return Err(Error::Violation {
                    detail: "stable take crosses an intact nominal wrapper",
                    site: Some(site),
                });
            }
        }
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
        let mut installed = match state.residents.remove(&slot) {
            Some(Field::Installed(bindings)) => Some(bindings),
            _ => None,
        };
        if let Some(flow) = &mut self.claim_flow {
            flow.placed(
                &mut state.claims,
                operation,
                accessor.kind,
                claims::FieldCustody::Resident {
                    installed: &mut installed,
                    value_type: value.map(|ty| ty.id),
                },
                settled,
            )?;
        }
        if accessor.kind == Kind::Take {
            state.residents.insert(slot, Field::Vacant);
        } else if let Some(bindings) = installed {
            state.residents.insert(slot, Field::Installed(bindings));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundaryMachineId, ValueId};
    use terminal_psi::{Operation, OperationKind, OperationResult, TerminalIdentityIndex};

    #[test]
    fn resident_operation_classifies_schema_defects_and_ownership_violations() {
        let mut types = super::super::tests::reconvergence_types();
        types[1].multiplicity = terminal_psi::StructuralMultiplicity::Affine;
        types[1].owns_linear_claim = true;

        let place = PlaceId::new(1).unwrap();
        let operation = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: BoundaryMachineId::new(1).unwrap(),
                arguments: vec![ValueId::new(1).unwrap()].into(),
                structural_arguments: vec![].into(),
                completion_receipts: vec![].into(),
                requirement_obligations: vec![].into(),
            },
        );
        let accessor = placed::StableAccessor {
            kind: Kind::Write,
            carrier: types[0].id,
            schema: types[0].id,
            field: TerminalIdentityIndex(1),
        };
        let make_location = |field, exclusive| Location {
            slot: Slot {
                owner: Owner {
                    place,
                    path: vec![],
                },
                carrier: types[0].id,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(field))],
            },
            exclusive,
        };
        let fresh_state = || WorkState {
            erased_sources: Default::default(),
            regions: vec![RegionHandle::WHOLE_AVAILABLE],
            active: vec![place],
            claims: Default::default(),
            residents: Default::default(),
            ..WorkState::default()
        };

        let check_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let mut check = super::super::tests::owned_analysis(&check_type_index);

        // 1. Mismatched field reports Malformed.
        assert!(matches!(
            check.resident_operation(
                &mut fresh_state(),
                &operation,
                accessor,
                &[],
                make_location(2, true),
                true,
            ),
            Err(Error::Malformed {
                detail: "resident field transfer lost its declared schema or field",
                ..
            })
        ));

        // 2. Non-exclusive backing reports Violation.
        assert!(matches!(
            check.resident_operation(
                &mut fresh_state(),
                &operation,
                accessor,
                &[],
                make_location(1, false),
                true,
            ),
            Err(Error::Violation {
                detail: "resident field transfer has no exclusive backing",
                ..
            })
        ));

        // 3. Displacing a nondiscardable resident field reports Violation.
        assert!(matches!(
            check.resident_operation(
                &mut fresh_state(),
                &operation,
                accessor,
                &[],
                make_location(1, true),
                true,
            ),
            Err(Error::Violation {
                detail: "stable write displaces a nondiscardable value; use swap",
                ..
            })
        ));
    }
}
