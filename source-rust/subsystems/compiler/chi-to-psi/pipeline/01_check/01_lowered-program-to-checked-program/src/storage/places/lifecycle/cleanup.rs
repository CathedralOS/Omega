// Binds `dropped by` cleanup call requirements (`AtCleanupCall`) and integrates edge cleanup writes into the storage reaching walk.
use super::super::*;
use terminal_check_tables::bindings::Content;

pub(crate) struct AtCleanupCall<'s, 'a> {
    inputs: AtCall<'s, 'a>, // Call-site bindings positioned at `BeforeCleanup { edge, action_ordinal }`.
    edge: EdgeId,           // Outgoing edge owning the cleanup roster.
    action_ordinal: u32, // 0-based index of this cleanup action; earlier actions in the same roster may already have written storage.
}

impl<'a> Storage<'a> {
    pub(crate) fn at_cleanup_call<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        actuals: &[Actual],
        (formals, extent_owner): (
            &'s [terminal_psi::StructuralParameterDeclaration],
            Option<MachineId>,
        ),
        edge: EdgeId,
        action_ordinal: u32,
        concerns: Construct,
    ) -> Checked<AtCleanupCall<'s, 'a>> {
        let (block, up_to) = self.graph.locate(ProgramPoint::BeforeCleanup {
            edge,
            action_ordinal,
        })?;
        let places = actuals
            .iter()
            .filter_map(|actual| match actual {
                Actual::Place(place) => Some(lineage(self.machine, &tables.places, *place)),
                _ => None,
            })
            .collect::<Checked<Vec<_>>>()?;
        Ok(AtCleanupCall {
            inputs: AtCall {
                storage: self,
                references,
                tables,
                scalars: crate::scalar_actuals(actuals),
                places,
                callee_formals: formals,
                extent_owner,
                site: None,
                block,
                up_to,
                concerns,
            },
            edge,
            action_ordinal,
        })
    }

    pub(in crate::storage::places) fn cleanup_backing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        edge: EdgeId,
        ordinal: u32,
        concerns: Construct,
    ) -> Checked<Backing> {
        self.optional_cleanup_backing(references, place, edge, ordinal, concerns)?
            .ok_or_else(|| {
                crate::refusal(
                    crate::storage::owned_cleanup::storage_family_refusal_reason(
                        "captured storage family is empty",
                    ),
                    self.machine,
                    concerns,
                    "captured storage family is empty",
                )
            })
    }

    /// Like `cleanup_backing`, returning `Ok(None)` when every arrival of the
    /// reference slot came from an inactive sum case (`Empty`).
    pub(in crate::storage::places) fn optional_cleanup_backing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        edge: EdgeId,
        ordinal: u32,
        concerns: Construct,
    ) -> Checked<Option<Backing>> {
        let (block, before) = self.graph.locate(ProgramPoint::BeforeCleanup {
            edge,
            action_ordinal: ordinal,
        })?;
        let borrowed_arrival = self.is_borrowed_arrival(place.root, concerns)?;
        if !borrowed_arrival && !place.segments.contains(&Segment::Referent) {
            return Ok(Some(Backing::direct(place.clone())));
        }
        let split = place
            .segments
            .iter()
            .position(|segment| matches!(segment, Segment::RuntimeIndex { .. } | Segment::Extent))
            .unwrap_or(place.segments.len());
        let (prefix, suffix) = place.segments.split_at(split);
        if suffix.contains(&Segment::Referent) {
            return Err(self.unsupported(
                concerns,
                "cleanup backing crosses a permission beneath an unresolved selector",
            ));
        }
        let descriptor = Lineage {
            root: place.root,
            segments: prefix.to_vec(),
        }
        .descriptor_location()
        .ok_or_else(|| {
            self.foreign(
                concerns,
                "cleanup observation needs an exact captured storage path",
            )
        })?;
        let addresses = match references.captured_storage_family_at(
            self.machine,
            (block, crate::position(before, self.machine)?),
            terminal_psi::InvocationOwner::Cleanup {
                edge,
                action_ordinal: ordinal,
            },
            &descriptor,
        ) {
            Ok(addresses) => addresses,
            Err("captured storage family is empty") => return Ok(None),
            Err(detail) => {
                return Err(crate::refusal(
                    crate::storage::owned_cleanup::storage_family_refusal_reason(detail),
                    self.machine,
                    concerns,
                    detail,
                ));
            }
        };
        let owner = if borrowed_arrival && !place.segments.contains(&Segment::Referent) {
            match self.root_kind(place.root, concerns)? {
                StructuralPlaceKind::BlockParameter { block, .. } => Some(block),
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::Result
                | StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
            }
        } else {
            None
        };
        self.captured_backing(place, suffix, addresses, owner, concerns)
            .map(Some)
    }

    fn cleanup_untouched(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        edge: EdgeId,
        ordinal: u32,
        concerns: Construct,
    ) -> Checked<bool> {
        let place = self.cleanup_backing(references, place, edge, ordinal, concerns)?;
        Ok(self
            .cleanup_writes_on_edge_up_to(edge, ordinal, false)
            .iter()
            .all(|write| {
                !crate::places::overlap(
                    &self.field_overlaps,
                    &place,
                    &Backing::direct(Lineage {
                        root: write.backing.root,
                        segments: write.backing.path.clone(),
                    }),
                )
            }))
    }

    pub(in crate::storage::places) fn cleanup_at_point(
        &self,
        asked: Asked<'_>,
        watched: &Backing,
        block: BlockId,
        point: ProgramPoint,
    ) -> Checked<Option<Reached>> {
        let (edge, limit) = match point {
            ProgramPoint::BeforeCleanup {
                edge,
                action_ordinal,
            } => (edge, Some((action_ordinal, false))),
            ProgramPoint::AfterCleanup {
                edge,
                action_ordinal,
            } => (edge, Some((action_ordinal, true))),
            ProgramPoint::Edge(edge) => (edge, None),
            ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_) => return Ok(None),
        };
        if self.graph.locate(point)?.0 != block {
            return Ok(None);
        }
        let writes = match limit {
            Some((action_ordinal, inclusive)) => {
                self.cleanup_writes_on_edge_up_to(edge, action_ordinal, inclusive)
            }
            None => self.cleanup_writes_for_edge(edge),
        };
        let mut changed = false;
        for write in writes {
            let written = Backing::direct(Lineage {
                root: write.backing.root,
                segments: write.backing.path.clone(),
            });
            if !crate::places::overlap(&self.field_overlaps, watched, &written)
                || (write.content == Content::Vacated
                    && written.only_carrier_above_referent(self, watched))
            {
                continue;
            }
            let ends = cleanup_write_ends(asked, watched, &written);
            if write.content == Content::Vacated {
                // A payload vacancy does not change its enclosing sum's tag.
                if !matches!(asked, Asked::Case(..)) || ends {
                    return Ok(Some(Reached::Unestablished));
                }
            }
            changed |= ends;
        }
        Ok(changed.then_some(match asked {
            Asked::Window { .. } => Reached::Closed,
            Asked::Contents(_) | Asked::Case(..) => Reached::Unknown,
        }))
    }

    /// A write on any selected arrival prevents old operation contents from
    /// answering a later read. The normal callee establishes valid storage,
    /// but a new scalar identity requires an actual read or postcondition.
    pub(in crate::storage::places) fn cleanup_arrival(
        &self,
        asked: Asked<'_>,
        watched: &Backing,
        source: BlockId,
        target: BlockId,
    ) -> Checked<Option<Reached>> {
        let predecessor = self.block(source)?;
        if self.cleanup_writes.is_empty() {
            return Ok(None);
        }
        let mut edges = predecessor.terminator.successor_edges();
        edges.retain(|(_, into)| *into == target);
        if edges.is_empty() {
            return Ok(None);
        }
        let is_window = matches!(asked, Asked::Window { .. });
        let mut changed = false;
        let mut all_edges_restored = true;
        for &(edge, _) in &edges {
            let mut edge_restored = false;
            for write in self.cleanup_writes_for_edge(edge) {
                if !watched
                    .possible_regions()
                    .any(|region| region.root == write.backing.root)
                {
                    continue;
                }
                let written = Backing::direct(Lineage {
                    root: write.backing.root,
                    segments: write.backing.path.clone(),
                });
                if !crate::places::overlap(&self.field_overlaps, watched, &written)
                    || (write.content == Content::Vacated
                        && written.only_carrier_above_referent(self, watched))
                {
                    continue;
                }
                let ends = cleanup_write_ends(asked, watched, &written);
                if write.content == Content::Vacated {
                    // A payload vacancy does not change its enclosing sum's tag.
                    if !matches!(asked, Asked::Case(..)) || ends {
                        return Ok(Some(Reached::Unestablished));
                    }
                }
                changed |= ends;
                edge_restored |= ends;
            }
            all_edges_restored &= edge_restored;
        }
        if is_window {
            // Every actual incoming edge must restore this exact captured owner.
            // One alternative's write cannot close another alternative's window.
            return Ok(all_edges_restored.then_some(Reached::Closed));
        }
        Ok(changed.then_some(Reached::Unknown))
    }
}

/// Possible writes retire old observations. Only definite coverage can
/// restore a window; equal lists of possible addresses do not prove that.
fn cleanup_write_ends(asked: Asked<'_>, watched: &Backing, written: &Backing) -> bool {
    match asked {
        Asked::Contents(_) => true,
        // A write proved strictly below the sum changes its payload, not its tag.
        Asked::Case(..) => {
            !watched.definitely_contains(written) || written.definitely_contains(watched)
        }
        Asked::Window { .. } => written.definitely_contains(watched),
    }
}

impl<'a> AtCleanupCall<'_, 'a> {
    /// The backing a cleanup clause reads at `path` beneath `root`, refused
    /// with `changed` when an earlier action of the same roster wrote it.
    fn untouched(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        changed: &'static str,
    ) -> Result<Backing, crate::Unbound> {
        let actual = self.inputs.actual(root, path)?;
        if !self
            .inputs
            .storage
            .cleanup_untouched(
                self.inputs.references,
                &actual,
                self.edge,
                self.action_ordinal,
                self.inputs.concerns,
            )
            .map_err(crate::Unbound::Refused)?
        {
            return Err(crate::Unbound::Unproved(changed));
        }
        self.inputs
            .storage
            .cleanup_backing(
                self.inputs.references,
                &actual,
                self.edge,
                self.action_ordinal,
                self.inputs.concerns,
            )
            .map_err(crate::Unbound::Refused)
    }

    /// The observation of `place` just before this cleanup action.
    fn before_cleanup<'p>(&'p mut self, place: &'p Lineage) -> Held<'p, 'a> {
        let mut held = self.inputs.held_at(place);
        held.point = Some(ProgramPoint::BeforeCleanup {
            edge: self.edge,
            action_ordinal: self.action_ordinal,
        });
        held
    }
}

impl crate::Bindings for AtCleanupCall<'_, '_> {
    type Error = crate::Unbound;
    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Self::Error> {
        self.inputs.value(id, scalar_type)
    }
    fn field(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let actual = self.untouched(
            root,
            path,
            "cleanup requirement needs a fresh value after a preceding action's write",
        )?;
        self.before_cleanup(&actual.place)
            .observation(&actual.place, scalar_type)
    }
    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        let actual = self.untouched(root, path, "cleanup extent changed in a preceding action")?;
        self.before_cleanup(&actual.place)
            .extent_of(&actual.place, scalar_type)
    }
    fn case(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Self::Error> {
        self.inputs.case(version, root, path, case)
    }
}
