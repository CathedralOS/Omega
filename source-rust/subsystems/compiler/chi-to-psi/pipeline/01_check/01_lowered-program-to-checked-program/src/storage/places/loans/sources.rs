// Resolves loan source lenders, backing regions (storage, provider, immutable
// image), call-argument and reference-formation loan rows, and stored-view
// mediation rules.

use super::super::lineage;
use super::*;
use semantic_vocabulary::StructuralPlaceKind;
use terminal_check_tables::edges::Actual;

impl<'a> super::super::Storage<'a> {
    /// During one call, a reference held in a borrowed record may be
    /// reborrowed through the local descriptor that actually holds its
    /// exclusive loan. The field still supplies its own checked input loan.
    pub(super) fn borrows_stored_input_through(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        call: &Formed,
        carrier: &Formed,
    ) -> bool {
        if call.invocation.is_none()
            || call.lifetime.is_some()
            || call.returned_by.is_some()
            || call.lender != Lender::Incoming
            || !call.permitted
            || carrier.invocation.is_some()
            || carrier.access != ReferenceAccess::Mutable
        {
            return false;
        }
        let (Some(source), Some(live)) = (
            call.from.as_ref().and_then(
                terminal_semantics::descriptor_results::DescriptorContentsQuery::exact_location,
            ),
            &carrier.lifetime,
        ) else {
            return false;
        };
        let [
            DescriptorPathSegment::Referent,
            DescriptorPathSegment::Field(field),
        ] = source.path.as_slice()
        else {
            return false;
        };
        let local = DescriptorLocation::whole(source.root);
        if !live
            .authorized
            .get(&call.at)
            .is_some_and(|names| names.contains(&local))
            || !live
                .surviving
                .get(&call.at)
                .is_some_and(|names| names.contains(&local))
        {
            return false;
        }
        let (Some(parent), Some(target)) = (
            carrier
                .lineage
                .is_pure_storage()
                .then(|| carrier.lineage.storage())
                .flatten(),
            call.lineage
                .is_pure_storage()
                .then(|| call.lineage.storage())
                .flatten(),
        ) else {
            return false;
        };
        let slot = super::super::Lineage {
            root: source.root,
            segments: source.path.clone(),
        };
        let Ok(slot) = self.backing(
            references,
            &slot,
            call.at.0,
            call.at.1 as usize,
            Construct::Obligation(call.obligation),
        ) else {
            return false;
        };
        let (Some(parent_place), Some(slot_place), Some(target_place)) = (
            parent.single_place(),
            slot.single_place(),
            target.single_place(),
        ) else {
            return false;
        };
        // The record covers the field containing the reference. The target
        // crosses that exact slot using the independent permission it holds.
        parent_place.root == slot_place.root
            && slot_place.root == target_place.root
            && slot_place
                .segments
                .strip_prefix(parent_place.segments.as_slice())
                == Some(&[DescriptorPathSegment::Field(*field)][..])
            && target_place
                .segments
                .strip_prefix(slot_place.segments.as_slice())
                == Some(&[DescriptorPathSegment::Referent][..])
            && parent.strictly_contains(&slot)
    }

    /// A view stored in a field of a captured element lends its payload by
    /// the permission the view itself holds, as `records` of the captured
    /// `partitions[selected]` does. The captured element's exclusive loan
    /// covers the field holding that view, not the payload behind it, so
    /// the two loans name different storage. This recognizes the payload
    /// loan by its formation: its descriptor is an inline field path
    /// beneath a root the carrier's loan authorizes where the payload loan
    /// forms. A reborrow of the carrier, such as the local
    /// `output = @mutable partitions[..]`, may hold that root instead: it
    /// lends the carrier's own storage, so it authorizes for the carrier.
    pub(super) fn borrows_stored_view_through(
        &self,
        payload: &Formed,
        carrier: &Formed,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
    ) -> bool {
        if payload.invocation.is_some()
            || payload.returned_by.is_some()
            || payload.lender != Lender::Incoming
            || !payload.permitted
            || carrier.invocation.is_some()
            || carrier.access != ReferenceAccess::Mutable
            || carrier.obligation == payload.obligation
        {
            return false;
        }
        let Some((root, _)) = self.stored_view_slot(payload) else {
            return false;
        };
        let holder = DescriptorLocation::whole(root);
        let holds = |loan: &Formed| {
            loan.lifetime.as_ref().is_some_and(|live| {
                live.authorized
                    .get(&payload.at)
                    .is_some_and(|names| names.contains(&holder))
                    && live
                        .surviving
                        .get(&payload.at)
                        .is_some_and(|names| names.contains(&holder))
            })
        };
        holds(carrier)
            || formed.iter().any(|reborrow| {
                reborrow.invocation.is_none()
                    && reborrow.access == ReferenceAccess::Mutable
                    && reborrow.obligation != payload.obligation
                    && holds(reborrow)
                    && self
                        .descends(reborrow, carrier, formed, by_obligation)
                        .unwrap_or(false)
            })
    }

    /// The inline slot holding the view whose payload a retained loan
    /// lends: its descriptor is an inline field path beneath a root, followed
    /// only by the selection of the view's element.
    fn stored_view_slot(
        &self,
        payload: &Formed,
    ) -> Option<(semantic_vocabulary::PlaceId, Vec<DescriptorPathSegment>)> {
        use terminal_semantics::descriptor_lifetimes::DescriptorContentsStep;
        let descriptor = payload.from.as_ref()?;
        let inline = descriptor
            .steps
            .iter()
            .take_while(|step| {
                matches!(
                    step,
                    DescriptorContentsStep::Address(
                        DescriptorPathSegment::Field(_)
                            | DescriptorPathSegment::Case(_)
                            | DescriptorPathSegment::FixedIndex(_)
                    )
                )
            })
            .count();
        if inline == 0
            || !descriptor.steps[inline..]
                .iter()
                .all(|step| matches!(step, DescriptorContentsStep::Element { .. }))
        {
            return None;
        }
        let structural_type = self.root_type(descriptor.root, Construct::Machine).ok()?;
        let slot = descriptor.steps[..inline]
            .iter()
            .filter_map(|step| match step {
                DescriptorContentsStep::Address(segment) => Some(*segment),
                DescriptorContentsStep::Element { .. } => None,
            })
            .collect::<Vec<_>>();
        self.type_index
            .descriptor_location_type(structural_type, &slot)
            .and_then(|slot| self.declaration(slot, Construct::Machine).ok())
            .is_some_and(|slot| slot.shape.is_view_descriptor())
            .then_some((descriptor.root, slot))
    }

    /// A write-only argument of a call replaces its holder for the call
    /// alone, so it leaves a payload already lent through that holder alone.
    pub(super) fn write_only_call_spares(&self, call: &Formed, payload: &Formed) -> bool {
        call.invocation.is_some()
            && call.access == ReferenceAccess::WriteOnly
            && call.lifetime.is_none()
            && call.obligation != payload.obligation
            && call.lineage.is_pure_storage()
            && call.lineage.storage().is_some_and(|region| {
                region
                    .single_place()
                    .is_some_and(|holder| self.replacing_spares_stored_payload(payload, holder))
            })
    }

    /// Whether the operation at `at` releases the descriptor stored at `slot`.
    pub(super) fn releases_view_slot(
        &self,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        slot: &super::super::Lineage,
    ) -> bool {
        self.lowered
            .block(&at.0)
            .and_then(|block| block.operations.get(at.1 as usize))
            .is_some_and(|operation| {
                matches!(
                    &operation.kind,
                    terminal_psi::OperationKind::ReleaseReference { source, path }
                        if self
                            .stored_at(*source, path, Construct::Operation(operation.id))
                            .is_ok_and(|released| &released == slot)
                )
            })
    }

    /// Replacing a holder without reading it overwrites the view descriptors
    /// stored in it, never the payload behind them. A write-only borrow
    /// cannot recover the old descriptor, so the payload a retained loan
    /// already took through that descriptor stays out of its reach
    /// (expressions.md: "Mutating a selector or reference binding while
    /// evaluating the right-hand side does not redirect the store").
    pub(super) fn replacing_spares_stored_payload(
        &self,
        payload: &Formed,
        replaced: &super::super::Lineage,
    ) -> bool {
        payload.invocation.is_none()
            && payload.returned_by.is_none()
            && payload.permitted
            && self.stored_view_slot(payload).is_some_and(|(root, slot)| {
                root == replaced.root && slot.starts_with(&replaced.segments)
            })
    }

    pub(in crate::storage::places) fn borrowed_resource(
        &self,
        parameter: &terminal_psi::StructuralParameterDeclaration,
    ) -> BorrowedResource {
        if terminal_semantics::borrowed_view_payload_parameter(parameter, self.type_index) {
            BorrowedResource::ViewPayload
        } else {
            BorrowedResource::Storage
        }
    }
    pub(super) fn borrow_backing(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &super::super::Lineage,
        path: &[terminal_psi::StructuralPathSegment],
        resource: BorrowedResource,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<LoanRegion> {
        // A descriptor home and its captured payload can be borrowed at the
        // same time. Follow the backing only when the operation lends it.
        let element = self
            .type_index
            .view_element_descriptor_prefix(self.root_type(raw.root, concerns)?, &raw.segments)
            .map_err(|reason| self.foreign(concerns, reason))?;
        let shape = self.shape(raw, concerns)?;
        let is_view = matches!(shape, super::super::Shape::View)
            || matches!(shape, super::super::Shape::Typed(ty)
                if self.type_index.is_descriptor(ty));
        if matches!(resource, BorrowedResource::Storage) || !is_view {
            if let Some(position) = element {
                let prefix = super::super::Lineage {
                    root: raw.root,
                    segments: raw.segments[..position].to_vec(),
                };
                let prefix_path = path.get(..position).ok_or_else(|| {
                    self.foreign(concerns, "indexed borrow lost its canonical source path")
                })?;
                let captured =
                    self.capture_payload(references, &prefix, prefix_path, at, concerns)?;
                if !captured.exact || !captured.region.is_pure_storage() {
                    return Ok(captured.region);
                }
            } else {
                let region = self.storage_loan_region(references, raw, at, concerns)?;
                if !path.iter().any(|step| step.runtime_index().is_some())
                    || !region.is_pure_storage()
                    || !region.storage().is_some_and(Backing::needs_index_capture)
                {
                    return Ok(region);
                }
            }
            if path.len() != raw.segments.len() {
                return Err(self.foreign(concerns, "indexed borrow lost its canonical source path"));
            }
            // An indexed borrow must carry the selector proof and formation
            // point from the actual argument, including indices following
            // a reference returned by an earlier call.
            let origins = references
                .borrowed_source_storage_family(self.machine, at, raw.root, path)
                .map_err(|detail| self.foreign(concerns, detail))?;
            return self
                .captured_backing(raw, &[], origins, None, concerns)
                .map(LoanRegion::storage_only);
        }
        self.capture_payload(references, raw, path, at, concerns)
            .map(|capture| capture.region)
    }

    /// Resolve the loan region touched by a `StorageEffect::Payload` whose
    /// descriptor place is already normalized into a `Lineage`, preserving its
    /// exact field and element segments rather than querying `raw.root` alone.
    pub(super) fn payload_effect_backing(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &super::super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<LoanRegion> {
        let element = self
            .type_index
            .view_element_descriptor_prefix(self.root_type(raw.root, concerns)?, &raw.segments)
            .map_err(|reason| self.foreign(concerns, reason))?;
        let shape = self.shape(raw, concerns)?;
        let is_view = matches!(shape, super::super::Shape::View)
            || matches!(shape, super::super::Shape::Typed(ty)
                if self.type_index.is_descriptor(ty));
        if is_view {
            let query = self.lineage_contents_query_with(raw, true, concerns)?;
            return self
                .capture_payload_query(references, raw, None, &query, at, concerns)
                .map(|capture| capture.region);
        }
        if let Some(position) = element {
            let prefix = super::super::Lineage {
                root: raw.root,
                segments: raw.segments[..position].to_vec(),
            };
            let query = self.lineage_contents_query_with(&prefix, true, concerns)?;
            let captured =
                self.capture_payload_query(references, &prefix, None, &query, at, concerns)?;
            if !captured.exact || !captured.region.is_pure_storage() {
                return Ok(captured.region);
            }
        }
        self.storage_loan_region(references, raw, at, concerns)
    }

    pub(super) fn capture_payload(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &super::super::Lineage,
        path: &[terminal_psi::StructuralPathSegment],
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<PayloadCapture> {
        use terminal_semantics::descriptor_results::descriptor_contents_query;
        let query = descriptor_contents_query(
            self.types,
            raw.root,
            self.root_type(raw.root, concerns)?,
            path,
            None,
        )
        .ok_or_else(|| self.foreign(concerns, "view loan has no exact descriptor coordinate"))?;
        self.capture_payload_query(references, raw, Some(path), &query, at, concerns)
    }

    pub(super) fn capture_payload_query(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &super::super::Lineage,
        path: Option<&[terminal_psi::StructuralPathSegment]>,
        query: &terminal_semantics::descriptor_results::DescriptorContentsQuery,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<PayloadCapture> {
        use terminal_semantics::descriptor_results::{
            DescriptorCallOrigin, DescriptorSourceOrigin,
        };
        let origins = references
            .try_symbolic_contents_origins(self.machine, at, query)
            .map_err(|error| {
                use terminal_semantics::descriptor_results::DescriptorReadError;
                match error {
                    DescriptorReadError::Unestablished(detail) => crate::refusal(
                        RefusalReason::Unestablished,
                        self.machine,
                        concerns,
                        &detail,
                    ),
                    DescriptorReadError::Unavailable(detail) => self.foreign(concerns, &detail),
                }
            })?;
        if origins.is_empty() {
            return Err(self.foreign(concerns, "view loan has no original payload correspondence"));
        }
        if let Some(literals) = origins
            .iter()
            .map(|source| match source {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                    machine,
                    place,
                }) => Some((*machine, *place)),
                DescriptorSourceOrigin::OwnerBacking(_)
                | DescriptorSourceOrigin::Provider(_)
                | DescriptorSourceOrigin::Backing(_)
                | DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::IncomingContents { .. } => None,
            })
            .collect::<Option<Vec<_>>>()
        {
            return Ok(PayloadCapture {
                region: LoanRegion::immutable_images(literals),
                exact: false,
            });
        }
        let provider_access = || {
            let effective_path = match path {
                Some(path) => Some(path.to_vec()),
                None => self.root_type(raw.root, concerns).ok().and_then(|root_ty| {
                    let loc = raw.descriptor_location()?;
                    self.type_index.descriptor_path(root_ty, &loc.path)
                }),
            };
            effective_path
                .and_then(|path| {
                    terminal_semantics::structural_projection_authority(
                        self.lowered,
                        self.types,
                        &terminal_psi::StructuralArgument {
                            place: raw.root,
                            path: path.into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                    )
                })
                .unwrap_or(StructuralAccess::SharedBorrow)
        };
        if origins
            .iter()
            .all(|source| matches!(source, DescriptorSourceOrigin::Provider(_)))
        {
            let access = provider_access();
            let _ = self.provider_permission(references, at, query, access, concerns)?;
            let owner_backing = self.provider_lifetime_backing(&origins, raw, concerns);
            return Ok(PayloadCapture {
                region: LoanRegion::provider_with_backing(access, owner_backing),
                exact: false,
            });
        }
        let mut parts = Vec::with_capacity(origins.len());
        let mut remaining = Vec::new();
        for origin in origins {
            if let DescriptorSourceOrigin::Backing(native) = &origin
                && let Some(backing) =
                    self.local_native_slice_backing(references, native, concerns)?
            {
                parts.push(backing);
            } else {
                remaining.push(origin);
            }
        }
        let mut exact = parts.is_empty();
        let mut providers = Vec::new();
        let mut literals = Vec::new();
        for origin in remaining {
            if let DescriptorSourceOrigin::Backing(bound) = &origin
                && parts
                    .iter()
                    .any(|part| part.covers_native_address_bound(bound))
            {
                continue;
            }
            let next = match &origin {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) => {
                    let path = match projection.captured_storage_path() {
                        Some(path) => path,
                        None => {
                            exact = false;
                            // The alias bound may end before the selected row.
                            // Replay the captured inline field to check ancestry,
                            // keeping the original window for overlap checks.
                            let position_exists = |(block, position)| {
                                // Calls can capture at the terminator.
                                self.block(block)
                                    .is_ok_and(|body| (position as usize) <= body.operations.len())
                            };
                            let array = projection.captured_indexed_window_backing(position_exists);
                            let enclosing_only = array.is_none();
                            if let Some(backing) = array.or_else(|| {
                                projection.captured_window_element_enclosure(position_exists)
                            }) && !self.is_borrowed_arrival(*source, concerns)?
                            {
                                let address = DescriptorCallOrigin::Argument {
                                    source: *source,
                                    projection: backing,
                                };
                                let region =
                                    self.captured_backing(raw, &[], vec![address], None, concerns)?;
                                let window = region.with_window_projection(projection.clone());
                                parts.push(if enclosing_only {
                                    window.into_enclosing_region()
                                } else {
                                    window
                                });
                                continue;
                            }
                            projection
                                .enclosing_storage()
                                .ok_or_else(|| {
                                    self.unsupported(
                                        concerns,
                                        "view loan has unresolved payload projection",
                                    )
                                })?
                                .path
                        }
                    };
                    self.backing(
                        references,
                        &self.stored_at(*source, &path, concerns)?,
                        at.0,
                        at.1 as usize,
                        concerns,
                    )?
                    .with_window_projection(projection.clone())
                }
                DescriptorSourceOrigin::OwnerBacking(_)
                | DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::IncomingContents { .. } => {
                    if matches!(origin, DescriptorSourceOrigin::OwnerBacking(_)) {
                        exact = false;
                    }
                    let window_projection = match &origin {
                        DescriptorSourceOrigin::IncomingContents { query, projection } => {
                            exact &= query.exact_location().is_some()
                                && projection.captured_storage_path().is_some();
                            Some(projection.clone())
                        }
                        DescriptorSourceOrigin::IncomingSlot(_) => {
                            Some(terminal_semantics::borrowed_storage::Projection::new(&[]))
                        }
                        DescriptorSourceOrigin::OwnerBacking(_)
                        | DescriptorSourceOrigin::Provider(_)
                        | DescriptorSourceOrigin::Backing(_) => None,
                    };
                    let backing = Backing::direct(self.incoming_view_backing(&origin, concerns)?);
                    match window_projection {
                        Some(projection) => backing.with_window_projection(projection),
                        None => backing,
                    }
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                    machine,
                    place,
                }) => {
                    // Retain immutable image provenance in the normalized origin
                    // set without inventing a borrowed storage region for it.
                    exact = false;
                    literals.push((*machine, *place));
                    continue;
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty) => {
                    exact = false;
                    continue;
                }
                DescriptorSourceOrigin::Backing(
                    DescriptorCallOrigin::NativeAddress { place, .. }
                    | DescriptorCallOrigin::AccessFormation { place, .. },
                ) => {
                    exact = false;
                    self.backing(
                        references,
                        &self.stored_at(*place, &[], concerns)?,
                        at.0,
                        at.1 as usize,
                        concerns,
                    )?
                }
                DescriptorSourceOrigin::Provider(_) => {
                    exact = false;
                    providers.push(origin);
                    continue;
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Invocation { .. }) => {
                    return Err(self.unsupported(
                        concerns,
                        "view loan has unserved invocation backing correspondence",
                    ));
                }
            };
            parts.push(next);
        }
        // Keep the descriptor fallback for an empty payload with no other
        // storage. Pure literal and provider results were handled above.
        if parts.is_empty() && providers.is_empty() && literals.is_empty() {
            parts.push(Backing::direct(raw.clone()));
        }
        let storage = if parts.is_empty() {
            None
        } else {
            Some(Backing::union(raw, parts).map_err(|detail| self.foreign(concerns, detail))?)
        };
        let provider = (!providers.is_empty()).then(provider_access);
        // A joined provider view carries its own grant. The input the call
        // keeps alive only owes its lifetime, and need not own those bytes.
        if storage.is_some() && provider == Some(StructuralAccess::SharedBorrow) {
            let descriptor = query.exact_location().ok_or_else(|| {
                self.unsupported(concerns, "joined provider view needs an exact descriptor")
            })?;
            let grant = references
                .provider_access_for_origins(self.module, self.lowered, &descriptor, &providers)
                .map_err(|reason| self.loan_source_refusal(concerns, reason))?;
            if grant != provider {
                return Err(self.foreign(concerns, "joined view lacks its provider permission"));
            }
        }
        if provider.is_none() && literals.is_empty() {
            exact &= storage
                .as_ref()
                .is_some_and(|backing| backing.single_place().is_some());
        } else {
            exact = false;
        }
        let region = LoanRegion::from_parts(storage, literals, provider);
        Ok(PayloadCapture { region, exact })
    }

    pub(super) fn storage_loan_region(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &super::super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<LoanRegion> {
        // Keep the access the provider granted when judging conflicts.
        if let Some((_, access, owner_backing)) =
            self.provider_referent_with_backing(references, raw, at, concerns)?
        {
            return Ok(LoanRegion::provider_with_backing(access, owner_backing));
        }
        let backing = self.backing(references, raw, at.0, at.1 as usize, concerns)?;
        if let Some(resolved) = backing.single_place() {
            let root_type = self.root_type(resolved.root, concerns)?;
            // A post-`backing` lineage can legitimately chain through earlier
            // captured view elements or stored references (such as
            // `partitions[selected].records[position]` or
            // `items[i].state.Referent`). Use the innermost view descriptor
            // after the last `Referent`, if any.
            if let Some(position) = self
                .type_index
                .resolved_view_element_descriptor_prefix(root_type, &resolved.segments)
                .map_err(|reason| self.foreign(concerns, reason))?
            {
                let prefix = super::super::Lineage {
                    root: resolved.root,
                    segments: resolved.segments[..position].to_vec(),
                };
                let query = self.lineage_contents_query(&prefix, concerns)?;
                let captured_at = backing
                    .captured_arguments()
                    .and_then(|args| match args.as_slice() {
                        [(_, projection)] => projection.captured_at,
                        _ => None,
                    })
                    .unwrap_or(at);
                let captured = self.capture_payload_query(
                    references,
                    &prefix,
                    None,
                    &query,
                    captured_at,
                    concerns,
                )?;
                if !captured.exact {
                    return Ok(captured.region);
                }
            }
        }
        Ok(LoanRegion::storage_only(backing))
    }

    /// Recover the referent's type and access from the admitted provider permission.
    pub(in crate::storage::places) fn provider_referent(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &super::super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<Option<(semantic_vocabulary::StructuralTypeId, StructuralAccess)>> {
        Ok(self
            .external_referent(references, raw, at, concerns)?
            .and_then(|(referent, access, source)| {
                matches!(source, ExternalReferent::Provider).then_some((referent, access))
            }))
    }

    pub(in crate::storage::places) fn provider_referent_with_backing(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &super::super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        concerns: Construct,
    ) -> Checked<
        Option<(
            semantic_vocabulary::StructuralTypeId,
            StructuralAccess,
            Option<Backing>,
        )>,
    > {
        let Some((referent, access)) = self.provider_referent(references, raw, at, concerns)?
        else {
            return Ok(None);
        };
        let descriptor = match self.reference_parent(raw, concerns) {
            Ok(Some((_, _, descriptor))) => Some(descriptor),
            _ if !raw
                .segments
                .contains(&terminal_check_tables::bindings::Segment::Referent)
                && self
                    .is_borrowed_arrival(raw.root, concerns)
                    .unwrap_or(false) =>
            {
                Some(terminal_semantics::descriptor_lifetimes::DescriptorLocation::whole(raw.root))
            }
            _ => None,
        };
        let owner_backing = descriptor
            .and_then(|descriptor| {
                references.symbolic_source_origins(self.machine, at, &descriptor)
            })
            .and_then(|origins| self.provider_lifetime_backing(&origins, raw, concerns));
        Ok(Some((referent, access, owner_backing)))
    }

    fn provider_lifetime_backing(
        &self,
        origins: &[terminal_semantics::descriptor_results::DescriptorSourceOrigin],
        raw: &super::super::Lineage,
        concerns: Construct,
    ) -> Option<Backing> {
        use terminal_semantics::descriptor_lifetimes::DescriptorPathSegment;
        use terminal_semantics::descriptor_results::{
            DescriptorCallOrigin, DescriptorSourceOrigin,
        };
        let mut parts: Vec<Backing> = Vec::new();
        let mut stack: Vec<&DescriptorSourceOrigin> = origins.iter().collect();
        while let Some(origin) = stack.pop() {
            match origin {
                DescriptorSourceOrigin::Provider(provider) => {
                    if provider.lifetime_dependencies.is_empty() {
                        return None;
                    }
                    for debt in &provider.lifetime_dependencies {
                        stack.push(&debt.origin);
                    }
                }
                DescriptorSourceOrigin::Backing(
                    call_origin @ DescriptorCallOrigin::Argument { .. },
                ) => {
                    let backing = self
                        .captured_backing(raw, &[], vec![call_origin.clone()], None, concerns)
                        .ok()?;
                    parts.push(backing);
                }
                DescriptorSourceOrigin::IncomingSlot(slot) => {
                    let segments: Option<Vec<_>> = slot
                        .path
                        .iter()
                        .map(|step| match step {
                            DescriptorPathSegment::Field(id) => {
                                Some(terminal_check_tables::bindings::Segment::Field(*id))
                            }
                            DescriptorPathSegment::FixedIndex(element_index) => {
                                Some(terminal_check_tables::bindings::Segment::FixedIndex(
                                    *element_index,
                                ))
                            }
                            DescriptorPathSegment::Case(id) => {
                                Some(terminal_check_tables::bindings::Segment::Case(*id))
                            }
                            DescriptorPathSegment::Referent => {
                                Some(terminal_check_tables::bindings::Segment::Referent)
                            }
                            DescriptorPathSegment::UnknownContents
                            | DescriptorPathSegment::FixedRange { .. }
                            | DescriptorPathSegment::RuntimeIndex { .. }
                            | DescriptorPathSegment::Extent
                            | DescriptorPathSegment::RepresentationView { .. }
                            | DescriptorPathSegment::AnyElement => None,
                        })
                        .collect();
                    let lineage = super::super::Lineage {
                        root: slot.root,
                        segments: segments?,
                    };
                    parts.push(Backing::direct(lineage));
                }
                DescriptorSourceOrigin::OwnerBacking(_)
                | DescriptorSourceOrigin::Backing(_)
                | DescriptorSourceOrigin::IncomingContents { .. } => {
                    return None;
                }
            }
        }
        if parts.is_empty() {
            return None;
        }
        Backing::union(raw, parts).ok()
    }

    /// Identify the external permission at this use. Its access determines whether
    /// the caller can read existing contents or only write the destination.
    pub(in crate::storage::places) fn external_referent(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &super::super::Lineage,
        at: DescriptorPosition,
        concerns: Construct,
    ) -> Checked<
        Option<(
            semantic_vocabulary::StructuralTypeId,
            StructuralAccess,
            ExternalReferent,
        )>,
    > {
        use terminal_semantics::descriptor_results::{
            DescriptorCallOrigin, DescriptorSourceOrigin,
        };
        let Some((access, referent, descriptor)) = (match self.reference_parent(raw, concerns) {
            Ok(Some(parent)) => Some(parent),
            _ if !raw
                .segments
                .contains(&terminal_check_tables::bindings::Segment::Referent)
                && self
                    .is_borrowed_arrival(raw.root, concerns)
                    .unwrap_or(false) =>
            {
                let Some(access) = self.incoming(raw.root) else {
                    return Ok(None);
                };
                let referent = self.root_type(raw.root, concerns)?;
                let descriptor =
                    terminal_semantics::descriptor_lifetimes::DescriptorLocation::whole(raw.root);
                Some((access, referent, descriptor))
            }
            _ => None,
        }) else {
            return Ok(None);
        };
        if access == StructuralAccess::Owned {
            return Ok(None);
        }
        let Some(origins) = references.symbolic_source_origins(self.machine, at, &descriptor)
        else {
            return Ok(None);
        };
        if origins.is_empty() {
            return Ok(None);
        }
        if origins
            .iter()
            .all(|source| matches!(source, DescriptorSourceOrigin::Provider(_)))
        {
            let query =
                terminal_semantics::descriptor_results::DescriptorContentsQuery::from_location(
                    &descriptor,
                );
            self.provider_permission(references, at, &query, access, concerns)?;
            return Ok(Some((referent, access, ExternalReferent::Provider)));
        }
        if !matches!(access, terminal_psi::reading_borrow_pair_pattern!()) {
            return Ok(None);
        }
        let native = |source: &DescriptorSourceOrigin| {
            matches!(
                source,
                DescriptorSourceOrigin::Backing(
                    DescriptorCallOrigin::NativeAddress { .. }
                        | DescriptorCallOrigin::AccessFormation { .. }
                )
            )
        };
        let bounds = |source: &DescriptorSourceOrigin| {
            matches!(source,
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { projection, .. })
                if projection.is_native_enclosing_storage())
        };
        Ok((origins.iter().any(native)
            && origins
                .iter()
                .all(|source| native(source) || bounds(source)))
        .then_some((referent, access, ExternalReferent::Native)))
    }

    pub(super) fn provider_permission(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        query: &terminal_semantics::descriptor_results::DescriptorContentsQuery,
        access: StructuralAccess,
        concerns: Construct,
    ) -> Checked<LoanRegion> {
        if !matches!(
            terminal_semantics::borrowed_contents_loan_sources(
                self.module,
                self.lowered,
                references,
                at,
                query,
                std::iter::empty(),
            )
            .map_err(|detail| self.loan_source_refusal(concerns, detail))?,
            terminal_semantics::BorrowedLoanSources::Single(
                terminal_semantics::BorrowedLoanSource::Provider,
            )
        ) {
            return Err(self.foreign(concerns, "provider payload has no exact permission"));
        }
        Ok(LoanRegion::provider_only(access))
    }

    pub(in crate::storage::places) fn reference_parent(
        &self,
        raw: &super::super::Lineage,
        concerns: Construct,
    ) -> Checked<
        Option<(
            StructuralAccess,
            semantic_vocabulary::StructuralTypeId,
            DescriptorLocation,
        )>,
    > {
        let Some(crossing) = raw
            .segments
            .iter()
            .rposition(|step| *step == terminal_check_tables::bindings::Segment::Referent)
        else {
            return Ok(None);
        };
        let descriptor = super::super::Lineage {
            root: raw.root,
            segments: raw.segments[..crossing].to_vec(),
        };
        let super::super::Shape::Typed(row) = self.shape(&descriptor, concerns)? else {
            return Err(self.foreign(concerns, "a reborrow has no parent reference descriptor"));
        };
        let terminal_psi::StructuralTypeShape::Reference {
            access: parent,
            referent,
        } = self.declaration(row, concerns)?.shape
        else {
            return Err(self.foreign(concerns, "a reborrow crosses another value constructor"));
        };
        let descriptor = descriptor.descriptor_location().ok_or_else(|| {
            self.foreign(
                concerns,
                "reference parent has no exact static descriptor path",
            )
        })?;
        Ok(Some((parent, referent, descriptor)))
    }

    /// The parent reference a reborrow crosses, as a query over the
    /// descriptors that may hold it. A reference loaded from `values[index]`
    /// has no single descriptor address: its parent ranges over every
    /// element the runtime selector may choose, so the query keeps that
    /// selector instead of refusing the reborrow.
    fn reference_parent_contents(
        &self,
        raw: &super::super::Lineage,
        path: &[terminal_psi::StructuralPathSegment],
        concerns: Construct,
    ) -> Checked<
        Option<(
            StructuralAccess,
            terminal_semantics::descriptor_results::DescriptorContentsQuery,
        )>,
    > {
        use terminal_semantics::descriptor_results::{
            DescriptorContentsQuery, descriptor_contents_query,
        };
        let Some(crossing) = raw
            .segments
            .iter()
            .rposition(|step| *step == terminal_check_tables::bindings::Segment::Referent)
        else {
            return Ok(None);
        };
        let selected = raw.segments[..crossing].iter().any(|step| {
            matches!(
                step,
                terminal_check_tables::bindings::Segment::RuntimeIndex { .. }
            )
        });
        if !selected {
            return Ok(self
                .reference_parent(raw, concerns)?
                .map(|(parent, _, descriptor)| {
                    (parent, DescriptorContentsQuery::from_location(&descriptor))
                }));
        }
        let descriptor = super::super::Lineage {
            root: raw.root,
            segments: raw.segments[..crossing].to_vec(),
        };
        let super::super::Shape::Typed(row) = self.shape(&descriptor, concerns)? else {
            return Err(self.foreign(concerns, "a reborrow has no parent reference descriptor"));
        };
        let terminal_psi::StructuralTypeShape::Reference { access: parent, .. } =
            self.declaration(row, concerns)?.shape
        else {
            return Err(self.foreign(concerns, "a reborrow crosses another value constructor"));
        };
        let query = path
            .get(..crossing)
            .and_then(|prefix| {
                descriptor_contents_query(
                    self.types,
                    raw.root,
                    self.root_type(raw.root, concerns).ok()?,
                    prefix,
                    None,
                )
            })
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "reference parent has no exact selected descriptor path",
                )
            })?;
        Ok(Some((parent, query)))
    }

    /// The access a root's storage is held with here, when it is a borrowed
    /// formal: the declared access of its structural parameter.
    pub(in crate::storage::places) fn incoming(
        &self,
        root: semantic_vocabulary::PlaceId,
    ) -> Option<StructuralAccess> {
        terminal_semantics::structural_argument_source(self.lowered, root, 0)
            .filter(|parameter| parameter.access != StructuralAccess::Owned)
            .map(|parameter| parameter.access)
    }

    /// A permission crossing retains the descriptor's immediate resource;
    /// owning that descriptor never changes the backing into owned storage.
    pub(super) fn source_lender(
        &self,
        raw: &super::super::Lineage,
        path: &[terminal_psi::StructuralPathSegment],
        access: ReferenceAccess,
        resource: BorrowedResource,
        concerns: Construct,
    ) -> Checked<(
        Option<Lender>,
        Option<ReferenceAccess>,
        Option<terminal_semantics::descriptor_results::DescriptorContentsQuery>,
        bool,
    )> {
        use terminal_semantics::descriptor_results::{
            DescriptorContentsQuery, descriptor_contents_query,
        };
        let permitted = if let StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        } = self.root_kind(raw.root, concerns)?
        {
            access == ReferenceAccess::Shared
                && self
                    .declaration(structural_type, concerns)?
                    .shape
                    .is_shared_readable_byte_view()
        } else {
            let actual = terminal_semantics::structural_argument_source(self.lowered, raw.root, 0)
                .ok_or_else(|| {
                    self.foreign(concerns, "loan source has no actual storage authority")
                })?;
            let requested = match access {
                ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
                ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
                ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
            };
            terminal_semantics::reference_source_projection_accessible(
                self.type_index,
                actual.structural_type,
                actual.multiplicity,
                actual.access,
                path,
                requested,
            )
        };
        if matches!(resource, BorrowedResource::ViewPayload) {
            let parent = if matches!(
                self.root_kind(raw.root, concerns)?,
                StructuralPlaceKind::ByteSequenceLiteral { .. }
            ) {
                StructuralAccess::SharedBorrow
            } else {
                terminal_semantics::structural_projection_authority(
                    self.lowered,
                    self.types,
                    &terminal_psi::StructuralArgument {
                        place: raw.root,
                        path: path.into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                )
                .ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "view payload loan has no retained source permission",
                    )
                })?
            };
            let query = descriptor_contents_query(
                self.types,
                raw.root,
                self.root_type(raw.root, concerns)?,
                path,
                None,
            )
            .ok_or_else(|| {
                self.foreign(
                    concerns,
                    "view payload loan has no exact authorizing descriptor",
                )
            })?;
            return Ok((None, reference_access(parent), Some(query), permitted));
        }
        let element = self
            .type_index
            .view_element_descriptor_prefix(self.root_type(raw.root, concerns)?, &raw.segments)
            .map_err(|reason| self.foreign(concerns, reason))?;
        if let Some(crossing) = element {
            let prefix_path = path.get(..crossing).ok_or_else(|| {
                self.foreign(concerns, "view element lost its canonical source path")
            })?;
            let parent = if matches!(
                self.root_kind(raw.root, concerns)?,
                StructuralPlaceKind::ByteSequenceLiteral { .. }
            ) {
                StructuralAccess::SharedBorrow
            } else {
                terminal_semantics::structural_projection_authority(
                    self.lowered,
                    self.types,
                    &terminal_psi::StructuralArgument {
                        place: raw.root,
                        path: prefix_path.into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                )
                .ok_or_else(|| self.foreign(concerns, "view element has no source permission"))?
            };
            let query = descriptor_contents_query(
                self.types,
                raw.root,
                self.root_type(raw.root, concerns)?,
                prefix_path,
                None,
            )
            .ok_or_else(|| {
                self.foreign(concerns, "view element has no exact authorizing descriptor")
            })?;
            return Ok((None, reference_access(parent), Some(query), permitted));
        }
        if let Some((parent, query)) = self.reference_parent_contents(raw, path, concerns)? {
            return Ok((None, reference_access(parent), Some(query), permitted));
        }
        if let Some(parent) = self.incoming(raw.root) {
            if matches!(
                self.root_kind(raw.root, concerns)?,
                StructuralPlaceKind::BlockParameter { .. }
            ) {
                return Ok((
                    None,
                    reference_access(parent),
                    Some(DescriptorContentsQuery::from_location(
                        &terminal_semantics::descriptor_lifetimes::DescriptorLocation::whole(
                            raw.root,
                        ),
                    )),
                    permitted,
                ));
            }
            return Ok((
                Some(Lender::Incoming),
                reference_access(parent),
                None,
                permitted,
            ));
        }
        match self.root_kind(raw.root, concerns)? {
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. } => {
                Ok((Some(Lender::Owner), None, None, permitted))
            }
            StructuralPlaceKind::Result | StructuralPlaceKind::ProviderAttachment { .. } => {
                Err(self.foreign(concerns, "loan source has no supported owning resource"))
            }
        }
    }

    /// The loans one call forms: one per borrowed structural argument, in
    /// argument order, each claiming its `Loan` row created at `before`.
    /// `call` is the invocation site and callee when the construct is a
    /// call; anything else may not lend.
    pub(super) fn lent(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        module: &terminal_psi::TerminalModule,
        tables: &MachineTables,
        (concerns, before): (Construct, ProgramPoint),
        arguments: &[terminal_psi::StructuralArgument],
        call: Option<(InvocationId, crate::call_contracts::Inputs<'_>)>,
        retained: Vec<terminal_semantics::RetainedCallLoan>,
        claimed: &mut LoanOccurrences,
        formed: &mut Vec<Formed>,
    ) -> Checked<()> {
        if arguments
            .iter()
            .all(|argument| argument.access == StructuralAccess::Owned)
        {
            if !retained.is_empty() {
                return Err(self.foreign(concerns, "retained result has no actual input loan"));
            }
            return Ok(());
        }
        let Some((invocation, inputs)) = call else {
            return Err(self.foreign(concerns, "a loan to something not a call"));
        };
        let row = tables
            .invocations
            .get(invocation)
            .expect("indexed invocation row");
        let actual = crate::call_contracts::invocation_with_inputs(
            module,
            self.lowered,
            tables,
            invocation,
            row,
            inputs,
        )?;
        if actual.inputs.structural_arguments != arguments {
            return Err(self.foreign(concerns, "loan arguments differ from their canonical call"));
        }
        let formals = actual.contract.structural_parameters;
        // The structural lane's places, in argument order.
        let places: Vec<_> = row
            .actuals
            .iter()
            .enumerate()
            .filter_map(|(position, actual)| match actual {
                Actual::Place(place) => Some((position, *place)),
                Actual::Value(_) => None,
            })
            .collect();
        if places.len() != arguments.len() || formals.len() != arguments.len() {
            return Err(self.foreign(
                concerns,
                "an invocation row's places are not the call's structural arguments",
            ));
        }
        let mut retained = retained.into_iter().peekable();
        for (structural_position, ((argument, (position, place)), parameter)) in
            arguments.iter().zip(places).zip(formals).enumerate()
        {
            let Some(access) = reference_access(argument.access) else {
                continue;
            };
            // Terminal validation passes a borrowed argument only to a
            // formal declared with the same access.
            if parameter.access != argument.access {
                return Err(self.foreign(
                    concerns,
                    "a loan's access is not its formal's declared access",
                ));
            }
            let lent = self.argument(argument, concerns)?;
            if lineage(self.machine, &tables.places, place)? != lent {
                return Err(self.foreign(
                    concerns,
                    "an invocation row's place is not the place the call lends",
                ));
            }
            self.byte_array_presentation(argument, parameter, concerns)?;
            let resource = self.borrowed_resource(parameter);
            let (expected_lender, parent, from, permitted) =
                self.source_lender(&lent, &argument.path, access, resource, concerns)?;
            let (obligation, lender) = claimed.take(before, place, access).ok_or_else(|| {
                self.foreign(
                    concerns,
                    "a loan the call forms has no exact occurrence row",
                )
            })?;
            if expected_lender.is_some_and(|expected| expected != lender) {
                return Err(self.foreign(
                    concerns,
                    "loan lender does not match its actual source resource",
                ));
            }
            // The argument's own loan is retained only when the result keeps
            // its whole place; a narrower retained region gets its own row.
            let lifetime = retained
                .next_if(|loan| {
                    !loan.upgraded_mutability
                        && loan.position == structural_position
                        && loan.path == argument.path
                })
                .map(|loan| loan.lifetime);
            let cut = {
                let (block, before) = self.graph.locate(before)?;
                (
                    block,
                    u32::try_from(before).map_err(|_| {
                        self.foreign(concerns, "loan cut exceeds descriptor coordinates")
                    })?,
                )
            };
            let lineage =
                self.borrow_backing(references, &lent, &argument.path, resource, cut, concerns)?;
            formed.push(Formed {
                call_input: self.borrowed_input(&lineage, &lent, resource, before)?,
                upgrades_shared: false,
                obligation,
                invocation: Some(invocation),
                position,
                access,
                lineage,
                parent,
                lender,
                selected_parents: std::sync::Arc::default(),
                from,
                permitted,
                at: self.loan_position(before, concerns)?,
                formed_in: cut.0,
                lifetime,
                returned_by: None,
                holder: None,
            });
            while let Some(narrower) = retained.next_if(|loan| loan.position == structural_position)
            {
                if !narrower.path.starts_with(&argument.path) {
                    return Err(
                        self.foreign(concerns, "a retained call region lies outside its argument")
                    );
                }
                let source_access = access;
                let resource = if narrower
                    .upgraded_view_descriptor_indexed(self.type_index, self.lowered, argument)
                    .is_some()
                {
                    BorrowedResource::ViewPayload
                } else {
                    resource
                };
                let access = if narrower.upgraded_mutability {
                    ReferenceAccess::Mutable
                } else {
                    access
                };
                let region = terminal_psi::StructuralArgument {
                    place: argument.place,
                    path: narrower.path.into(),
                    access: argument.access,
                };
                let raw = self.argument(&region, concerns)?;
                let captured = self.interned(tables, &raw, concerns)?.ok_or_else(|| {
                    self.foreign(concerns, "a retained call region has no captured place row")
                })?;
                let (expected_lender, parent, from, permitted) =
                    self.source_lender(&raw, &region.path, source_access, resource, concerns)?;
                let (obligation, lender) =
                    claimed.take(before, captured, access).ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "a retained call region has no exact occurrence row",
                        )
                    })?;
                if expected_lender.is_some_and(|expected| expected != lender) {
                    return Err(self.foreign(
                        concerns,
                        "retained call region lender does not match its actual source resource",
                    ));
                }

                formed.push(Formed {
                    call_input: None,
                    upgrades_shared: narrower.upgraded_mutability,
                    obligation,
                    invocation: None,
                    position,
                    access,
                    lineage: self.borrow_backing(
                        references,
                        &raw,
                        &region.path,
                        resource,
                        cut,
                        concerns,
                    )?,
                    parent,
                    lender,
                    selected_parents: std::sync::Arc::default(),
                    from,
                    permitted,
                    at: self.loan_position(before, concerns)?,
                    formed_in: cut.0,
                    lifetime: Some(narrower.lifetime),
                    returned_by: Some(invocation),
                    holder: None,
                });
            }
        }
        if retained.next().is_some() {
            return Err(self.foreign(
                concerns,
                "returned reference lifetime has no borrowed argument occurrence",
            ));
        }
        Ok(())
    }

    pub(super) fn loan_position(
        &self,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<terminal_semantics::descriptor_lifetimes::DescriptorPosition> {
        let (block, position) = self.graph.locate(point)?;
        let length = self
            .lowered
            .block(&block)
            .ok_or_else(|| self.foreign(concerns, "loan has no block"))?
            .operations
            .len();
        let position = u32::try_from(position.min(length))
            .map_err(|_| self.foreign(concerns, "loan occurrence exceeds its descriptor graph"))?;
        Ok((block, position))
    }

    pub(super) fn reference_loan(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &terminal_psi::Operation,
        before: ProgramPoint,
        flow: Option<&terminal_semantics::descriptor_lifetimes::PreparedFlow>,
        predecessors: Option<&terminal_semantics::descriptor_lifetimes::FlowPredecessors<'_>>,
        cutoff: Option<&terminal_semantics::descriptor_lifetimes::DeadTailCutoff>,
        claimed: &mut LoanOccurrences,
        formed: &mut Vec<Formed>,
    ) -> Checked<()> {
        use terminal_psi::OperationKind;
        use terminal_semantics::descriptor_lifetimes::{
            DescriptorLocation, descriptor_location_lifetime, descriptor_location_lifetime_indexed,
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation.result.as_structural();
        if !matches!(
            &operation.kind,
            OperationKind::EstablishReference { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
        ) {
            return Ok(());
        }
        let result = result
            .ok_or_else(|| self.foreign(concerns, "loan formation has no descriptor result"))?;
        let at = self.loan_position(before, concerns)?;
        let upgrades_shared = matches!(operation.kind, OperationKind::UpgradeMutability { .. });
        let formation::Formation {
            captured,
            access,
            mut lineage,
            expected_lender,
            parent,
            from,
            permitted,
        } = self.loan_formation(references, tables, operation, result, at, concerns)?;
        let (obligation, lender) = claimed.take(before, captured, access).ok_or_else(|| {
            self.foreign(
                concerns,
                "reference formation has no exact Loan occurrence row",
            )
        })?;
        if expected_lender.is_some_and(|expected| expected != lender) {
            return Err(self.foreign(
                concerns,
                "reference lender does not match its actual source resource",
            ));
        }
        let flow = flow.ok_or_else(|| {
            self.foreign(concerns, "persistent loan has no complete descriptor flow")
        })?;
        let lifetime = if let Some(predecessors) = predecessors {
            descriptor_location_lifetime_indexed(
                flow,
                predecessors,
                cutoff,
                at,
                &DescriptorLocation::whole(result.place),
            )
        } else {
            descriptor_location_lifetime(flow, at, &DescriptorLocation::whole(result.place))
        };
        if lifetime.live.contains(&at) && !lifetime.reborrows_previous() {
            if access.is_exclusive()
                && lineage.is_pure_storage()
                && lineage.storage().is_some_and(|backing| {
                    backing.single_place().is_some()
                        && !backing.has_runtime_index()
                        && backing.single_window().is_none()
                        && backing.native_operand.is_none()
                })
            {
                return Err(crate::refusal(
                    RefusalReason::ConflictingLoan(LoanConflict::TwiceExclusive),
                    self.machine,
                    concerns,
                    "exclusive loan crosses its own formation while still live",
                ));
            }
            return Err(self.unsupported(
                concerns,
                "persistent loan crosses its own formation without a fresh occurrence",
            ));
        }

        if let terminal_psi::element_view_establish_pair_pattern!(source, region, ..) =
            &operation.kind
            && let Some((start, end, sub_pos)) = self.immediate_subslice(result.place, at, flow)?
            && lineage.is_pure_storage()
            && let Some(backing) = lineage.storage_mut()
        {
            let collection = (*region == terminal_psi::ElementViewRegion::WholeCollection)
                .then(|| self.argument(source, concerns))
                .transpose()?;
            backing.narrow_window(
                start,
                end,
                (at.0, sub_pos),
                collection.as_ref().map(|source| (source, at)),
            );
        }

        formed.push(Formed {
            call_input: None,
            upgrades_shared,
            obligation,
            invocation: None,
            position: 0,
            access,
            lineage,
            parent,
            lender,
            selected_parents: std::sync::Arc::default(),
            from,
            permitted,
            at,
            formed_in: at.0,
            lifetime: Some(lifetime),
            returned_by: None,
            holder: None,
        });
        Ok(())
    }

    pub(in crate::storage::places) fn released_reference(
        &self,
        source: semantic_vocabulary::PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
        concerns: Construct,
    ) -> Checked<super::super::Lineage> {
        let place = self.stored_at(source, path, concerns)?;
        let owner = terminal_semantics::structural_argument_source(self.lowered, source, 0);
        if owner
            .as_ref()
            .is_some_and(|owner| owner.access != StructuralAccess::Owned)
            || place
                .segments
                .contains(&terminal_check_tables::bindings::Segment::Referent)
        {
            return Err(self.foreign(
                concerns,
                "reference release through borrowed storage needs its exact restoration and child closure",
            ));
        }
        let root_type = self.root_type(source, concerns)?;
        if terminal_semantics::inline_descriptor_type(self.type_index, root_type, path).is_none() {
            return Err(self.foreign(concerns, "reference release names no descriptor"));
        }
        // Disposition consumes the descriptor stored in this home, never its
        // backing. Literal descriptors and owned block arrivals have the same
        // custody as other owned homes; the shared source query authenticates
        // their actual producer or arrival rather than guessing from root kind.
        if !owner.is_some_and(|owner| owner.access == StructuralAccess::Owned) {
            return Err(self.foreign(
                concerns,
                "reference release without an owned descriptor home",
            ));
        }
        Ok(place)
    }
}
