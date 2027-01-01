// Expands view descriptor origins into `Inline` or `IncomingView` payload backings so element writes invalidate payload facts without clobbering descriptor extents.
use super::super::{Construct, DescriptorAnalysis, Lineage, Shape, Storage};
use terminal_check_tables::Checked;
use terminal_psi::{ByteSequenceCarrier, StructuralTypeShape};
use terminal_semantics::descriptor_lifetimes::DescriptorPosition;
use terminal_semantics::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};

#[derive(PartialEq, Eq)]
pub(in crate::storage::places) enum PayloadBacking {
    Inline(Lineage), // Local inline storage; payload writes log `Stored::Established`.
    IncomingView(Lineage), // Borrowed/external payload; writes log `Stored::ViewPayload` and preserve the descriptor's own extent.
}

impl PayloadBacking {
    pub(in crate::storage::places) fn place(&self) -> &Lineage {
        match self {
            Self::Inline(place) | Self::IncomingView(place) => place,
        }
    }
}

impl<'a> Storage<'a> {
    /// A caller can supply the same payload as a borrowed field or inside a
    /// worker owner. Loans and writes must identify the same incoming storage.
    pub(in crate::storage::places) fn incoming_view_backing(
        &self,
        origin: &DescriptorSourceOrigin,
        concerns: Construct,
    ) -> Checked<Lineage> {
        use terminal_check_tables::bindings::Segment;
        use terminal_semantics::descriptor_results::DescriptorContentsStep;
        let original = match terminal_semantics::incoming_view_query(
            self.module,
            self.lowered,
            std::slice::from_ref(origin),
        ) {
            Ok(original) => original,
            Err(detail) => {
                // A view borrowed through an incoming reference field (such as
                // `holder.bytes: @[u8; 4]`) names that reference's referent as
                // its incoming backing storage.
                let slot = match origin {
                    DescriptorSourceOrigin::IncomingSlot(location) => Some(location.clone()),
                    DescriptorSourceOrigin::IncomingContents { query, .. } => {
                        query.exact_location()
                    }
                    DescriptorSourceOrigin::OwnerBacking(_)
                    | DescriptorSourceOrigin::Provider(_)
                    | DescriptorSourceOrigin::Backing(_) => None,
                };
                if let Some(location) = slot
                    && matches!(
                        self.root_kind(location.root, concerns)?,
                        semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
                    )
                {
                    let root_type = self.root_type(location.root, concerns)?;
                    if let Some(mut path) =
                        self.type_index.descriptor_path(root_type, &location.path)
                        && terminal_semantics::runtime_structural_path_tip(
                            self.type_index,
                            root_type,
                            &path,
                        )
                        .is_some_and(|declaration| {
                            matches!(declaration.shape, StructuralTypeShape::Reference { .. })
                        })
                    {
                        path.push(terminal_psi::StructuralPathSegment::Referent);
                        return self.stored_at(location.root, &path, concerns);
                    }
                }
                return Err(self.foreign(concerns, detail));
            }
        };
        if let Some(location) = original.exact_location() {
            let path = self
                .type_index
                .descriptor_path(self.root_type(location.root, concerns)?, &location.path)
                .ok_or_else(|| {
                    self.foreign(concerns, "incoming view lost its exact input field")
                })?;
            return self.stored_at(location.root, &path, concerns);
        }
        let segments = original
            .steps
            .iter()
            .map(|step| match step {
                DescriptorContentsStep::Address(segment) => *segment,
                DescriptorContentsStep::Element { .. } => Segment::AnyElement,
            })
            .collect();
        let place = Lineage {
            root: original.root,
            segments,
        };
        self.shape(&place, concerns)?;
        Ok(place)
    }

    pub(in crate::storage::places) fn payload_backings(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        descriptor: &Lineage,
        at: DescriptorPosition,
        concerns: Construct,
    ) -> Checked<Vec<PayloadBacking>> {
        let locations = self
            .descriptor_locations(descriptor, concerns)?
            .ok_or_else(|| {
                self.unsupported(concerns, "view payload has no exact descriptor location")
            })?;
        let mut backings = Vec::new();
        let mut pending = Vec::new();
        for location in locations {
            let origins = references
                .symbolic_source_origins(self.machine, at, &location)
                .filter(|origins| !origins.is_empty())
                .ok_or_else(|| {
                    crate::refusal(
                        terminal_check_tables::RefusalReason::Unestablished,
                        self.machine,
                        concerns,
                        "view payload has no captured backing origins",
                    )
                })?;
            pending.extend(origins.into_iter().map(|origin| (origin, false)));
        }
        let push_backing = |backings: &mut Vec<PayloadBacking>,
                            backing: Lineage,
                            from_access_view: bool|
         -> Checked<()> {
            // An incoming descriptor, access/run view, or owned bounded byte
            // buffer treats view writes as payload-only mutations that preserve
            // the descriptor or buffer's own extent.
            let payload = if from_access_view {
                PayloadBacking::IncomingView(backing)
            } else if let Shape::Typed(row) = self.shape(&backing, concerns)? {
                let shape = &self.declaration(row, concerns)?.shape;
                if shape.is_view_descriptor()
                    || matches!(
                        shape,
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. })
                    )
                {
                    PayloadBacking::IncomingView(backing)
                } else {
                    PayloadBacking::Inline(backing)
                }
            } else {
                PayloadBacking::Inline(backing)
            };
            if !backings.contains(&payload) {
                backings.push(payload);
            }
            Ok(())
        };
        while let Some((origin, from_access_view)) = pending.pop() {
            match origin {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) => {
                    if let Some(enclosing) = projection.enclosing_storage() {
                        let backing = self.stored_at(source, &enclosing.path, concerns)?;
                        push_backing(&mut backings, backing, from_access_view)?;
                    } else {
                        let path = super::static_storage_prefix(&projection);
                        let raw = self.stored_at(source, &path, concerns)?;
                        let resolved =
                            self.backing(references, &raw, at.0, at.1 as usize, concerns)?;
                        for region in resolved.possible_regions() {
                            push_backing(&mut backings, region.clone(), from_access_view)?;
                        }
                    }
                }
                DescriptorSourceOrigin::OwnerBacking(_)
                | DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::IncomingContents { .. } => {
                    let payload = PayloadBacking::IncomingView(
                        self.incoming_view_backing(&origin, concerns)?,
                    );
                    if !backings.contains(&payload) {
                        backings.push(payload);
                    }
                }
                DescriptorSourceOrigin::Provider(provider) => {
                    // A boundary-returned view may alias any storage retained
                    // in its declared lifetime debts. Expand those debts so
                    // writes invalidate facts on every backing the view reaches;
                    // access/run views treat their backing as external payload.
                    let access_view = from_access_view || provider.is_access_view;
                    pending.extend(
                        provider
                            .lifetime_dependencies
                            .into_iter()
                            .map(|debt| (debt.origin, access_view)),
                    );
                }
                DescriptorSourceOrigin::Backing(
                    DescriptorCallOrigin::Empty | DescriptorCallOrigin::Literal { .. },
                ) => {}
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::AccessFormation {
                    machine,
                    operation,
                    ..
                }) => {
                    if machine == self.machine
                        && let Ok((est_block, after)) =
                            self.graph
                                .locate(terminal_check_tables::ProgramPoint::AfterOperation(
                                    operation,
                                ))
                        && let Some(est_pos) = after.checked_sub(1)
                        && let Ok(block) = self.block(est_block)
                        && let Some(operation_entry) = block.operations.get(est_pos)
                        && operation_entry.id == operation
                        && let terminal_psi::OperationKind::EstablishAccessReference {
                            source: source_arg,
                            resident: None,
                        } = &operation_entry.kind
                    {
                        let source_lineage =
                            self.stored_at(source_arg.place, &source_arg.path, concerns)?;
                        if let Some(source_backing) = self.optional_backing(
                            references,
                            &source_lineage,
                            est_block,
                            est_pos,
                            concerns,
                            false,
                        )? {
                            for region in source_backing.possible_regions() {
                                push_backing(&mut backings, region.clone(), from_access_view)?;
                            }
                            continue;
                        }
                    }
                    let payload = PayloadBacking::IncomingView(descriptor.clone());
                    if !backings.contains(&payload) {
                        backings.push(payload);
                    }
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress { .. }) => {
                    let payload = PayloadBacking::IncomingView(descriptor.clone());
                    if !backings.contains(&payload) {
                        backings.push(payload);
                    }
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Invocation { .. }) => {
                    return Err(
                        self.violation(concerns, "view payload refers to invocation-local storage")
                    );
                }
            }
        }
        Ok(backings)
    }
}
