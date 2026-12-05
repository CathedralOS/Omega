//! A collection window names either inline storage or the elements behind an incoming view.
//! The descriptor origin bounds what a write can change even when its offset is unknown.
use super::super::{Construct, DescriptorAnalysis, Lineage, Shape, Storage};
use terminal_check_tables::Checked;
use terminal_psi::{ByteSequenceCarrier, StructuralTypeShape};
use terminal_semantics::descriptor_lifetimes::{DescriptorPosition, descriptor_path};
use terminal_semantics::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};

#[derive(PartialEq, Eq)]
pub(in crate::storage::places) enum PayloadBacking {
    Inline(Lineage),
    IncomingView(Lineage),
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
        let original = terminal_semantics::incoming_view_query(
            self.module,
            self.lowered,
            std::slice::from_ref(origin),
        )
        .map_err(|detail| self.unsupported(concerns, detail))?;
        if let Some(location) = original.exact_location() {
            let path = descriptor_path(
                self.types,
                self.root_type(location.root, concerns)?,
                &location.path,
            )
            .ok_or_else(|| self.foreign(concerns, "incoming view lost its exact input field"))?;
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
        let location = descriptor.descriptor_location().ok_or_else(|| {
            self.unsupported(concerns, "view payload has no exact descriptor location")
        })?;
        let origins = references
            .symbolic_source_origins(self.machine, at, &location)
            .filter(|origins| !origins.is_empty())
            .ok_or_else(|| {
                self.unsupported(concerns, "view payload has no captured backing origins")
            })?;
        let mut backings = Vec::new();
        let mut pending = origins
            .into_iter()
            .map(|origin| (origin, false))
            .collect::<Vec<_>>();
        while let Some((origin, from_access_view)) = pending.pop() {
            match origin {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) => {
                    let enclosing = projection.enclosing_storage().ok_or_else(|| {
                        self.unsupported(
                            concerns,
                            "view payload has an unresolved indirect backing",
                        )
                    })?;
                    let backing = self.stored_at(source, &enclosing.path, concerns)?;
                    // An incoming descriptor or access/run view names external
                    // payload rather than an inline array in this activation.
                    // Never overwrite its own descriptor or retire its extent.
                    if from_access_view {
                        let payload = PayloadBacking::IncomingView(backing);
                        if !backings.contains(&payload) {
                            backings.push(payload);
                        }
                        continue;
                    }
                    if let Shape::Typed(row) = self.shape(&backing, concerns)? {
                        let shape = &self.declaration(row, concerns)?.shape;
                        if shape.is_view_descriptor() {
                            let payload = PayloadBacking::IncomingView(backing);
                            if !backings.contains(&payload) {
                                backings.push(payload);
                            }
                            continue;
                        }
                        if matches!(
                            shape,
                            StructuralTypeShape::ByteSequence(
                                ByteSequenceCarrier::BoundedOwned { .. }
                            )
                        ) {
                            return Err(self.unsupported(concerns,
                                "byte payload writes into owned byte storage need their resident payload and length distinction"));
                        }
                    }
                    let backing = PayloadBacking::Inline(backing);
                    if !backings.contains(&backing) {
                        backings.push(backing);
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
                _ => {
                    return Err(self.unsupported(
                        concerns,
                        "view payload has unserved captured backing correspondence",
                    ));
                }
            }
        }
        Ok(backings)
    }
}
