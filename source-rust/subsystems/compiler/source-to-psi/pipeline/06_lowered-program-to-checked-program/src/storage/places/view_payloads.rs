//! A collection window names either inline storage or the elements behind an incoming view.
//! The descriptor origin bounds what a write can change even when its offset is unknown.
use super::{Construct, DescriptorAnalysis, Lineage, Shape, Storage};
use terminal_check_tables::Checked;
use terminal_psi::{ByteSequenceCarrier, StructuralTypeShape};
use terminal_semantics::descriptor_lifetimes::{
    DescriptorPosition, descriptor_location_type, descriptor_path,
};
use terminal_semantics::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};

#[derive(PartialEq, Eq)]
pub(super) enum PayloadBacking {
    Inline(Lineage),
    IncomingView(Lineage),
}

impl PayloadBacking {
    pub(super) fn place(&self) -> &Lineage {
        match self {
            Self::Inline(place) | Self::IncomingView(place) => place,
        }
    }
}

impl<'a> Storage<'a> {
    pub(super) fn payload_backings(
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
        for origin in origins {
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
                    // An incoming descriptor names external payload, not an
                    // inline array in this activation. Never overwrite its
                    // own descriptor or retire its independent extent.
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
                DescriptorSourceOrigin::IncomingSlot(slot) => {
                    let row = descriptor_location_type(
                        self.types,
                        self.root_type(slot.root, concerns)?,
                        &slot.path,
                    )
                    .ok_or_else(|| {
                        self.foreign(concerns, "incoming payload lost its descriptor type")
                    })?;
                    if !self.declaration(row, concerns)?.shape.is_view_descriptor() {
                        return Err(self.unsupported(
                            concerns,
                            "incoming payload is not an authenticated view descriptor",
                        ));
                    }
                    let root_type = self.root_type(slot.root, concerns)?;
                    let path =
                        descriptor_path(self.types, root_type, &slot.path).ok_or_else(|| {
                            self.unsupported(concerns, "incoming view has no exact descriptor path")
                        })?;
                    let payload =
                        PayloadBacking::IncomingView(self.stored_at(slot.root, &path, concerns)?);
                    if !backings.contains(&payload) {
                        backings.push(payload);
                    }
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty) => {}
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
