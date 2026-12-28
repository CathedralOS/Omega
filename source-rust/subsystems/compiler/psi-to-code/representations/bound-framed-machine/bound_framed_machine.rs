#![deny(clippy::wildcard_enum_match_arm)]
// We bind a checked `PlannedFunctionBody`, its shared installation resources, bound
// fixed-activation calls, and `BoundEncodingRequirements` into `BoundFunctionBody` at stage 09
// (installation binding) before stage 11 encodes them. Construction requires the `BindingIssuer`
// capability so downstream stages cannot forge unbound bodies, and the `Publication` payload
// inside `requirements` stays opaque while the encoder checks the emitted bytes.
//
// Scope boundary: this crate only carries bound function bodies and entry wrappers across the
// stage 09 to stage 11 boundary. Selecting frame protocols, emitting machine bytes, and
// inspecting the opaque publication payload belong to the pipeline stages.
#![forbid(unsafe_code)]

#[path = "issuer/issuer.rs"]
pub mod issuer;

pub mod entries;

mod frame_slot_escape;
pub use frame_slot_escape::FrameSlotEscapeFacts;

use crate::issuer::BindingIssuer;
use machine_code::layout::BoundEncodingRequirements;
use physical_recipes::frame_protocol::PlannedFunctionBody;

/// The checked frame, its selected entry recipes, bound fixed-activation plans,
/// and the obligations encoding must discharge. The publication stays opaque while
/// the encoder checks the resulting bytes against the subject.
pub struct BoundFunctionBody<FrameOrigin, ImportOrigin, Installations, Publication> {
    program: PlannedFunctionBody<FrameOrigin, ImportOrigin>,
    installations: std::sync::Arc<Installations>,
    fixed_activations: Vec<entries::BoundFixedActivationCall<ImportOrigin>>,
    requirements: BoundEncodingRequirements<Publication>,
}

impl<FrameOrigin, ImportOrigin, Installations, Publication>
    BoundFunctionBody<FrameOrigin, ImportOrigin, Installations, Publication>
{
    pub const fn from_binding(
        _issuer: BindingIssuer,
        program: PlannedFunctionBody<FrameOrigin, ImportOrigin>,
        installations: std::sync::Arc<Installations>,
        fixed_activations: Vec<entries::BoundFixedActivationCall<ImportOrigin>>,
        requirements: BoundEncodingRequirements<Publication>,
    ) -> Self {
        Self {
            program,
            installations,
            fixed_activations,
            requirements,
        }
    }

    pub const fn program(&self) -> &PlannedFunctionBody<FrameOrigin, ImportOrigin> {
        &self.program
    }

    pub fn installations(&self) -> &Installations {
        &self.installations
    }

    pub const fn requirements(&self) -> &BoundEncodingRequirements<Publication> {
        &self.requirements
    }

    pub fn fixed_activations(&self) -> &[entries::BoundFixedActivationCall<ImportOrigin>] {
        &self.fixed_activations
    }

    pub fn into_encoding_parts(
        self,
    ) -> (
        PlannedFunctionBody<FrameOrigin, ImportOrigin>,
        Vec<entries::BoundFixedActivationCall<ImportOrigin>>,
        BoundEncodingRequirements<Publication>,
    ) {
        (self.program, self.fixed_activations, self.requirements)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bound_entry_preserves_parts_through_binding_issuer() {
        let entry = entries::BoundEntry::from_binding(issuer::BINDER, 42u32);
        assert_eq!(*entry.parts(), 42u32);
        assert_eq!(entry.clone().into_parts(), 42u32);
        assert_eq!(
            entry,
            entries::BoundEntry::from_binding(issuer::BINDER, 42u32)
        );
    }
}
