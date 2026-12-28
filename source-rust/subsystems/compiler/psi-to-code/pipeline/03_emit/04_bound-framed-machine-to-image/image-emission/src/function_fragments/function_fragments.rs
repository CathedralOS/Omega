//! Prepare the issued body for image composition. Its section bytes, symbols,
//! and relocations arrive together from object construction. Semantic,
//! transport and stack evidence refer to that object's function extents.

// `function_fragments` bridges stage 14's `PublishedFunctionObject` into an
// `ObjectArtifact` ready for image composition, and independently validates
// that projection when audited. `production::prepare_object_for_image` unpacks
// the issued sections once, projects per-function stack envelopes, semantic
// attributions, structural parameters/calls, port effects, boundary
// settlements, and image-data selections, and attaches any retained
// `FragmentReplay`. `validation::validate_available` re-derives and checks
// those projections against the carried `ObjectEmissionInput` (and against
// retained original instructions when replay inputs are attached).
//
// Scope boundary: this module never re-runs instruction selection, register
// allocation, or object section emission. Every fact we project or check comes
// from the immutable `PublishedFunctionObject` and its carried emission facts;
// comparing against earlier compiler stages belongs to `published-object`
// verification.

#[path = "evidence/attribution/attribution.rs"]
mod attribution;
#[path = "layout/code_descriptors/code_descriptors.rs"]
pub(crate) mod code_descriptors;
#[path = "layout/current_image_selections/current_image_selections.rs"]
mod current_image_selections;
mod error;
#[path = "layout/image_data.rs"]
pub(crate) mod image_data;
#[path = "evidence/internal_calls/internal_calls.rs"]
mod internal_calls;
#[path = "layout/native_code_layouts.rs"]
pub(crate) mod native_code_layouts;
#[path = "evidence/port_effects/port_effects.rs"]
mod port_effects;
mod production;
pub(crate) mod replay;
#[path = "source/source.rs"]
mod source;
#[path = "structural/structural.rs"]
mod structural;
#[path = "validation/validation.rs"]
pub(crate) mod validation;

pub use error::FunctionFragmentObjectArtifactError;
pub(crate) use production::ProjectedObject;
pub use production::{
    StreamedFunctionProjection, prepare_object_for_image, prepare_streamed_object_for_image,
    project_streamed_function,
};
pub(crate) use validation::validate_available as validate_available_object;

use FunctionFragmentObjectArtifactError as Error;

fn host(value: u64) -> Result<usize, Error> {
    usize::try_from(value).map_err(|_| Error::Overflow)
}
