//! Prepare the issued body for image composition. Its section bytes, symbols,
//! and relocations arrive together from object construction. Semantic,
//! transport and stack evidence refer to that object's function extents.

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
pub use production::prepare_object_for_image;
pub(crate) use validation::validate_available as validate_available_object;

use FunctionFragmentObjectArtifactError as Error;

fn host(value: u64) -> Result<usize, Error> {
    usize::try_from(value).map_err(|_| Error::Overflow)
}

pub(crate) fn refuse_symbol_collision(
    object: &native_object::ObjectPlan,
    name: &str,
    reason: &'static str,
) -> Result<(), Error> {
    if object.layout.symbols.iter().any(|(_, s)| s.name == name) {
        return Err(Error::Mismatch(reason));
    }
    Ok(())
}
