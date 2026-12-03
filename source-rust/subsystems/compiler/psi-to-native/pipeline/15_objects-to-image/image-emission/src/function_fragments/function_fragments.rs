//! Prepare the issued body for image composition. Its section bytes, symbols,
//! and relocations arrive together from object construction. Semantic,
//! transport and stack evidence refer to that object's function extents.

mod attribution;
pub(crate) mod code_descriptors;
mod current_image_selections;
mod error;
pub(crate) mod image_data;
mod internal_calls;
pub(crate) mod native_code_layouts;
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
