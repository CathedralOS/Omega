/*
We publish each body's relocation-free object (`publish_function_object`) and,
when a validator asks for it, retain the placed fixed-frame text section beside
it (`StagedOptimizedRelocationFreeObjectContainer`). Normal compilation trusts the
freshly constructed object. The validator
(`validate_optimized_relocation_free_object_container`) checks object placement
custody, then rebuilds both the relocation-free object and its linkable sections
from the placed text and compares the two.
*/

use crate::{
    RelocationFreeObjectFromTextError, construct_relocation_free_object_from_text,
    validate_relocation_free_object_from_text,
};
use placed_body::FunctionPlacement;
use published_object::{
    BodyPublication, ObjectPublication, PublishedFunctionObject,
    RelocationFreeObjectContainerError, StagedOptimizedRelocationFreeObjectContainer,
};
use published_object_issuer::OBJECT_PUBLISHER;
use std::sync::Arc;

/// Publish one placed body as a relocation-free object.
///
/// ```compile_fail,E0308
/// fn skip_placement(raw: machine_code::RelocationFreeTextSectionPlacement) {
///     let _ = object_file::publish_function_object(raw);
/// }
/// ```
/// Only stage 13 imports the placement issuer.
/// ```compile_fail,E0432
/// use placed_body_issuer::PLACER;
/// ```
pub fn publish_function_object(
    placement: FunctionPlacement<BodyPublication>,
) -> Result<PublishedFunctionObject, RelocationFreeObjectContainerError> {
    publish_function_object_with_activations(placement, Vec::new())
}

/// Publish the local routines issued for this body's fixed activation calls.
pub fn publish_function_object_with_activations(
    placement: FunctionPlacement<BodyPublication>,
    fixed_activations: Vec<encoded_body::entries::IssuedFixedActivationCall>,
) -> Result<PublishedFunctionObject, RelocationFreeObjectContainerError> {
    let (source, frame_application) = placement.into_parts();
    let bindings = &source.placed_body().bindings;
    if bindings.imports.target != source.text_section().target
        || bindings.windows_internet.is_some()
            && bindings.imports.target != target::NativeTarget::windows_x64()
    {
        return Err(RelocationFreeObjectContainerError::ArtifactMismatch);
    }
    let object = construct_relocation_free_object_from_text(
        &source.shared_text_section(),
        source.selections(),
    )
    .map_err(object_error)?;
    let target = source.contracts().body.original_for_audit();
    if target.is_some() != frame_application.is_some()
        || target.is_some() != source.contracts().original_encoding().is_some()
        || target.is_some_and(|original| {
            !original.belongs_to(&source.contracts().body.facts.facts.semantic)
        })
    {
        return Err(RelocationFreeObjectContainerError::PublicationMismatch);
    }
    let publication = ObjectPublication::issue(
        OBJECT_PUBLISHER,
        Arc::clone(&source.contracts().body.facts),
        Arc::new(object),
        source.shared_text_section(),
        source.shared_native_code_layouts(),
        Arc::clone(source.placed_body()),
        fixed_activations.into(),
    );
    let sections = Arc::new(
        crate::body_object::assemble(&publication)
            .map_err(RelocationFreeObjectContainerError::Sections)?,
    );
    let replay = frame_application.map(|frame_application| {
        Arc::new(StagedOptimizedRelocationFreeObjectContainer::issue(
            OBJECT_PUBLISHER,
            Arc::clone(&sections),
            publication.clone(),
            source,
            frame_application,
        ))
    });
    Ok(PublishedFunctionObject::issue(
        OBJECT_PUBLISHER,
        publication,
        sections,
        replay,
    ))
}

pub fn validate_optimized_relocation_free_object_container(
    staged: &StagedOptimizedRelocationFreeObjectContainer,
) -> Result<(), RelocationFreeObjectContainerError> {
    staged.verify_placement(staged.source())?;
    validate_relocation_free_object_from_text(
        &staged.source().shared_text_section(),
        staged.source().selections(),
        staged.object(),
    )
    .map_err(object_error)?;
    let rebuilt = crate::body_object::assemble(&staged.publication())
        .map_err(RelocationFreeObjectContainerError::Sections)?;
    if &rebuilt != staged.sections() {
        return Err(RelocationFreeObjectContainerError::PublicationMismatch);
    }
    Ok(())
}

fn object_error(error: RelocationFreeObjectFromTextError) -> RelocationFreeObjectContainerError {
    match error {
        RelocationFreeObjectFromTextError::InvalidObject(error) => {
            RelocationFreeObjectContainerError::InvalidObject(error)
        }
        RelocationFreeObjectFromTextError::LengthOverflow => {
            RelocationFreeObjectContainerError::LengthOverflow
        }
        RelocationFreeObjectFromTextError::MissingSemanticEntry => {
            RelocationFreeObjectContainerError::MissingSemanticEntry
        }
        RelocationFreeObjectFromTextError::SourceMismatch => {
            RelocationFreeObjectContainerError::ArtifactMismatch
        }
    }
}
