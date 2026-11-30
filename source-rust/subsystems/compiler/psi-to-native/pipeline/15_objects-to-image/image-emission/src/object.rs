/*
We coordinate the object-level composition and component-container lanes:
`private_object_composition` embeds private callback function objects into a
root `ObjectArtifact` without colliding local symbol namespaces, while
`component_object` and `component_shared_image` prepare and emit ELF, PE, and
Mach-O shared-component images.
*/

pub(crate) mod component_object;
pub(crate) mod component_shared_image;
pub(crate) mod private_object_composition;
