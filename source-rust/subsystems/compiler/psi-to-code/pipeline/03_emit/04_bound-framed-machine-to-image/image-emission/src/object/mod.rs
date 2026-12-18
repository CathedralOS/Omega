// We coordinate the object-level composition and shared-component container
// lanes:
// - `private_object_composition`: embeds compiler-private callback function
//   objects into a root `ObjectArtifact`, isolating local symbol namespaces
//   while merging normalized imports and shared residence storage.
// - `component_object`: prepares a single-export `ComponentFunctionImage`
//   (attaching any `NativeEntryBridge` and `__omega_slot_<hex>` export symbol).
// - `component_shared_image`: emits ELF, Mach-O, and PE shared-component and
//   foreign shared-library containers and re-verifies component entry effects.
//
// Scope boundary: ordinary executable image emission and post-link validation
// live in `crate::image`, not here.

pub(crate) mod component_object;
pub(crate) mod component_shared_image;
pub(crate) mod private_object_composition;
