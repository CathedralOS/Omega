// Stage 15 (`image-emission`) is the final native-emission stage: it consumes
// already-placed body objects (`published-object` + `machine-code`) and drives
// them all the way to executable or shared-library bytes. The work splits into
// four internal lanes:
// - `function_fragments`: prepares a sealed `ObjectArtifact` from an issued
//   object publication and validates its instruction, attribution, and data
//   relocation records.
// - `object_artifact`: owns the `ObjectArtifact` carrier, stack-demand
//   derivation, installed-interrupt stack/fault checks, and boundary custody
//   replays.
// - `object`: composes compiler-private callback bodies into a root object
//   without colliding local symbol namespaces, and emits ELF/PE/Mach-O
//   shared-component containers.
// - `entries` and `image`: bind physical, hosted, or foreign entry shims,
//   write the target container, and verify the emitted bytes against the
//   object plan.
//
// We deliberately keep Stage 14's issuer and raw boundary/bridge types out of
// this crate's public API (enforced by the `compile_fail` doc-tests below) so
// downstream callers cannot forge publications or reach past Stage 15's
// validated entry surfaces.

//! Bind entries, compose body objects and emit executable and shared images.
//! Each input body already has its text and data sections, symbols and relocations.
//! `function_fragments` relates those sections to instruction and stack evidence.
//! `object` links private callback and component objects. `entries` binds physical,
//! hosted and foreign shims. `image` writes the container and checks its bytes.
//!
//! Stage 15 reads `published-object` and `machine-code` directly without
//! re-exporting their boundary or bridge types, and without linking Stage 14's
//! issuer:
//!
//! ```compile_fail,E0432
//! use published_object_issuer::OBJECT_PUBLISHER;
//! ```
//!
//! ```compile_fail,E0432
//! use image_emission::BoundaryExecutionRecord;
//! ```
//!
//! ```compile_fail,E0432
//! use image_emission::NativeEntryBridge;
//! ```
//!
//! ```compile_fail,E0432
//! use image_emission::NativeForeignBridge;
//! ```
//!
//! Internal Stage 15 modules stay private:
//! ```compile_fail,E0603
//! use image_emission::object_artifact;
//! ```

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "../../image-elf/src/lib.rs"]
pub mod image_elf;

mod callable_calls;

pub(crate) use ::wire::codec_bytes;

mod companion_images;
mod entries;
mod published_entry_bytes;
pub use companion_images::NativeCompanionImage;
pub use published_entry_bytes::verify_entry_bridge_bytes;

#[path = "function_fragments/function_fragments.rs"]
pub(crate) mod function_fragments;
#[path = "image/image.rs"]
mod image;
mod object;
pub(crate) mod object_artifact;
mod unwind_check;
pub use entries::callable_entry_transport::{
    NativeBodyCpuState, bind_private_function_entry, observe_native_body_cpu_state,
};
pub use entries::foreign_adapter::{
    NativeForeignAdapterEmissionError, NativeForeignAdapterImage, emit_native_foreign_adapter,
};
pub use entries::physical_entry::{
    EncodedPhysicalEntry, InstalledPhysicalCpuRequirement, PhysicalEntryBinding,
    PhysicalEntryPartitions, PhysicalEntryRequirements, PhysicalEntryStackRequirement,
    bind_encoded_physical_entry,
};
pub(crate) use object::component_object::component_export_symbol;
pub use object::component_object::{ComponentFunctionImage, prepare_component_function_image};
pub use object::component_shared_image::{
    ComponentSharedContainer, ComponentSharedImage, ComponentSharedImageEmissionError,
    ForeignSharedLibraryContainer, emit_component_shared_image,
    emit_foreign_shared_library_container, emit_foreign_shared_library_container_for_platform,
};
mod order {
    pub(crate) fn strictly_increasing<T, K: Ord>(rows: &[T], key: impl Fn(&T) -> K) -> bool {
        rows.windows(2).all(|pair| key(&pair[0]) < key(&pair[1]))
    }
}

pub(crate) fn layout_error(message: impl Into<String>) -> diagnostics::Diagnostic {
    diagnostics::Diagnostic::error(message)
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
}

pub(crate) fn emission_error(message: impl Into<String>) -> diagnostics::Diagnostic {
    diagnostics::Diagnostic::error(message)
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
}

pub use function_fragments::FunctionFragmentObjectArtifactError;
pub use object::private_object_composition::{
    compose_private_function_objects, compose_private_function_objects_with_retention,
};
pub use object_artifact::{
    ObjectPrivateFunctionEntry, PrivateFunctionObject, PrivateObjectSymbolBinding,
};

pub use function_fragments::replay::{FragmentReplay, PhysicalEncodingReadback};

pub use object_artifact::replay::boundary::byte_sequence_custody::linux_write_line_custody_is_exact;
pub use object_artifact::replay::boundary::completion_receipts::completion_receipts_have_exact_custody;
pub(crate) use object_artifact::stack_demand::{ObjectStackError, StackDemand};
pub use object_artifact::{
    BlockMemory, FunctionMemory, NativeInstructionSourceRows, ObjectArtifact,
    ObjectBoundarySettlement, ObjectCodeAttribution, ObjectForeignCall, ObjectFunction,
    ObjectScalarCallStack, ObjectUnitCallStack, place_foreign_call,
};
pub(crate) use object_artifact::{
    ObjectCompilerPrivateFunction, ObjectPortEffect, ObjectScalarStack, ObjectUnitStack,
};

pub use function_fragments::{
    StreamedFunctionProjection, prepare_object_for_image, prepare_streamed_object_for_image,
    project_streamed_function,
};

#[path = "entries/hosted/hosted_cohort.rs"]
mod hosted_cohort;
#[path = "entries/hosted/hosted_loader.rs"]
mod hosted_loader;
#[path = "entries/hosted/hosted_program.rs"]
mod hosted_program;
pub use hosted_cohort::{HostedCohortDispatch, bind_hosted_cohort_dispatch};
pub use hosted_program::{EncodedHostedProgramEntry, bind_hosted_program_entry};
pub use image::dynamic_elf::{RequestedDynamicElfImage, validate_requested_dynamic_elf_image};
pub use image::final_image_validation::native_code_layouts::{
    LinkedNativeCodeLayout, LinkedNativeCodeRegion, inspect_native_code_layouts,
};
pub use image::image_output::{
    ExecutableImage, ExecutableImageEmissionRequest, RequestedExecutableImage,
    emit_executable_image, validate_direct_executable_image,
    validate_direct_executable_image_output,
};

pub use object_artifact::installed_stack::require_installed_root_provision;

mod object_input;
