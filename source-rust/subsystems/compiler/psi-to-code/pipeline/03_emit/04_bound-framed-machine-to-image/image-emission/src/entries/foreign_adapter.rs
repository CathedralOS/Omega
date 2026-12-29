// Emits standalone native foreign-call adapter shared images from sealed `ForeignAdapterObject`s
// and binds their runtime identity (bridge request, locator, application hash, and BLAKE3 image
// digest).

use std::sync::Arc;

use crate::object::component_shared_image::emit_shared_function_container;
use diagnostics::Diagnostic;
use image::FinalImageInput;
use published_object::NativeForeignBridge;

#[derive(Debug)]
pub struct NativeForeignAdapterImage {
    bridge: NativeForeignBridge,
    locator: target::NormalizedForeignLocator,
    application: [u8; 32],
    export: Arc<str>,
    image_digest: [u8; 32], // BLAKE3 digest of `container.contents()`.
    container: crate::ComponentSharedContainer,
}

impl NativeForeignAdapterImage {
    pub fn runtime_identity(&self) -> calling_conventions::PublishedForeignAdapterIdentity {
        calling_conventions::PublishedForeignAdapterIdentity {
            bridge: self.bridge().request().clone(),
            locator: self.locator().clone(),
            application: *self.application(),
            image_digest: self.image_digest,
        }
    }

    /// Match the complete admitted ABI and publication without copying either.
    pub fn matches_runtime_identity(
        &self,
        requested: &calling_conventions::PublishedForeignAdapterIdentity,
    ) -> bool {
        self.image_digest == requested.image_digest
            && self.application == requested.application
            && self.locator == requested.locator
            && self.bridge.request() == &requested.bridge
    }

    pub fn contents(&self) -> &[u8] {
        self.container.contents()
    }

    pub const fn image_digest(&self) -> &[u8; 32] {
        &self.image_digest
    }

    pub const fn bridge(&self) -> &NativeForeignBridge {
        &self.bridge
    }
    pub const fn locator(&self) -> &target::NormalizedForeignLocator {
        &self.locator
    }
    pub const fn application(&self) -> &[u8; 32] {
        &self.application
    }
    pub fn export(&self) -> &str {
        &self.export
    }
    pub const fn container(&self) -> &crate::ComponentSharedContainer {
        &self.container
    }
}

#[derive(Debug)]
pub struct NativeForeignAdapterEmissionError {
    pub bridge: NativeForeignBridge,
    pub locator: target::NormalizedForeignLocator,
    pub application: [u8; 32],
    pub diagnostic: Diagnostic,
}

/// Publish the closed adapter object with the import body planned for its application.
///
/// A caller-selected issuing type cannot install an adapter.
/// ```compile_fail,E0308
/// fn publish(adapter: physical_recipes::native_foreign_bridge::ForeignAdapterPlan<()>) {
///     let _ = image_emission::emit_native_foreign_adapter(adapter);
/// }
/// ```
///
/// An issued bridge alone has no bound import program.
/// ```compile_fail,E0308
/// fn publish(bridge: published_object::NativeForeignBridge) {
///     let _ = image_emission::emit_native_foreign_adapter(bridge);
/// }
/// ```
///
/// Even with a genuine object, its public readback cannot replace the import code.
/// ```compile_fail,E0308
/// fn replace(object: published_object::ForeignAdapterObject,
///            imports: machine_code::import_code::EncodedImportProgram) {
///     let mut parts = object.into_parts();
///     parts.imports = imports;
///     let _ = image_emission::emit_native_foreign_adapter(parts);
/// }
/// ```
pub fn emit_native_foreign_adapter(
    object: published_object::ForeignAdapterObject,
) -> Result<NativeForeignAdapterImage, Box<NativeForeignAdapterEmissionError>> {
    let published_object::ForeignAdapterObjectParts {
        bridge,
        locator,
        application,
        imports,
        object,
        relocations,
        export,
        export_commitment,
    } = object.into_parts();
    let name = object
        .layout
        .symbols
        .get(object.layout.entry_symbol)
        .name
        .as_bytes()
        .to_vec();
    let image = FinalImageInput {
        target: object.target,
        import_program: imports,
        object: &object,
        relocations: &relocations,
        text_bytes: bridge.bytes(),
        data_bytes: &[],
    }
    .into_image();
    let entry = image.symbol_table.entry_symbol;
    let emitted = emit_shared_function_container(
        image,
        entry,
        export_commitment,
        name,
        Some(locator.target()),
    )
    .map_err(|(_, diagnostic)| diagnostic);
    match emitted {
        Ok(container) => Ok(NativeForeignAdapterImage {
            bridge,
            locator,
            application,
            export,
            image_digest: wire::crypto::blake3::hash(container.contents()).into(),
            container,
        }),
        Err(diagnostic) => Err(Box::new(NativeForeignAdapterEmissionError {
            bridge,
            locator,
            application,
            diagnostic,
        })),
    }
}
