// Support module for `driver::runtime`: plans, binds, encodes, and publishes
// individual `NativeForeignAdapterRequest`s into `ForeignAdapterObject`s.
// Runtime adapters are native compilation roots even when the application runs
// in Psi; a failed optional adapter stays a boundary-local `Err(String)`.

pub(crate) use entry_planning::PlannedForeignAdapter;
pub(crate) type EncodedForeignAdapter = encoded_body::entries::EncodedForeignAdapter;
pub(crate) type ObjectForeignAdapter = published_object::ForeignAdapterObject;

pub(crate) fn plan(
    request: crate::driver::runtime::NativeForeignAdapterRequest,
) -> Result<PlannedForeignAdapter, String> {
    let (request, locator, application) = request.into_parts();
    entry_planning::plan(entry_planning::ForeignAdapterPlanning {
        request,
        locator,
        application,
    })
}

pub(crate) fn compile(
    request: crate::driver::runtime::NativeForeignAdapterRequest,
) -> Result<ObjectForeignAdapter, String> {
    plan(request)
        .map(|planned| entry_planning::plan(entry_planning::ForeignAdapterBinding(planned)))
        .and_then(encode)
        .and_then(publish)
}

pub(crate) fn encode(
    entry: bound_framed_machine::entries::BoundForeignAdapter<entry_planning::PhysicalRecipeOrigin>,
) -> Result<EncodedForeignAdapter, String> {
    placement::encoding::encode(entry)
        .map_err(|reason| format!("foreign runtime adapter physical transport: {reason:?}"))
}

pub(crate) fn publish(adapter: EncodedForeignAdapter) -> Result<ObjectForeignAdapter, String> {
    placement::publish(adapter)
}

/// Exercise the runtime adapter compiler with the explicit ABI inputs supplied
/// by the external C and provider-process tests.
#[cfg(feature = "test-support")]
pub fn compile_runtime_foreign_adapter(
    bridge: calling_conventions::NativeForeignBridgeRequest,
    locator: target::NormalizedForeignLocator,
    application: [u8; 32],
) -> Result<published_object::ForeignAdapterObject, String> {
    compile(
        crate::driver::runtime::NativeForeignAdapterRequest::for_test(bridge, locator, application),
    )
}
