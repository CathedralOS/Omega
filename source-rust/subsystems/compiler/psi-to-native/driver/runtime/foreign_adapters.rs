// Runtime adapters are native compilation roots even when the application runs
// in Psi. Runtime metadata captures requests; this producer owns their physical
// planning and encoding. A failed optional adapter remains a boundary-local error.

pub(crate) use entry_planning::PlannedForeignAdapter;
pub(crate) type EncodedForeignAdapter = encoded_body::entries::EncodedForeignAdapter;
pub(crate) use resolved_layout::entries::ResolvedForeignAdapter;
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
        .and_then(place)
        .and_then(construct)
}

pub(crate) fn encode(
    entry: bound_framed_machine::entries::BoundForeignAdapter<entry_planning::PhysicalRecipeOrigin>,
) -> Result<EncodedForeignAdapter, String> {
    native_encoding::encode(entry)
        .map_err(|reason| format!("foreign runtime adapter physical transport: {reason:?}"))
}

pub(crate) fn place(adapter: EncodedForeignAdapter) -> Result<ResolvedForeignAdapter, String> {
    placement::resolve(adapter).map_err(|error| error.to_string())
}

pub(crate) fn construct(adapter: ResolvedForeignAdapter) -> Result<ObjectForeignAdapter, String> {
    object_file::publish(adapter)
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
