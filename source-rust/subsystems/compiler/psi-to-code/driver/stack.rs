//! Stack machine lowering consumes admitted operations before register selection.
// Support module for `driver`: emits WebAssembly artifacts directly from an
// admitted realization without entering register-machine instruction selection.

use super::{AdmittedRealization, Produced, runtime};
use diagnostics::Diagnostic;
use published_object_verification::RetainedStageInputs;
use target_bound_proposal::TerminalNativeRealizationProposal;

pub(super) fn produce(
    artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    proposal: &TerminalNativeRealizationProposal,
    native_target: target::NativeTarget,
    realization: AdmittedRealization<'_>,
    selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
    image_request: &target::ExecutableImageEmissionRequest,
) -> Result<Produced, Vec<Diagnostic>> {
    let target_profile = proposal.target_profile();
    let entry_machine = realization
        .entry_settlement
        .as_ref()
        .and_then(|s| s.physical_entry_machine());
    let plan = target_lowering::stack::StackBodyPlan::lower(
        realization.admitted.input.optimization_input(),
    )
    .map_err(|reason| vec![Diagnostic::error(reason)])?;

    let product_name_owned = match image_request {
        target::ExecutableImageEmissionRequest::ForeignSharedLibrary(shared) => Some(
            shared
                .file_name
                .strip_suffix(".wasm")
                .unwrap_or(&shared.file_name),
        ),
        target::ExecutableImageEmissionRequest::Direct { .. }
        | target::ExecutableImageEmissionRequest::DynamicElf { .. }
        | target::ExecutableImageEmissionRequest::WasmModule
        | target::ExecutableImageEmissionRequest::WasmComponent => {
            proposal.application().name.as_deref()
        }
    };
    let emitted = crate::wasm::emit_wasm_module(crate::wasm::WasmEmitRequest {
        plan: &plan,
        target_profile,
        native_target,
        entry_machine,
        image_request,
        emit_name_section: true,
        product_name: product_name_owned,
        selections: proposal
            .post_terminal_optimizations()
            .selections()
            .selections(),
    })?;

    let runtime_provisions = realization.runtime_provisions.map(|provisions| {
        native_artifact::TerminalRuntimeProvisions::from_plan(
            provisions
                .map_adapters(runtime::foreign_adapters::compile)
                .map_adapters(native_artifact::emit_runtime_adapter),
        )
    });
    let image_providers = native_artifact::NativeImageProviders::from_admission(
        realization.admitted.providers,
        selected_provider_plans,
    )?;
    let shared_file_name = match image_request {
        target::ExecutableImageEmissionRequest::ForeignSharedLibrary(shared) => {
            Some(shared.file_name.as_str())
        }
        target::ExecutableImageEmissionRequest::Direct { .. }
        | target::ExecutableImageEmissionRequest::DynamicElf { .. }
        | target::ExecutableImageEmissionRequest::WasmModule
        | target::ExecutableImageEmissionRequest::WasmComponent => None,
    };
    let file_name = wasm_output_file_name(shared_file_name, proposal.application().name.as_deref());

    let wasm_artifact =
        native_artifact::WasmNativeArtifact::from_emitted(native_artifact::WasmArtifactInput {
            psi: std::sync::Arc::clone(artifact),
            target_profile,
            target: native_target,
            file_name: file_name.into(),
            wasm_bytes: emitted.wasm_bytes,
            wit_text: emitted.wit_text.map(Into::into),
            exported_symbols: emitted
                .exported_symbols
                .into_iter()
                .map(Into::into)
                .collect(),
            is_memory64: emitted.is_memory64,
            providers: image_providers,
        })
        .map_err(|reason| vec![Diagnostic::error(reason)])?;

    let retained_inputs =
        RetainedStageInputs::from_bodies(None, Vec::new()).map_err(|d| vec![d])?;
    Ok(Produced::Image(
        native_artifact::FinishedNativeImage::from_wasm(wasm_artifact, runtime_provisions),
        retained_inputs,
    ))
}

fn wasm_output_file_name(shared_file_name: Option<&str>, application_name: Option<&str>) -> String {
    let base = shared_file_name.or(application_name).unwrap_or("program");
    if base.ends_with(".wasm") {
        base.to_owned()
    } else {
        format!("{base}.wasm")
    }
}

#[cfg(test)]
mod tests {
    use super::wasm_output_file_name;

    #[test]
    fn wasm_output_file_name_normalizes_extension_and_fallback() {
        assert_eq!(
            wasm_output_file_name(Some("libfoo.wasm"), Some("ignored")),
            "libfoo.wasm"
        );
        assert_eq!(
            wasm_output_file_name(Some("libfoo"), Some("ignored")),
            "libfoo.wasm"
        );
        assert_eq!(wasm_output_file_name(None, Some("app.wasm")), "app.wasm");
        assert_eq!(wasm_output_file_name(None, Some("app")), "app.wasm");
        assert_eq!(wasm_output_file_name(None, None), "program.wasm");
    }
}
