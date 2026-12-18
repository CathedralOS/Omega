// Formats the settled provider slots and foreign/host bindings received by a registered test product for plan reporting.
use product_publication::{CompletedProduct, RetainedPsiProgram};
use target_vocabulary::{BoundarySettlementRealization, NormalizedForeignCallMechanism};

// Shared between `describe_retained` (`RetainedPsiProgram`) and `describe` (`CompletedProduct`),
// which expose the same artifact/runtime methods under different borrow shapes.
macro_rules! describe_with {
    ($artifact:expr, $runtime:expr) => {{
        let Some(runtime) = $runtime else {
            return Ok("bindings: no runtime binding receipt".into());
        };
        let Some(artifact) = $artifact else {
            return Err("the test lost its retained Psi binding inventory");
        };
        let root = (artifact, runtime.host_provisions());
        let components = runtime.components()?.iter().map(|component| {
            (
                component.artifact().as_ref(),
                component.runtime().host_provisions(),
            )
        });
        let mut bindings = Vec::new();
        for (artifact, provisions) in std::iter::once(root).chain(components) {
            let module = artifact.semantic_module();
            let program = artifact.view().identity().program_fingerprint;
            let boundary = |id| {
                module
                    .boundary_machine(id)
                    .and_then(|row| module.identities.text(row.identity))
                    .map_or_else(|| format!("boundary #{}", id.get()), str::to_owned)
            };
            if let Some(installation) = provisions.installation() {
                for (slot, machine) in installation.providers() {
                    let name = module
                        .machine(machine)
                        .and_then(|body| body.declaration.as_ref())
                        .and_then(|decl| module.identities.text(decl.machine.identity()))
                        .unwrap_or("machine");
                    bindings.push(format!(
                        "{program} {} => {name} #{}",
                        boundary(slot),
                        machine.get()
                    ));
                }
            }
            for host in provisions.host() {
                let selected = match &host.realization {
                    BoundarySettlementRealization::Builtin(realization) => {
                        format!("{realization:?}")
                    }
                    BoundarySettlementRealization::NormalizedForeignCall(binding) => {
                        match &binding.mechanism {
                            NormalizedForeignCallMechanism::FixedActivation(call) => {
                                format!("fixed activation {:?}", call.action.operation())
                            }
                            NormalizedForeignCallMechanism::SystemCall(call) => {
                                format!("syscall {}", call.number)
                            }
                            NormalizedForeignCallMechanism::Component {
                                provider,
                                candidate,
                                ..
                            } => format!(
                                "component {} machine #{}",
                                provider.program_fingerprint,
                                candidate.get()
                            ),
                            NormalizedForeignCallMechanism::BuildImport { locator, .. }
                            | NormalizedForeignCallMechanism::Import { locator, .. } => {
                                describe_import(locator.locator())
                            }
                            NormalizedForeignCallMechanism::CompilerImport { import, .. } => {
                                format!("compiler import {import:?}")
                            }
                            NormalizedForeignCallMechanism::Table { byte_offset, .. } => {
                                format!("table byte {byte_offset}")
                            }
                        }
                    }
                };
                bindings.push(format!(
                    "{program} {} => {selected}",
                    boundary(host.boundary)
                ));
            }
        }
        // Sort bindings so plan descriptions are deterministic regardless of component or provision iteration order.
        bindings.sort_unstable();
        Ok(if bindings.is_empty() {
            "bindings: none".into()
        } else {
            format!("bindings: {}", bindings.join(", "))
        })
    }};
}

pub(super) fn describe_retained(psi: &RetainedPsiProgram) -> Result<String, &'static str> {
    describe_with!(Some(psi.psi_artifact()), psi.execution_provisions())
}

pub(super) fn describe(report: &CompletedProduct) -> Result<String, &'static str> {
    let runtime = report.runtime_provisions().map(|p| p.execution());
    let artifact = report
        .retained_native_program()
        .map(|p| p.psi_artifact())
        .or_else(|| report.artifact());
    describe_with!(artifact, runtime)
}

fn describe_import(locator: &semantic_vocabulary::ForeignLocatorCandidate) -> String {
    use semantic_vocabulary::ForeignLocatorCandidate::*;
    match locator {
        PeByName { library, export } => format!(
            "import {}!{}",
            library.escape_ascii(),
            export.escape_ascii()
        ),
        PeByOrdinal { library, ordinal } => {
            format!("import {} ordinal {ordinal}", library.escape_ascii())
        }
        ElfVersioned {
            object,
            symbol,
            version,
        } => format!(
            "import {} {}@{}",
            object.escape_ascii(),
            symbol.escape_ascii(),
            version.escape_ascii()
        ),
        MachODylibSymbol {
            install_name,
            symbol,
        } => format!(
            "import {} {}",
            install_name.escape_ascii(),
            symbol.escape_ascii()
        ),
        WasmImport { module, name } => format!(
            "import wasm {}::{}",
            module.escape_ascii(),
            name.escape_ascii()
        ),
    }
}
