// Admit the selected source-owned Build entry and its original Build value
// against the actual accepted invocation module. Host effects remain bounded
// by structurally emitted compiler-owned Build protocol companions.

use super::build_value::BuildValueAdmission;
use super::{BuildMachineExecutionMode, BuildMachineFilesystemScope};
use build_consent::filesystem_authority::FilesystemMetadataLayout;
use build_model::values::BuildTimeValue;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

pub struct SelectedBuildMachine {
    receiver: source_compiler::publication::CheckedBuildReceiver,
    pub symbol: SymbolHandle,
    pub name: String,
    pub normalized_callable_identity: String,
    pub value_admission: BuildValueAdmission,
    pub filesystem_reachable: bool,
    pub execution_mode: BuildMachineExecutionMode,
    pub initial_build: BuildTimeValue,
}

impl SelectedBuildMachine {
    pub fn receiver_for<'module>(
        &self,
        module: &'module terminal_psi::TerminalModule,
    ) -> Result<&'module terminal_psi::StructuralParameterDeclaration, String> {
        self.receiver.parameter_for(module)
    }
}

pub fn select_build_machine(
    typed: &source_compiler::representations::source_state::TypedTrees,
    entry: crate::source_assembly::BuildSourceSelection,
) -> Result<&source_compiler::representations::source_state::machine::Machine, Vec<Diagnostic>> {
    let mut machines = typed.machines().iter().filter(|machine| {
        typed.symbols.symbol_source_is_selected(machine.symbol)
            && typed.symbols.symbol_source_span(machine.symbol) == Some(entry.entry())
    });
    match (machines.next(), machines.next()) {
        (Some(machine), None) => Ok(machine),
        _ => Err(vec![
            Diagnostic::error("the selected Build declaration has no unique typed machine")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
                .with_source_span(entry.entry()),
        ]),
    }
}

pub fn admit_build_machine(
    invocation: source_compiler::CheckedBuildInvocation,
    machine_symbol: SymbolHandle,
    filesystem_scope: &mut BuildMachineFilesystemScope,
) -> Result<
    (
        SelectedBuildMachine,
        source_compiler::PreparedBuildInvocation,
    ),
    Vec<Diagnostic>,
> {
    admit_build_machine_with_timings(
        invocation,
        machine_symbol,
        filesystem_scope,
        &mut artifacts::compile_timings::CompileTimings::default(),
    )
}

pub fn admit_build_machine_with_timings(
    invocation: source_compiler::CheckedBuildInvocation,
    machine_symbol: SymbolHandle,
    filesystem_scope: &mut BuildMachineFilesystemScope,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<
    (
        SelectedBuildMachine,
        source_compiler::PreparedBuildInvocation,
    ),
    Vec<Diagnostic>,
> {
    let prepared = invocation.accepted();
    let typed = prepared.source();
    let receiver = prepared.build_receiver(machine_symbol).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
    })?;
    let machine = typed.machine(machine_symbol).ok_or_else(|| {
        vec![
            Diagnostic::error("prepared Build program lost its selected entry")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
    })?;
    let machine_name = machine.name.as_str().to_owned();
    let normalized_callable_identity =
        typed
            .machine_callable_identity_text(machine)
            .ok_or_else(|| {
                vec![
                Diagnostic::error(
                    "internal compiler error: selected build machine has no resolved callable ID",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
            ]
            })?;
    let value_admission = BuildValueAdmission::admit(typed)?;

    let publication = invocation.prepare_publication_with_timings(timings)?;
    let filesystem_reachable = publication.uses_build_filesystem();

    let initial_build = value_admission.initial_value();
    let execution_mode = if !filesystem_reachable {
        BuildMachineExecutionMode::Pure
    } else {
        let filesystem = filesystem_scope.establish_filesystem_access()?;
        BuildMachineExecutionMode::Granted {
            filesystem,
            filesystem_metadata_layout: FilesystemMetadataLayout::default(),
        }
    };
    let machine = SelectedBuildMachine {
        receiver,
        symbol: machine_symbol,
        name: machine_name,
        normalized_callable_identity,
        value_admission,
        filesystem_reachable,
        execution_mode,
        initial_build,
    };
    Ok((machine, publication))
}
