// Support module in `abstract_lowering` that admits the executable `ProgramEntry` boundary and verifies receiver, access-view, and private entry RAM custody before object construction.

use crate::abstract_lowering::{
    TerminalAccessViewEstablishment, VerifiedNativeArtifactInput,
    validate_native_program_entry_settlement,
};
use diagnostics::Diagnostic;
use psi_target_layouts::terminal_target_context;
use target_bound_program::entry_settlement::{
    NativeProgramEntrySettlement, ValidatedNativeProgramEntrySettlement,
};

pub fn admit_executable_entry(
    input: &VerifiedNativeArtifactInput,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    program_entry: NativeProgramEntrySettlement<'_>,
    native_target: target::NativeTarget,
) -> Result<Option<ValidatedNativeProgramEntrySettlement>, Vec<Diagnostic>> {
    let plan = input.plan();
    let terminal = input.context().module();
    let source_profile = program_entry.source().target_slot().owner;
    if source_profile.native_realization() != Some(native_target) {
        return Err(entry_error(
            "ProgramEntry installed arguments",
            "source-selected entry deployment does not own the native target",
        ));
    }
    let selections = terminal_target_context(artifact.view(), source_profile.target_name());
    let selected_entry = selections
        .entry(
            artifact.view().identity(),
            terminal,
            terminal_psi::TargetMachineCallable::Machine(plan.entry),
        )
        .map_err(|error| entry_error("ProgramEntry installed arguments", error))?;
    if selected_entry != plan.entry
        || plan.psi != artifact.view().identity()
        // The ordinary deployment path retains the same frozen module. Only
        // distinct allocations need a structural comparison of the whole program.
        || (!std::ptr::eq(terminal, artifact.semantic_module())
            && terminal != artifact.semantic_module())
        || input
            .optimization_input()
            .target_context()
            .is_some_and(|retained| retained != &selections)
        || terminal.entry != Some(terminal_psi::TargetMachineCallable::Machine(plan.entry))
            && (input.optimization_input().target_context().is_none()
                || program_entry.checked_entry.is_none())
        || program_entry.checked_entry.is_some_and(|receipt| {
            program_entry
                .physical_adapter()
                .map_or(receipt.terminal_entry(), |adapter| adapter.machine())
                != selected_entry
                || receipt.source_signature_identity() != program_entry.source().identity().bytes()
                || receipt.terminal_psi_identity() != artifact.view().identity()
        })
    {
        return Err(entry_error(
            "ProgramEntry installed arguments",
            "native entry lost its exact source-selected Terminal member",
        ));
    }
    let access_view_establishments = input.access_view_establishments();
    let lowered_entry = plan.function(plan.entry);
    let terminal_entry = terminal.machine(selected_entry);
    let lowered_attachment = lowered_entry.and_then(|function| function.attachment);
    let terminal_attachment = terminal_entry.and_then(|machine| machine.attachment);
    let parameters_preserved = match (lowered_entry, terminal_entry) {
        (Some(function), Some(machine)) => {
            function.structural_parameters.as_ref() == machine.structural_parameters.as_slice()
        }
        _ => false,
    };
    if lowered_attachment != terminal_attachment || !parameters_preserved {
        return Err(entry_error(
            "ProgramEntry installed arguments",
            "lowered entry does not preserve the source-selected receiver identity",
        ));
    }
    // Schemas without a semantic bridge or private entry RAM need no receiver
    // settlement, but they still cannot carry bound access-view establishments
    // because no hosted entry boundary exists to lend their referents.
    let requires_semantic_bridge = matches!(
        program_entry.source().target_slot().schema,
        target::ProgramEntrySchema::ProgramStorageApplication
            | target::ProgramEntrySchema::UefiPhysicalImage
            | target::ProgramEntrySchema::LinuxCliApplication
    );
    let requires_installed_storage = !input.private_entry_ram().is_empty();
    if !requires_installed_storage && !requires_semantic_bridge {
        return entry_boundary_without_receiver(access_view_establishments);
    }
    let checked_entry = program_entry.checked_entry.ok_or_else(|| {
        entry_error(
            "ProgramEntry installed arguments",
            "executable entry bridge requires exact checked entry custody",
        )
    })?;
    let settled = validate_native_program_entry_settlement(
        artifact,
        checked_entry,
        program_entry,
        native_target,
    )
    .map_err(|error| entry_error("ProgramEntry receiver custody", error))?;
    Ok(Some(
        settled
            .with_access_view_establishments(access_view_establishments)
            .with_private_entry_ram(input.private_entry_ram()),
    ))
}

fn entry_boundary_without_receiver(
    access_view_establishments: &[TerminalAccessViewEstablishment],
) -> Result<Option<ValidatedNativeProgramEntrySettlement>, Vec<Diagnostic>> {
    if access_view_establishments.is_empty() {
        return Ok(None);
    }
    Err(entry_error(
        "ProgramEntry access-view custody",
        "bound access-view establishments require the hosted entry boundary that lends each referent; this admission retains none",
    ))
}

fn entry_error(context: &str, error: impl std::fmt::Display) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!("native artifact {context} failed: {error}"))
            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
    ]
}
