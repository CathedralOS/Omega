// Select and validate the hosted program entry wrapper once reachable physical
// frames and stack demands have closed.
//
// We verify that the `PhysicalFrameProgram`, `StackDemand`, and any
// `AdmittedHostedReceiver` agree on Psi identity, target, entry machine, and
// profile. From those we choose one of four `HostedEntryMode`s: `LinuxArguments`
// for Linux CLI schemas, `Receiver` when a hosted receiver binding is present,
// `LoaderStack` when foreign calls force execution onto the OS loader stack, or
// `OwnedStack` when the entire call graph fits in a private fixed stack. Modes
// running on the loader stack are checked against the target's supply minus
// `LOADER_STACK_HEADROOM_BYTES`; owned-stack modes reserve a 16-byte-aligned
// stack plus aligned private-RAM extents.
//
// This module does not assign concrete BSS addresses. `plan_storage` only proves
// that the stack and receiver extents fit without overflow starting from origin
// zero; final placement is deferred to image layout.
//
// Unit tests for fixed-stack sizing and alignment rejection live in `tests.rs`.
use crate::hosted_entry::ReceiverStorage;
use diagnostics::Diagnostic;
use frame_planning::PhysicalFrameProgram;
use machine_code::hosted_entry::HostedEntryMode;
use machine_code::physical_stack::StackDemand;
use physical_recipes::hosted_program::{
    HostedProgram, HostedProgramContext, HostedProgramParts, HostedStackBacking, HostedStackLayout,
    PrivateRamExtent,
};
use program_entry_contracts::hosted_receiver::AdmittedHostedReceiver;
use target_vocabulary::publication::EmissionProgramFacts;

pub struct HostedProgramEntryRequest<'a> {
    pub frame: &'a PhysicalFrameProgram, // Closed physical frames whose entry machine we are wrapping.
    pub program: &'a EmissionProgramFacts, // Semantic signature facts used to detect free Unit entries.
    pub receiver: Option<AdmittedHostedReceiver>, // Checked receiver/CLI contract, if the entry takes hosted inputs.
    pub demand: StackDemand, // Measured call-graph stack bound; must match `frame`'s Psi, target, and entry.
}

impl HostedProgramEntryRequest<'_> {
    pub fn is_needed(
        frame: &PhysicalFrameProgram,
        program: &EmissionProgramFacts,
        selected: Option<target::TargetProfile>,
    ) -> bool {
        needs_hosted_entry(frame, program, selected)
    }
}

pub type PlannedHostedProgramEntry =
    HostedProgram<crate::PhysicalRecipeOrigin, HostedProgramContext<AdmittedHostedReceiver>>;

/// A target realizes a hosted Unit program when some catalogued profile on it
/// enters through an operating-system loader into a hosted application.
pub(crate) fn supports_unit_entry(target: target::NativeTarget) -> bool {
    target::TargetProfile::ALL.into_iter().any(|profile| {
        let slot = profile.program_entry_slot();
        profile.native_realization() == Some(target)
            && slot.schema == target::ProgramEntrySchema::HostedApplication
            && slot.physical_contract_package.is_some()
    })
}

pub fn needs_hosted_entry(
    frame: &PhysicalFrameProgram,
    program: &EmissionProgramFacts,
    selected: Option<target::TargetProfile>,
) -> bool {
    if let Some(profile) = selected {
        return profile != target::TargetProfile::UefiX64;
    }
    supports_unit_entry(frame.instructions.target)
        && program
            .functions
            .iter()
            .find(|function| function.machine == frame.instructions.entry)
            .is_some_and(|function| {
                matches!(
                    function.result,
                    operation_operands::values::AbstractFunctionResult::Unit
                ) && function.entry_claims.is_empty()
                    && function.parameters.is_empty()
                    && function.structural_parameters.is_empty()
            })
}

pub fn plan_hosted_program_entry(
    input: HostedProgramEntryRequest<'_>,
) -> Result<PlannedHostedProgramEntry, Diagnostic> {
    plan_hosted_program_entry_for_machine(input, None)
}

pub fn plan_hosted_program_entry_for_machine(
    input: HostedProgramEntryRequest<'_>,
    entry_override: Option<semantic_vocabulary::MachineId>,
) -> Result<PlannedHostedProgramEntry, Diagnostic> {
    let program = &input.frame.instructions;
    let selected_entry = entry_override.unwrap_or(program.entry);
    let target = program.target;
    let profile = input
        .receiver
        .as_ref()
        .map(|receipt| receipt.source().target_slot().owner);
    let has_free_unit_entry = || {
        supports_unit_entry(target)
            && input
                .program
                .functions
                .iter()
                .find(|function| function.machine == selected_entry)
                .is_some_and(|function| {
                    matches!(
                        function.result,
                        operation_operands::values::AbstractFunctionResult::Unit
                    ) && function.entry_claims.is_empty()
                        && function.parameters.is_empty()
                        && function.structural_parameters.is_empty()
                })
    };
    let needed = if entry_override.is_some() {
        program.contracts.profile() != Some(target::TargetProfile::UefiX64) && has_free_unit_entry()
    } else {
        needs_hosted_entry(input.frame, input.program, profile)
    };
    if !needed
        || input.demand.psi() != program.psi
        || input.demand.target() != target
        || input.demand.entry() != selected_entry
        || (entry_override.is_some() && input.receiver.is_some())
        || input.receiver.as_ref().is_some_and(|receipt| {
            receipt.checked_entry().terminal_psi_identity() != program.psi
                || receipt.checked_entry().terminal_entry() != selected_entry
                || receipt.physical_contract().target_slot() != receipt.source().target_slot()
                || program.contracts.profile() != profile
        })
    {
        return Err(Diagnostic::error(format!(
            "installed private entry RAM lost exact contract, storage, or entry custody for {target:?}"
        )).with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed));
    }
    let receiver = input.receiver;
    let mode = if receiver.as_ref().is_some_and(|binding| {
        binding.source().target_slot().schema == target::ProgramEntrySchema::LinuxCliApplication
    }) {
        HostedEntryMode::LinuxArguments
    } else if receiver.is_some() {
        HostedEntryMode::Receiver
    } else if input.demand.requires_host_stack() {
        if program.contracts.profile().is_none_or(|profile| {
            profile.program_entry_slot().schema != target::ProgramEntrySchema::HostedApplication
        }) {
            return Err(Diagnostic::error(
                "hosted native entry: requires the exact free Unit hosted program entry",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed));
        }
        HostedEntryMode::LoaderStack
    } else {
        HostedEntryMode::OwnedStack
    };
    let recipes = receiver
        .as_ref()
        .map_or(&[][..], |binding| binding.private_entry_ram());
    let storage = recipes
        .iter()
        .map(|recipe| ReceiverStorage {
            contents: recipe.contents().to_vec(),
            observation_header: recipe.observation_header().to_vec(),
            runtime_position: recipe.input().runtime_position,
        })
        .collect::<Vec<_>>();
    let entry_program =
        crate::hosted_entry::plan_hosted_entry(target, mode, &storage).map_err(|message| {
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
        })?;
    if matches!(
        mode,
        HostedEntryMode::LoaderStack | HostedEntryMode::LinuxArguments
    ) {
        check_loader_stack_supply(&input.demand, entry_program.call_overhead())?;
    }
    let backing = if mode == HostedEntryMode::LinuxArguments {
        HostedStackBacking::LinuxArguments(
            receiver.expect("selected argument arrival carries its checked binding"),
        )
    } else if mode == HostedEntryMode::LoaderStack {
        HostedStackBacking::Loader
    } else {
        let layout = plan_storage(
            target,
            input.demand.ceiling_bytes(),
            entry_program.call_overhead(),
            recipes.iter().map(|recipe| PrivateRamExtent {
                alignment: recipe.alignment(),
                contents_bytes: recipe.contents().len() as u64,
                observation_header_bytes: recipe.observation_header().len() as u64,
            }),
        )?;
        match receiver {
            Some(receipt) => HostedStackBacking::Receiver { receipt, layout },
            None => HostedStackBacking::Owned(layout),
        }
    };
    Ok(HostedProgram::from_planner(
        crate::PhysicalRecipeOrigin(()),
        HostedProgramParts {
            context: HostedProgramContext {
                profile: program.contracts.profile(),
                demand: input.demand,
                backing,
            },
            imports: crate::imports::plan_import_program(
                target,
                entry_program.imports().iter().cloned().map(Into::into),
            )
            .map_err(|message| {
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
            })?,
            entry: entry_program,
        },
    ))
}

/// A hosted import runs on the loader's stack, so the checked Omega frames
/// must fit in it with headroom for the frames they cannot see.
fn check_loader_stack_supply(demand: &StackDemand, adapter_bytes: u64) -> Result<(), Diagnostic> {
    use target::LOADER_STACK_HEADROOM_BYTES as HEADROOM;
    let target = demand.target();
    let needed = demand.known_stack_bytes().saturating_add(adapter_bytes);
    let supply = target.loader_stack_supply_bytes(needed);
    if supply.is_some_and(|supply| needed <= supply.saturating_sub(HEADROOM)) {
        return Ok(());
    }
    let path = demand
        .peak_path()
        .iter()
        .map(|machine| format!("machine {machine}"))
        .collect::<Vec<_>>()
        .join(" -> ");
    let target = target::TargetProfile::ALL
        .into_iter()
        .find(|profile| {
            *profile != target::TargetProfile::UefiX64
                && profile.native_realization() == Some(target)
        })
        .map_or("hosted", |profile| profile.target_name());
    let supply = supply.map_or_else(|| "no".to_owned(), |bytes| bytes.to_string());
    Err(Diagnostic::error(format!(
        "hosted native entry: the stack frames on call path {path} need {needed} bytes, but \
         the {target} loader stack supplies {supply} bytes and keeps {HEADROOM} of them for \
         loader and host-call frames; shrink the large locals on that path, because the \
         build cannot choose a larger stack"
    ))
    .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed))
}

fn plan_storage(
    target: target::NativeTarget,
    finite_stack_bytes: Option<u64>,
    call_overhead: u64,
    recipes: impl Iterator<Item = PrivateRamExtent>,
) -> Result<HostedStackLayout, Diagnostic> {
    let invalid = || {
        Diagnostic::error(format!(
            "hosted entry lost exact stack or auxiliary backing for {target:?}"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
    };
    let stack_byte_count = finite_stack_bytes
        .ok_or_else(|| {
            Diagnostic::error("fixed hosted stack needs an admitted finite foreign-stack bound")
                .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
        })?
        .max(16)
        .checked_add(call_overhead)
        .and_then(|size| size.checked_next_multiple_of(16))
        .ok_or_else(invalid)?;
    // If the stack and recipes cannot fit even at origin zero, refuse them
    // here. Image layout will locate each extent using the actual BSS origin.
    let mut minimum_end = 16u64.checked_add(stack_byte_count).ok_or_else(invalid)?;
    let mut private_ram = Vec::new();
    for recipe in recipes {
        if !recipe.alignment.is_power_of_two() {
            return Err(invalid());
        }
        minimum_end = minimum_end
            .checked_next_multiple_of(recipe.alignment)
            .and_then(|offset| offset.checked_add(recipe.contents_bytes))
            .and_then(|offset| offset.checked_add(recipe.observation_header_bytes))
            .ok_or_else(invalid)?;
        private_ram.push(recipe);
    }
    Ok(HostedStackLayout {
        stack_byte_count,
        private_ram,
    })
}

#[cfg(test)]
mod tests;
