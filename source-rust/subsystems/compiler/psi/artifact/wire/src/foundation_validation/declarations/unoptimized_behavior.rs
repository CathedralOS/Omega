// Validates the retained `unoptimized_behavior` table so every entry names known callees,
// boundaries, and services and covers every semantic contribution in its executable machine.

use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::InvocationSite;
use terminal_psi::{TerminalModule, UnoptimizedBehaviorOperation as Operation};

pub(crate) fn validate(module: &TerminalModule) -> Result<(), CodecError> {
    if module.execution.unoptimized_behavior.is_empty() {
        return Ok(());
    }
    super::super::super::wire::require_increasing(
        module
            .execution
            .unoptimized_behavior
            .iter()
            .map(|body| body.machine),
        "unoptimized semantic bodies",
    )?;
    for body in &module.execution.unoptimized_behavior {
        let known_machine = |machine| {
            module.machine(machine).is_some()
                || module.unoptimized_machine_behavior(machine).is_some()
        };
        for operation in &body.operations {
            match operation {
                Operation::Invocation { site, callee, .. } => {
                    if matches!(site, InvocationSite::ExternalCompletion(_))
                        || !known_machine(*callee)
                    {
                        return malformed(
                            "unoptimized invocation has an unknown callee or wrong site role",
                        );
                    }
                }
                Operation::NominalCleanup { callee, .. } if !known_machine(*callee) => {
                    return malformed("unoptimized cleanup has an unknown callee");
                }
                Operation::BoundaryInvocation { site, boundary, .. } => {
                    if matches!(
                        site,
                        InvocationSite::InvokeNoNormal(_) | InvocationSite::Cleanup { .. }
                    ) || module.boundary_machine(*boundary).is_none()
                    {
                        return malformed(
                            "unoptimized boundary invocation has an unknown declaration or wrong site role",
                        );
                    }
                }
                Operation::InstructionService { service, .. }
                    if module.service(*service).is_none() =>
                {
                    return malformed("unoptimized instruction names an unknown service");
                }
                Operation::NominalCleanup { .. }
                | Operation::InstructionService { .. }
                | Operation::Crash { .. } => {}
            }
        }
        let Some(machine) = module.machine(body.machine) else {
            continue;
        };
        for current in terminal_psi::UnoptimizedMachineBehavior::capture(machine).operations {
            if !body
                .operations
                .iter()
                .any(|retained| same_contribution(*retained, current))
            {
                return malformed("unoptimized behavior omits an executable semantic contribution");
            }
        }
    }
    Ok(())
}

fn same_contribution(left: Operation, right: Operation) -> bool {
    match (left, right) {
        (
            Operation::Invocation { callee: left, .. },
            Operation::Invocation { callee: right, .. },
        )
        | (
            Operation::NominalCleanup { callee: left, .. },
            Operation::NominalCleanup { callee: right, .. },
        ) => left == right,
        (
            Operation::BoundaryInvocation { boundary: left, .. },
            Operation::BoundaryInvocation {
                boundary: right, ..
            },
        ) => left == right,
        (
            Operation::InstructionService { service: left, .. },
            Operation::InstructionService { service: right, .. },
        ) => left == right,
        (Operation::Crash { cause: left, .. }, Operation::Crash { cause: right, .. }) => {
            left == right
        }
        _ => false,
    }
}
