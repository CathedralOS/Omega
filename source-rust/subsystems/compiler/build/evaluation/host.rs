// Host import adapters for an evaluated Build program.
//
// A running Build machine interacts with the compiler through bounded host
// surfaces: declaration and provider binding effects (`bindings`), captured-input
// and output filesystem calls (`filesystem`), fixed-peer UDP datagrams (`network`),
// reviewed external program launches (`programs`), and project/dependency/log
// host requests (`requests`). Each adapter authenticates its compiler-issued
// facet, opaque marker, or activation ticket before recording or executing an
// effect.
//
// Opaque structural marker identities are partitioned into disjoint bands across
// the host adapters so forged or cross-surface markers never collide:
// - guest allocations: `0..` (below `1 << 59`)
// - workspace snapshots (`requests/workspace.rs`): `[1 << 59, 1 << 60)`
// - reflected services (`requests/dependency_options.rs`): `[1 << 60, 1 << 61)`
// - dependency option sets (`requests/dependency_options.rs`): `[1 << 61, 1 << 62)`
// - activation-scoped handles (`requests/requests.rs`): `[1 << 62, 1 << 63)`
// - descending filesystem and product-description markers: `u64::MAX - 1` down to `2`
// - original `Output` root marker: `ORIGINAL_OUTPUT_IDENTITY` (`u64::MAX`)

#[path = "host/bindings/bindings.rs"]
pub mod bindings;
#[path = "host/filesystem/filesystem.rs"]
pub(crate) mod filesystem;
pub(crate) mod network;
#[path = "host/programs/programs.rs"]
pub(crate) mod programs;
#[path = "host/requests/requests.rs"]
pub mod requests;

// The original Output occupies the top existing host-marker slot. Dynamic
// filesystem and Product-description markers descend strictly below it.
pub(crate) const ORIGINAL_OUTPUT_IDENTITY: u64 = u64::MAX;

pub(crate) fn descending_host_marker_identity(position: u64) -> Option<u64> {
    ORIGINAL_OUTPUT_IDENTITY
        .checked_sub(position.checked_add(1)?)
        .filter(|identity| *identity > 1)
}

pub(crate) fn descending_host_marker_position(identity: u64) -> Option<usize> {
    if identity <= 1 {
        return None;
    }
    usize::try_from(
        ORIGINAL_OUTPUT_IDENTITY
            .checked_sub(identity)?
            .checked_sub(1)?,
    )
    .ok()
}

/// Whether `effect` is the emitted call a host row was published for. The
/// three adapters find an effect's row by this and by nothing else. A row
/// names its call by machine, operation and boundary because an operation
/// identity is unique within its machine only: two helper machines of one
/// Build script make their calls at the same operation numbers.
pub(crate) fn effect_call_site(
    effect: &terminal_interpreter::TerminalEffect,
) -> Option<source_compiler::publication::BuildCallSite> {
    if let terminal_interpreter::TerminalEffect::BoundaryCall { site: actual, .. } = effect {
        Some(source_compiler::publication::BuildCallSite {
            machine: actual.machine,
            operation: actual.operation,
            boundary: actual.boundary,
        })
    } else {
        None
    }
}

pub(crate) fn is_call_at(
    effect: &terminal_interpreter::TerminalEffect,
    site: source_compiler::publication::BuildCallSite,
) -> bool {
    effect_call_site(effect) == Some(site)
}

/// A row's local coordinates are meaningful only in the code and invocation
/// that published it. Another invocation of identical code must not use this
/// activation's receiver, tickets or filesystem scope.
pub(crate) fn require_effect_owner(
    effect: &terminal_interpreter::TerminalEffect,
    artifact: &terminal_codec::TerminalExecutionIdentity,
) -> Result<(), terminal_interpreter::TerminalEffectRejection> {
    let terminal_interpreter::TerminalEffect::BoundaryCall { site, .. } = effect else {
        return Err(terminal_interpreter::TerminalEffectRejection::new(
            "not a Build host effect",
        ));
    };
    if &site.program != artifact {
        return Err(terminal_interpreter::TerminalEffectRejection::new(
            "Build host effect belongs to another accepted artifact",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::is_call_at;
    use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
    use source_compiler::publication::BuildCallSite;
    use terminal_interpreter::TerminalEffect;

    fn site(machine: u64, operation: u64, boundary: u64) -> BuildCallSite {
        BuildCallSite {
            machine: MachineId::new(machine).unwrap(),
            operation: OperationId::new(operation).unwrap(),
            boundary: BoundaryMachineId::new(boundary).unwrap(),
        }
    }

    fn call(at: BuildCallSite) -> TerminalEffect {
        TerminalEffect::BoundaryCall {
            float_evaluation:
                terminal_interpreter::float_result_policy::FloatEvaluation::CompileTime,
            site: terminal_interpreter::TerminalEffectWait {
                program: terminal_codec::TerminalExecutionIdentity::portable(
                    terminal_psi::TerminalPsiIdentity {
                        vocabulary_marker: terminal_psi::TerminalModule::for_entry(at.machine)
                            .vocabulary_marker,
                        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0; 32]),
                    },
                ),
                machine: at.machine,
                block: semantic_vocabulary::BlockId::new(1).unwrap(),
                operation: at.operation,
                boundary: at.boundary,
            },
            arguments: vec![],
            structural_arguments: vec![],
            byte_sequence_arguments: vec![],
            completion_receipts: vec![],
            result: terminal_psi::BoundaryMachineResult::Unit,
        }
    }

    /// Two helper machines call the same boundary at the same operation
    /// number. A row published for one is not the other's call.
    #[test]
    fn a_row_answers_only_for_the_call_of_its_own_machine() {
        let row = site(2, 1, 3);
        assert!(is_call_at(&call(row), row));
        assert!(!is_call_at(&call(site(4, 1, 3)), row));
        assert!(!is_call_at(&call(site(2, 5, 3)), row));
        assert!(!is_call_at(&call(site(2, 1, 6)), row));
    }

    #[test]
    fn descending_host_marker_position_inverts_descending_identities() {
        for slot in [0u64, 1, 2, 17, 1024] {
            let id = super::descending_host_marker_identity(slot).expect("valid slot");
            assert_eq!(
                super::descending_host_marker_position(id),
                Some(slot as usize)
            );
        }
        assert_eq!(
            super::descending_host_marker_position(super::ORIGINAL_OUTPUT_IDENTITY),
            None
        );
        assert_eq!(super::descending_host_marker_position(1), None);
        assert_eq!(super::descending_host_marker_position(0), None);
    }
}
