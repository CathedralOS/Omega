// Wire codecs for basic-block terminators, structural-case successor edges, and external completions.

use super::super::super::CodecError;
use super::super::super::contract_wire::{CrashPredicate, Successor};
use super::super::super::wire::{Reader, Writer};
use super::super::super::wire_fields::{
    Argument, Arguments, ClaimBinding, ClaimTransfers, CleanupAction, CrashRoutes, Field, Id, Ids,
    List, Optional, Path, PrivilegeExit as PrivilegeExitField, ProofTerms, ScalarTerms, U32,
    wire_enum, wire_record,
};
use terminal_psi::{ExternalCompletionKind, StructuralCaseSuccessorEdge, Terminator};

wire_record! {
    CaseSuccessor: StructuralCaseSuccessorEdge {
        edge: Id,
        target: Id,
        case: Id,
        payload_fields: Ids,
        structural_arguments: Arguments,
        cleanup_actions: List<CleanupAction>,
    }
}

// @Volatile: terminator and external-completion tags are part of the published Psi wire format
// and must stay in sync with `encoding.md` and `spec_tag_tables`.
wire_enum! {
    TerminatorRow: Terminator, "Terminator" {
        20 => EliminateEmpty { edge: Id, source: Id, path: Path },
        19 => InvokeNoNormal {
            edge: Id,
            static_reach_binding: Optional<U32>,
            required_contract: Optional<Id>,
            callee: Id,
            arguments: Ids,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            structural_arguments: Arguments,
            claim_transfers: ClaimTransfers,
            requirement_obligations: Ids,
            crash_continuations: CrashRoutes,
        },
        17 => ExternalCompletion {
            edge: Id,
            boundary: Id,
            kind: CompletionKind,
            arguments: Ids,
            structural_arguments: Arguments,
            requirement_obligations: Ids,
            frontier_lower_bound: Ids,
        },
        14 => Jump {
            edge: Id,
            target: Id,
            arguments: Ids,
            erased_arguments: ScalarTerms,
            erased_proof_arguments: ProofTerms,
            structural_arguments: Arguments,
            cleanup_actions: List<CleanupAction>,
        },
        2 => Return { edge: Id, value: Id, cleanup_actions: List<CleanupAction> },
        13 => ReturnUnit { edge: Id, cleanup_actions: List<CleanupAction> },
        18 => ReturnStructural {
            edge: Id,
            source: Id,
            returned_claims: List<ClaimBinding>,
            cleanup_actions: List<CleanupAction>,
        },
        15 => Conditional { condition: Id, when_true: Successor, when_false: Successor },
        16 => StructuralCase { source: Id, path: Path, cases: List<CaseSuccessor> },
        4 => Crash {
            edge: Id,
            cause: super::super::super::contract_wire::Cause,
            site_guard: List<CrashPredicate>,
            frontier_lower_bound: Ids,
        },
        21 => PrivilegeExit {
            edge: Id,
            machine_control: Id,
            interrupt_control: Id,
            kind: PrivilegeExitField,
            operands: Ids,
            restored_registers: Optional<Argument>,
        },
    }
    CompletionKind: ExternalCompletionKind, "ExternalCompletionKind" { 1 => ProcessExit }
}

pub(crate) fn encode_terminator(
    writer: &mut Writer,
    terminator: &Terminator,
) -> Result<(), CodecError> {
    TerminatorRow::write(writer, terminator)
}

pub(crate) fn decode_terminator(reader: &mut Reader<'_>) -> Result<Terminator, CodecError> {
    TerminatorRow::read(reader)
}
