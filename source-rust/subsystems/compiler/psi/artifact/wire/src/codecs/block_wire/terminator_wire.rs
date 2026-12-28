// Wire codecs for basic-block terminators, structural-case successor edges, and external completions.

use super::super::super::CodecError;
use super::super::super::contract_wire::{CrashPredicate, Successor};
use super::super::super::wire::{Reader, Writer};
use super::super::super::wire_fields::{
    Argument, Arguments, ClaimBinding, ClaimTransfers, CleanupAction, CrashRoutes, Field, Id, Ids,
    List, Optional, Path, PrivilegeExit as PrivilegeExitField, ProofTerms, ScalarTerms, U32,
    wire_enum,
};
use terminal_psi::{ExternalCompletionKind, StructuralCaseSuccessorEdge, Terminator};

struct CaseSuccessor;
impl Field<StructuralCaseSuccessorEdge> for CaseSuccessor {
    #[inline]
    fn write(writer: &mut Writer, value: &StructuralCaseSuccessorEdge) -> Result<(), CodecError> {
        Id::write(writer, &value.edge)?;
        Id::write(writer, &value.target)?;
        Id::write(writer, &value.case)?;
        Ids::write(writer, &value.payload_fields)?;
        Arguments::write(writer, &value.structural_arguments)?;
        List::<CleanupAction>::write(writer, &value.cleanup_actions)
    }

    #[inline]
    fn read(reader: &mut Reader<'_>) -> Result<StructuralCaseSuccessorEdge, CodecError> {
        let edge = Id::read(reader)?;
        let target = Id::read(reader)?;
        let case = Id::read(reader)?;
        let (payload_fields, structural_arguments, cleanup_actions) =
            if reader.consume_zeros::<12>() {
                (Vec::new(), Vec::new(), terminal_psi::ThinList::new())
            } else {
                (
                    Ids::read(reader)?,
                    Arguments::read(reader)?,
                    List::<CleanupAction, 9>::read(reader)?,
                )
            };
        Ok(StructuralCaseSuccessorEdge {
            edge,
            target,
            case,
            payload_fields,
            structural_arguments,
            cleanup_actions,
        })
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
            cleanup_actions: List<CleanupAction, 9>,
        },
        2 => Return { edge: Id, value: Id, cleanup_actions: List<CleanupAction, 9> },
        13 => ReturnUnit { edge: Id, cleanup_actions: List<CleanupAction, 9> },
        18 => ReturnStructural {
            edge: Id,
            source: Id,
            returned_claims: List<ClaimBinding, 12>,
            cleanup_actions: List<CleanupAction, 9>,
        },
        15 => Conditional { condition: Id, when_true: Successor, when_false: Successor },
        16 => StructuralCase { source: Id, path: Path, cases: List<CaseSuccessor, 36> },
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
    match reader.peek_chunk::<1>().copied() {
        Some([14]) => {
            reader.skip(1);
            let edge = Id::read(reader)?;
            let target = Id::read(reader)?;
            let (
                arguments,
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                cleanup_actions,
            ) = if reader.consume_zeros::<20>() {
                (
                    terminal_psi::ThinList::new(),
                    terminal_psi::ThinList::new(),
                    terminal_psi::ThinList::new(),
                    terminal_psi::ThinList::new(),
                    terminal_psi::ThinList::new(),
                )
            } else {
                let arguments = Ids::read(reader)?;
                if reader.consume_zeros::<16>() {
                    (
                        arguments,
                        terminal_psi::ThinList::new(),
                        terminal_psi::ThinList::new(),
                        terminal_psi::ThinList::new(),
                        terminal_psi::ThinList::new(),
                    )
                } else {
                    let erased_arguments = ScalarTerms::read(reader)?;
                    let erased_proof_arguments = ProofTerms::read(reader)?;
                    if reader.consume_zeros::<8>() {
                        (
                            arguments,
                            erased_arguments,
                            erased_proof_arguments,
                            terminal_psi::ThinList::new(),
                            terminal_psi::ThinList::new(),
                        )
                    } else {
                        let structural_arguments = Arguments::read(reader)?;
                        let cleanup_actions = if reader.consume_zeros::<4>() {
                            terminal_psi::ThinList::new()
                        } else {
                            List::<CleanupAction, 9>::read(reader)?
                        };
                        (
                            arguments,
                            erased_arguments,
                            erased_proof_arguments,
                            structural_arguments,
                            cleanup_actions,
                        )
                    }
                }
            };
            Ok(Terminator::Jump {
                edge,
                target,
                arguments,
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                cleanup_actions,
            })
        }
        Some([2]) => {
            reader.skip(1);
            let edge = Id::read(reader)?;
            let value = Id::read(reader)?;
            let cleanup_actions = if reader.consume_zeros::<4>() {
                terminal_psi::ThinList::new()
            } else {
                List::<CleanupAction, 9>::read(reader)?
            };
            Ok(Terminator::Return {
                edge,
                value,
                cleanup_actions,
            })
        }
        Some([13]) => {
            reader.skip(1);
            let edge = Id::read(reader)?;
            let cleanup_actions = if reader.consume_zeros::<4>() {
                terminal_psi::ThinList::new()
            } else {
                List::<CleanupAction, 9>::read(reader)?
            };
            Ok(Terminator::ReturnUnit {
                edge,
                cleanup_actions,
            })
        }
        Some([18]) => {
            reader.skip(1);
            let edge = Id::read(reader)?;
            let source = Id::read(reader)?;
            let (returned_claims, cleanup_actions) = if reader.consume_zeros::<8>() {
                (Vec::new(), terminal_psi::ThinList::new())
            } else {
                let returned_claims = List::<ClaimBinding, 12>::read(reader)?;
                let cleanup_actions = if reader.consume_zeros::<4>() {
                    terminal_psi::ThinList::new()
                } else {
                    List::<CleanupAction, 9>::read(reader)?
                };
                (returned_claims, cleanup_actions)
            };
            Ok(Terminator::ReturnStructural {
                edge,
                source,
                returned_claims,
                cleanup_actions,
            })
        }
        Some([15]) => {
            reader.skip(1);
            let condition = Id::read(reader)?;
            let when_true = Successor::read(reader)?;
            let when_false = Successor::read(reader)?;
            Ok(Terminator::Conditional {
                condition,
                when_true,
                when_false,
            })
        }
        Some([16]) => {
            reader.skip(1);
            let source = Id::read(reader)?;
            let path = <Path>::read(reader)?;
            let cases = List::<CaseSuccessor, 36>::read(reader)?;
            Ok(Terminator::StructuralCase {
                source,
                path,
                cases,
            })
        }
        Some([4]) => {
            reader.skip(1);
            let edge = Id::read(reader)?;
            let cause = super::super::super::contract_wire::Cause::read(reader)?;
            let (site_guard, frontier_lower_bound) = if reader.consume_zeros::<8>() {
                (Vec::new(), Vec::new())
            } else {
                (List::<CrashPredicate>::read(reader)?, Ids::read(reader)?)
            };
            Ok(Terminator::Crash {
                edge,
                cause,
                site_guard,
                frontier_lower_bound,
            })
        }
        _ => TerminatorRow::read(reader),
    }
}
