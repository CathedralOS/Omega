//! Compact successors in the published block table. The digest still
//! uses the full terminator record, including all five list counts.
use super::id_widths::{BodyColumns, Family, Inputs, Places, Widths};
use super::{CodecError, Field, List, Reader, TerminatorField, Writer};
use crate::wire_fields::{ClaimBinding, CleanupAction, ScalarTerms};
use semantic_vocabulary::{BlockId, EdgeId, ProofTerm, ScalarTerm, ValueId};
use terminal_psi::{
    SlabItem, StructuralArgument, SuccessorEdge, TerminalAffineCleanupAction, Terminator, ThinList,
};

struct Payload<'row> {
    arguments: &'row ThinList<ValueId>,
    scalars: &'row ThinList<ScalarTerm>,
    proofs: &'row ThinList<ProofTerm>,
    structural: &'row ThinList<StructuralArgument>,
    cleanup: &'row ThinList<TerminalAffineCleanupAction>,
}

fn write_edge(
    writer: &mut Writer,
    edge: EdgeId,
    target: BlockId,
    widths: Widths,
    row: Payload<'_>,
) -> Result<(), CodecError> {
    widths.put(writer, Family::Edge, edge.get());
    widths.put(writer, Family::Block, target.get());
    let mask = u8::from(!row.arguments.is_empty())
        | u8::from(!row.scalars.is_empty()) << 1
        | u8::from(!row.proofs.is_empty()) << 2
        | u8::from(!row.structural.is_empty()) << 3
        | u8::from(!row.cleanup.is_empty()) << 4;
    writer.u8(mask);
    if mask & 1 != 0 {
        Inputs::write(writer, row.arguments, Some(widths))?;
    }
    if mask & 2 != 0 {
        ScalarTerms::write(writer, row.scalars)?;
    }
    if mask & 4 != 0 {
        super::id_widths::ProofInputs::write(writer, row.proofs, Some(widths))?;
    }
    if mask & 8 != 0 {
        Places::write(writer, row.structural, Some(widths))?;
    }
    if mask & 16 != 0 {
        List::<CleanupAction, 9>::write(writer, row.cleanup)?;
    }
    Ok(())
}

pub(super) fn write(
    writer: &mut Writer,
    terminator: &Terminator,
    widths: Widths,
) -> Result<(), CodecError> {
    match terminator {
        Terminator::Jump {
            edge,
            target,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            cleanup_actions,
        } => {
            writer.u8(14);
            write_edge(
                writer,
                *edge,
                *target,
                widths,
                Payload {
                    arguments,
                    scalars: erased_arguments,
                    proofs: erased_proof_arguments,
                    structural: structural_arguments,
                    cleanup: cleanup_actions,
                },
            )
        }
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            writer.u8(15);
            widths.put(writer, Family::Value, condition.get());
            for successor in [when_true, when_false] {
                write_edge(
                    writer,
                    successor.edge,
                    successor.target,
                    widths,
                    Payload {
                        arguments: &successor.arguments,
                        scalars: &successor.erased_arguments,
                        proofs: &successor.erased_proof_arguments,
                        structural: &successor.structural_arguments,
                        cleanup: &successor.cleanup_actions,
                    },
                )?;
            }
            Ok(())
        }
        Terminator::Return {
            edge,
            value,
            cleanup_actions,
        } => {
            writer.u8(2);
            widths.put(writer, Family::Edge, edge.get());
            widths.put(writer, Family::Value, value.get());
            List::<CleanupAction, 9>::write(writer, cleanup_actions)
        }
        Terminator::ReturnUnit {
            edge,
            cleanup_actions,
        } => {
            writer.u8(13);
            widths.put(writer, Family::Edge, edge.get());
            List::<CleanupAction, 9>::write(writer, cleanup_actions)
        }
        Terminator::ReturnStructural {
            edge,
            source,
            returned_claims,
            cleanup_actions,
        } => {
            writer.u8(18);
            widths.put(writer, Family::Edge, edge.get());
            widths.put(writer, Family::Place, source.get());
            List::<ClaimBinding, 12>::write(writer, returned_claims)?;
            List::<CleanupAction, 9>::write(writer, cleanup_actions)
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => TerminatorField::write(writer, terminator),
    }
}

fn read_list<Row, Codec: Field<ThinList<Row>>>(
    reader: &mut Reader<'_>,
    present: bool,
) -> Result<ThinList<Row>, CodecError> {
    if !present {
        return Ok(ThinList::new());
    }
    let values = Codec::read(reader)?;
    if values.is_empty() {
        return Err(CodecError::NonCanonicalEncoding);
    }
    Ok(values)
}

fn read_edge(
    reader: &mut Reader<'_>,
    columns: &mut BodyColumns,
) -> Result<SuccessorEdge, CodecError> {
    let edge = EdgeId::new(
        columns
            .widths
            .read(reader, &mut columns.observed, Family::Edge)?,
    )
    .ok_or(CodecError::ZeroIdentity("edge"))?;
    let target = BlockId::new(
        columns
            .widths
            .read(reader, &mut columns.observed, Family::Block)?,
    )
    .ok_or(CodecError::ZeroIdentity("target"))?;
    let mask = reader.u8()?;
    if mask > 31 {
        return Err(CodecError::InvalidTag("SuccessorFlags", mask));
    }
    Ok(SuccessorEdge {
        edge,
        target,
        arguments: if mask & 1 == 0 {
            ThinList::new()
        } else {
            let values: ThinList<ValueId> = Inputs::read(reader, Some(columns))?;
            if values.is_empty() {
                return Err(CodecError::NonCanonicalEncoding);
            }
            values
        },
        erased_arguments: read_list::<_, ScalarTerms>(reader, mask & 2 != 0)?,
        erased_proof_arguments: if mask & 4 == 0 {
            ThinList::new()
        } else {
            let terms: ThinList<ProofTerm> =
                super::id_widths::ProofInputs::read(reader, Some(columns))?;
            if terms.is_empty() {
                return Err(CodecError::NonCanonicalEncoding);
            }
            terms
        },
        structural_arguments: if mask & 8 == 0 {
            ThinList::new()
        } else {
            let values: ThinList<StructuralArgument> = Places::read(reader, Some(columns))?;
            if values.is_empty() {
                return Err(CodecError::NonCanonicalEncoding);
            }
            values
        },
        cleanup_actions: read_list::<_, List<CleanupAction, 9>>(reader, mask & 16 != 0)?,
    })
}

pub(super) fn read(
    reader: &mut Reader<'_>,
    columns: &mut BodyColumns,
) -> Result<Terminator, CodecError> {
    match reader.peek_chunk::<1>().copied() {
        Some([tag @ (2 | 13 | 18)]) => {
            reader.skip(1);
            let edge = EdgeId::new(columns.widths.read(
                reader,
                &mut columns.observed,
                Family::Edge,
            )?)
            .ok_or(CodecError::ZeroIdentity("edge"))?;
            Ok(match tag {
                2 => Terminator::Return {
                    edge,
                    value: columns.value(reader)?,
                    cleanup_actions: List::<CleanupAction, 9>::read(reader)?,
                },
                13 => Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: List::<CleanupAction, 9>::read(reader)?,
                },
                18 => Terminator::ReturnStructural {
                    edge,
                    source: semantic_vocabulary::PlaceId::new(columns.widths.read(
                        reader,
                        &mut columns.observed,
                        Family::Place,
                    )?)
                    .ok_or(CodecError::ZeroIdentity("PlaceId"))?,
                    returned_claims: List::<ClaimBinding, 12>::read(reader)?,
                    cleanup_actions: List::<CleanupAction, 9>::read(reader)?,
                },
                _ => return Err(CodecError::InvalidTag("Terminator", tag)),
            })
        }
        Some([14]) => {
            reader.skip(1);
            let SuccessorEdge {
                edge,
                target,
                arguments,
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                cleanup_actions,
            } = read_edge(reader, columns)?;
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
        Some([15]) => {
            reader.skip(1);
            let condition = ValueId::new(columns.widths.read(
                reader,
                &mut columns.observed,
                Family::Value,
            )?)
            .ok_or(CodecError::ZeroIdentity("condition"))?;
            Ok(Terminator::Conditional {
                condition,
                when_true: SlabItem::new(read_edge(reader, columns)?),
                when_false: SlabItem::new(read_edge(reader, columns)?),
            })
        }
        _ => TerminatorField::read(reader),
    }
}

#[test]
fn successor_masks_are_canonical() {
    for bytes in [
        &[14u8, 1, 2, 0][..],
        &[15, 1, 1, 2, 1, 1, 0, 0, 0, 3, 2, 3, 0],
    ] {
        let mut reader = Reader::new(bytes);
        let value = read(&mut reader, &mut Default::default()).unwrap();
        assert_eq!(reader.remaining(), 0);
        let mut writer = Writer::default();
        write(&mut writer, &value, Widths::default()).unwrap();
        assert_eq!(writer.as_bytes(), bytes);
    }
    for mask in [1, 2, 4, 8, 16, 32] {
        assert!(
            read(
                &mut Reader::new(&[14, 1, 2, mask, 0, 0, 0, 0]),
                &mut Default::default()
            )
            .is_err()
        );
    }
    assert!(
        read(
            &mut Reader::new(&[15, 1, 1, 2, 0, 2, 0, 0]),
            &mut Default::default()
        )
        .is_err()
    );
}
