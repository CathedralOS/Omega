//! Body columns are unframed slices of the PSITERM block and operation
//! tables. The enclosing machine supplies the block count. Packing,
//! module headers and semantic admission stay with the module codec.
use super::{
    AssemblyExit, CodecError, Field, Id, List, Optional, Reader, StructuralParameter, Tables,
    TerminatorField, ValueDeclarationField, Writer, decode_proof_formals, encode_proof_formals,
    read_operation_fields, write_operation_fields,
};
use crate::columns::{BLOCKS, OPERATIONS};
use terminal_psi::machines::body_slab::{BlockFields, MachineBodySlab};

fn write_list<Row, Element: Field<Row>>(
    writer: &mut Writer,
    rows: &[Row],
) -> Result<(), CodecError> {
    writer.len("wire roster", rows.len())?;
    for row in rows {
        Element::write(writer, row)?;
    }
    Ok(())
}

impl crate::EncodedPsiTables<'_> {
    /// Encode one machine's block and operation columns in publication order.
    pub fn encode_body_slab(slab: &MachineBodySlab) -> Result<(Vec<u8>, Vec<u8>), CodecError> {
        let mut tables: Tables<Writer> = Default::default();
        for (slot, row) in slab.blocks().iter().enumerate() {
            let fields = slab.block_fields(slot);
            let writer = &mut tables[BLOCKS];
            Id::write(writer, &fields.id)?;
            write_list::<_, ValueDeclarationField>(writer, fields.parameters)?;
            write_list::<_, ValueDeclarationField>(writer, fields.erased_scalar_formals)?;
            encode_proof_formals(writer, fields.erased_proof_formals)?;
            write_list::<_, StructuralParameter>(writer, fields.structural_parameters)?;
            let operations = slab.block_ops(slot);
            writer.len("operations", operations.len())?;
            TerminatorField::write(writer, &row.term.decode_terminator(slab))?;
            Optional::<AssemblyExit>::write(writer, &fields.assembly_exit.cloned())?;
            for operation in operations {
                write_operation_fields(
                    &mut tables[OPERATIONS],
                    operation.header(slab),
                    &operation.decode_kind(slab),
                )?;
            }
        }
        let [_, _, _, _, blocks, operations] = tables;
        Ok((blocks.finish(), operations.finish()))
    }

    /// Read exactly one pair of body columns. Reject partial or surplus rows.
    pub fn decode_body_slab(
        count: usize,
        blocks: &[u8],
        operations: &[u8],
    ) -> Result<MachineBodySlab, CodecError> {
        let mut reader = Reader::new(blocks);
        let mut tables: Tables<Reader<'_>> = std::array::from_fn(|_| Reader::new(&[]));
        tables[OPERATIONS] = Reader::new(operations);
        let slab = MachineBodySlab::try_from_rows(count, |builder| {
            let id = Id::read(&mut reader)?;
            let parameters: Vec<_> = List::<ValueDeclarationField>::read(&mut reader)?;
            let erased_scalar_formals: Vec<_> = List::<ValueDeclarationField>::read(&mut reader)?;
            let erased_proof_formals = decode_proof_formals(&mut reader)?;
            let structural_parameters: Vec<_> = List::<StructuralParameter>::read(&mut reader)?;
            let length = reader.count()? as usize;
            let terminator = TerminatorField::read(&mut reader)?;
            let assembly_exit: Option<_> = Optional::<AssemblyExit>::read(&mut reader)?;
            if length > tables[OPERATIONS].remaining() {
                return Err(CodecError::UnexpectedEnd);
            }
            builder.push_block(
                BlockFields {
                    id,
                    parameters: &parameters,
                    erased_scalar_formals: &erased_scalar_formals,
                    erased_proof_formals: &erased_proof_formals,
                    structural_parameters: &structural_parameters,
                    assembly_exit: assembly_exit.as_ref(),
                },
                &terminator,
                (0..length).map(|_| read_operation_fields(&mut tables[OPERATIONS])),
            )
        })?;
        if reader.remaining() != 0 || tables[OPERATIONS].remaining() != 0 {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(slab)
    }
}
#[cfg(test)]
#[test]
fn all_body_rows_match_publication_columns() {
    for width in [1, 8, 13, 4096] {
        let scalar = semantic_vocabulary::ScalarType::boolean_storage_type(width).unwrap();
        check_body_columns(scalar);
    }
}

#[cfg(test)]
fn check_body_columns(scalar: semantic_vocabulary::ScalarType) {
    use crate::EncodedPsiTables;
    let blocks = super::fixtures::blocks_with_type(scalar);
    let mut reference: Tables<Writer> = Default::default();
    for block in &blocks {
        super::write_block_row(&mut reference, block).unwrap();
    }
    let slab = MachineBodySlab::from_blocks(&blocks);
    let (headers, operations) = EncodedPsiTables::encode_body_slab(&slab).unwrap();
    assert_eq!(headers, reference[BLOCKS].as_bytes());
    assert_eq!(operations, reference[OPERATIONS].as_bytes());
    let mut check: Tables<Reader<'_>> = std::array::from_fn(|_| Reader::new(&[]));
    check[OPERATIONS] = Reader::new(&operations);
    for operation in blocks.iter().flat_map(|block| block.operations.iter()) {
        let decoded = super::read_operation_row(&mut check)
            .unwrap_or_else(|error| panic!("{operation:?}: {error:?}"));
        assert_eq!(decoded, *operation);
    }
    check[BLOCKS] = Reader::new(&headers);
    check[OPERATIONS] = Reader::new(&operations);
    for block in &blocks {
        let decoded = super::read_block_row(&mut check)
            .unwrap_or_else(|error| panic!("{:?}: {error:?}", block.terminator));
        assert_eq!(decoded, *block);
    }
    let decode = |headers: &[u8], operations: &[u8]| {
        EncodedPsiTables::decode_body_slab(blocks.len(), headers, operations)
    };
    let decoded = decode(&headers, &operations).unwrap();
    assert_eq!(decoded.materialize_blocks(), blocks);
    assert!(decode(&headers[..headers.len() - 1], &operations).is_err());
    assert!(decode(&headers, &operations[..operations.len() - 1]).is_err());
    let mut surplus = operations.clone();
    surplus.push(0);
    assert!(decode(&headers, &surplus).is_err());
    assert_eq!(
        EncodedPsiTables::encode_body_slab(&decoded).unwrap(),
        (headers, operations)
    );
}

#[test]
fn publication_requires_closed_widths_even_when_the_slab_can_hold_binders() {
    let blocks = super::fixtures::blocks();
    let slab = MachineBodySlab::from_blocks(&blocks);
    assert_eq!(slab.materialize_blocks(), blocks);
    let mut reference: Tables<Writer> = Default::default();
    let expected = super::write_block_row(&mut reference, &blocks[0]).unwrap_err();
    assert!(matches!(expected, CodecError::IntegerWidthClosure(_)));
    assert_eq!(
        crate::EncodedPsiTables::encode_body_slab(&slab).unwrap_err(),
        expected
    );
}
