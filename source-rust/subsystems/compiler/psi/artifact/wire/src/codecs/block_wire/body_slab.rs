//! Body columns are unframed slices of the PSITERM block and operation
//! tables. The enclosing machine supplies the block count. Packing,
//! module headers and semantic admission stay with the module codec.
use super::{
    AssemblyExit, CodecError, Field, Id, List, Optional, Reader, StructuralParameter, Tables,
    TerminatorField, ValueDeclarationField, Writer, decode_proof_formals, encode_proof_formals,
    read_operation_fields, write_operation_fields,
};
use crate::columns::{BLOCKS, OPERATIONS};
use terminal_psi::machines::body_slab::{
    BlockFields, MachineBodySpan, WaveBodyBuilder, WaveBodySlab,
};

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

/// Append one machine's rows to the block and operation tables.
pub(crate) fn write_body_rows(
    tables: &mut Tables<Writer>,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> Result<(), CodecError> {
    let mut projections = Default::default();
    for (position, row) in slab.blocks(span).iter().enumerate() {
        let fields = slab.block_fields(span, position);
        let writer = &mut tables[BLOCKS];
        Id::write(writer, &fields.id)?;
        write_list::<_, ValueDeclarationField>(writer, fields.parameters)?;
        write_list::<_, ValueDeclarationField>(writer, fields.erased_scalar_formals)?;
        encode_proof_formals(writer, fields.erased_proof_formals)?;
        write_list::<_, StructuralParameter>(writer, fields.structural_parameters)?;
        let operations = slab.block_ops(row);
        writer.len("operations", operations.len())?;
        TerminatorField::write(writer, &slab.terminator(row).decode_terminator(slab))?;
        Optional::<AssemblyExit>::write(writer, &fields.assembly_exit.cloned())?;
        for operation in operations {
            write_operation_fields(
                &mut tables[OPERATIONS],
                operation.header(slab),
                &operation.decode_kind(slab),
                &mut projections,
            )?;
        }
    }
    Ok(())
}

/// Read one machine's rows from the current table positions into the wave.
pub(crate) fn read_body_rows(
    tables: &mut Tables<Reader<'_>>,
    count: usize,
    builder: &mut WaveBodyBuilder,
) -> Result<MachineBodySpan, CodecError> {
    builder.begin_machine();
    let mut projections = Default::default();
    for _ in 0..count {
        let reader = &mut tables[BLOCKS];
        let id = Id::read(reader)?;
        let parameters: Vec<_> = List::<ValueDeclarationField>::read(reader)?;
        let erased_scalar_formals: Vec<_> = List::<ValueDeclarationField>::read(reader)?;
        let erased_proof_formals = decode_proof_formals(reader)?;
        let structural_parameters: Vec<_> = List::<StructuralParameter>::read(reader)?;
        let length = reader.count()? as usize;
        let terminator = TerminatorField::read(reader)?;
        let assembly_exit: Option<_> = Optional::<AssemblyExit>::read(reader)?;
        let operations = &mut tables[OPERATIONS];
        if length > operations.remaining() {
            return Err(CodecError::UnexpectedEnd);
        }
        for _ in 0..length {
            let (header, kind) = read_operation_fields(operations, &mut projections)?;
            builder.push_operation(header, &kind);
        }
        let term = builder.terminator_row(&terminator);
        builder.finish_block(
            BlockFields {
                id,
                parameters: &parameters,
                erased_scalar_formals: &erased_scalar_formals,
                erased_proof_formals: &erased_proof_formals,
                structural_parameters: &structural_parameters,
                assembly_exit: assembly_exit.as_ref(),
            },
            term,
        );
    }
    Ok(builder.finish_machine())
}

impl crate::EncodedPsiTables<'_> {
    pub(crate) fn write_body_rows_to_tables(
        tables: &mut Tables<Writer>,
        slab: &WaveBodySlab,
        span: MachineBodySpan,
    ) -> Result<(), CodecError> {
        write_body_rows(tables, slab, span)
    }

    pub(crate) fn read_body_rows_from_tables(
        tables: &mut Tables<Reader<'_>>,
        count: usize,
        builder: &mut WaveBodyBuilder,
    ) -> Result<MachineBodySpan, CodecError> {
        read_body_rows(tables, count, builder)
    }

    /// Encode one machine's block and operation columns in publication order.
    pub fn encode_body_slab(
        slab: &WaveBodySlab,
        span: MachineBodySpan,
    ) -> Result<(Vec<u8>, Vec<u8>), CodecError> {
        let mut tables: Tables<Writer> = Default::default();
        write_body_rows(&mut tables, slab, span)?;
        let [_, _, _, _, blocks, operations] = tables;
        Ok((blocks.finish(), operations.finish()))
    }

    /// Append one machine from exactly one pair of body columns. Partial and
    /// surplus rows are rejected. The caller discards the builder on error.
    pub fn decode_body_slab(
        builder: &mut WaveBodyBuilder,
        count: usize,
        blocks: &[u8],
        operations: &[u8],
    ) -> Result<MachineBodySpan, CodecError> {
        let mut tables: Tables<Reader<'_>> = std::array::from_fn(|_| Reader::new(&[]));
        tables[BLOCKS] = Reader::new(blocks);
        tables[OPERATIONS] = Reader::new(operations);
        let span = read_body_rows(&mut tables, count, builder)?;
        if tables[BLOCKS].remaining() != 0 || tables[OPERATIONS].remaining() != 0 {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(span)
    }
}
#[cfg(test)]
#[test]
fn all_body_rows_match_publication_columns() {
    let mut bodies = vec![super::cold_fixtures::cold_blocks()];
    for width in [1, 8, 13, 4096] {
        let scalar = semantic_vocabulary::ScalarType::boolean_storage_type(width).unwrap();
        bodies.push(super::fixtures::blocks_with_type(scalar));
    }
    bodies.push(Vec::new());
    bodies.push(super::cold_fixtures::cold_blocks());

    // Pack every body into one wave so all but the first sit at nonzero offsets.
    let mut builder = WaveBodyBuilder::new(5);
    let spans: Vec<_> = bodies
        .iter()
        .map(|blocks| builder.push_blocks(blocks))
        .collect();
    let slab = builder.finish();
    let columns: Vec<_> = spans
        .iter()
        .zip(&bodies)
        .map(|(span, blocks)| check_body_columns(&slab, *span, blocks))
        .collect();

    // Decode every body into a second wave and publish it again.
    let mut builder = WaveBodyBuilder::new(6);
    let decoded: Vec<_> = columns
        .iter()
        .zip(&bodies)
        .map(|((headers, operations), blocks)| {
            crate::EncodedPsiTables::decode_body_slab(
                &mut builder,
                blocks.len(),
                headers,
                operations,
            )
            .unwrap()
        })
        .collect();
    let slab = builder.finish();
    for ((span, blocks), columns) in decoded.iter().zip(&bodies).zip(&columns) {
        assert_eq!(slab.materialize_blocks(*span), *blocks);
        assert_eq!(
            crate::EncodedPsiTables::encode_body_slab(&slab, *span).unwrap(),
            *columns
        );
    }
}

/// Compare the slab codec with the block codec, then try damaged columns.
#[cfg(test)]
fn check_body_columns(
    slab: &WaveBodySlab,
    span: MachineBodySpan,
    blocks: &[terminal_psi::Block],
) -> (Vec<u8>, Vec<u8>) {
    use crate::EncodedPsiTables;
    let mut reference: Tables<Writer> = Default::default();
    let mut projections = Default::default();
    for block in blocks {
        super::write_block_row(&mut reference, block, &mut projections).unwrap();
    }
    let (headers, operations) = EncodedPsiTables::encode_body_slab(slab, span).unwrap();
    assert_eq!(headers, reference[BLOCKS].as_bytes());
    assert_eq!(operations, reference[OPERATIONS].as_bytes());
    let mut check: Tables<Reader<'_>> = std::array::from_fn(|_| Reader::new(&[]));
    check[OPERATIONS] = Reader::new(&operations);
    let mut projections = Default::default();
    for operation in blocks.iter().flat_map(|block| block.operations.iter()) {
        let decoded = super::read_operation_row(&mut check, &mut projections)
            .unwrap_or_else(|error| panic!("{operation:?}: {error:?}"));
        assert_eq!(decoded, *operation);
    }
    check[BLOCKS] = Reader::new(&headers);
    check[OPERATIONS] = Reader::new(&operations);
    let mut projections = Default::default();
    for block in blocks {
        let decoded = super::read_block_row(&mut check, &mut projections)
            .unwrap_or_else(|error| panic!("{:?}: {error:?}", block.terminator));
        assert_eq!(decoded, *block);
    }
    let rejects = |headers: &[u8], operations: &[u8]| {
        let mut builder = WaveBodyBuilder::new(0);
        EncodedPsiTables::decode_body_slab(&mut builder, blocks.len(), headers, operations).is_err()
    };
    if !blocks.is_empty() {
        assert!(rejects(&headers[..headers.len() - 1], &operations));
        assert!(rejects(&headers, &operations[..operations.len() - 1]));
    }
    let surplus = |column: &[u8]| [column, &[0]].concat();
    assert!(rejects(&surplus(&headers), &operations));
    assert!(rejects(&headers, &surplus(&operations)));
    (headers, operations)
}

#[test]
fn publication_requires_closed_widths_even_when_the_slab_can_hold_binders() {
    let blocks = super::fixtures::blocks();
    let mut builder = WaveBodyBuilder::new(0);
    let span = builder.push_blocks(&blocks);
    let slab = builder.finish();
    assert_eq!(slab.materialize_blocks(span), blocks);
    let mut reference: Tables<Writer> = Default::default();
    let expected =
        super::write_block_row(&mut reference, &blocks[0], &mut Default::default()).unwrap_err();
    assert!(matches!(expected, CodecError::IntegerWidthClosure(_)));
    assert_eq!(
        crate::EncodedPsiTables::encode_body_slab(&slab, span).unwrap_err(),
        expected
    );
}
