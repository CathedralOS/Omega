//! Body columns are unframed slices of the PSITERM block and operation
//! tables. The enclosing machine supplies the block count. Packing,
//! module headers and semantic admission stay with the module codec.
use super::id_widths::{BodyColumns, Family, Widths};
use super::{
    AssemblyExit, CodecError, Field, List, Optional, Reader, StructuralParameter, Tables, Writer,
    read_operation_fields, write_operation_fields,
};
use crate::columns::{BLOCKS, OPERATIONS};
use crate::packed::{get, put};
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

fn write_parameters(
    writer: &mut Writer,
    parameters: &[terminal_psi::ValueDeclaration],
    widths: Widths,
) -> Result<(), CodecError> {
    writer.len("parameters", parameters.len())?;
    for value in parameters {
        widths.put(writer, Family::Value, value.id.get());
        crate::scalar_wire::encode_scalar_type(writer, value.scalar_type)?;
        widths.put(writer, Family::Qualification, value.qualifications.get());
        psi_declaration_encoding::declarations::results::encode_scalar_secrecy(
            writer,
            value.secrecy,
        );
    }
    Ok(())
}

fn read_parameters(
    reader: &mut Reader<'_>,
    columns: &mut BodyColumns,
) -> Result<Vec<terminal_psi::ValueDeclaration>, CodecError> {
    let count = crate::wire::bounded_count(reader, 4)?;
    (0..count)
        .map(|_| {
            Ok(terminal_psi::ValueDeclaration {
                id: columns.value(reader)?,
                scalar_type: crate::scalar_wire::decode_scalar_type(reader)?,
                qualifications: semantic_vocabulary::ScalarQualificationSetId::new(
                    columns
                        .widths
                        .read(reader, &mut columns.observed, Family::Qualification)?,
                ),
                secrecy: psi_declaration_encoding::declarations::results::decode_scalar_secrecy(
                    reader,
                )?,
            })
        })
        .collect()
}

fn block_fields(block: &terminal_psi::Block) -> BlockFields<'_> {
    BlockFields {
        id: block.id,
        parameters: &block.parameters,
        erased_scalar_formals: &block.erased_scalar_formals,
        erased_proof_formals: &block.erased_proof_formals,
        structural_parameters: &block.structural_parameters,
        assembly_exit: block.assembly_exit.as_ref(),
    }
}

// Keep the explicit interleaved BlockRow for proof digests. Only the
// published BLOCKS column uses this prefix; both body owners write it here.
fn write_header(
    writer: &mut Writer,
    fields: &BlockFields<'_>,
    count: usize,
    terminator: &terminal_psi::Terminator,
    widths: Widths,
) -> Result<(), CodecError> {
    let count = u32::try_from(count).map_err(|_| CodecError::NonCanonicalEncoding)?;
    let lists = u64::from(!fields.parameters.is_empty())
        | (u64::from(!fields.erased_scalar_formals.is_empty()) << 1)
        | (u64::from(!fields.erased_proof_formals.is_empty()) << 2)
        | (u64::from(!fields.structural_parameters.is_empty()) << 3);
    widths.put(writer, Family::Block, fields.id.get());
    put(writer, (u64::from(count) << 4) | lists);
    if !fields.parameters.is_empty() {
        write_parameters(writer, fields.parameters, widths)?;
    }
    if !fields.erased_scalar_formals.is_empty() {
        write_parameters(writer, fields.erased_scalar_formals, widths)?;
    }
    if !fields.erased_proof_formals.is_empty() {
        psi_callable_encoding::contracts::write_proof_formals(
            writer,
            fields.erased_proof_formals,
            widths.proof_type(),
        )?;
    }
    if !fields.structural_parameters.is_empty() {
        write_list::<_, StructuralParameter>(writer, fields.structural_parameters)?;
    }
    super::branch_columns::write(writer, terminator, widths)?;
    Optional::<AssemblyExit>::write(writer, &fields.assembly_exit.cloned())
}

pub(crate) fn write_block_row(
    tables: &mut Tables<Writer>,
    block: &terminal_psi::Block,
    projections: &mut BodyColumns,
) -> Result<(), CodecError> {
    let fields = block_fields(block);
    write_header(
        &mut tables[BLOCKS],
        &fields,
        block.operations.len(),
        &block.terminator,
        projections.widths,
    )?;
    for operation in &block.operations {
        super::write_operation_row(tables, operation, projections)?;
    }
    Ok(())
}

fn read_header(
    reader: &mut Reader<'_>,
    columns: &mut BodyColumns,
) -> Result<(terminal_psi::Block, usize), CodecError> {
    let id = semantic_vocabulary::BlockId::new(columns.widths.read(
        reader,
        &mut columns.observed,
        Family::Block,
    )?)
    .ok_or(CodecError::ZeroIdentity("block"))?;
    let header = get(reader)?;
    let count = u32::try_from(header >> 4).map_err(|_| CodecError::NonCanonicalEncoding)?;
    let parameters = read_present(reader, header & 1 != 0, |reader| {
        read_parameters(reader, columns)
    })?;
    let erased_scalar_formals = read_present(reader, header & 2 != 0, |reader| {
        read_parameters(reader, columns)
    })?;
    let erased_proof_formals = read_present(reader, header & 4 != 0, |reader| {
        psi_callable_encoding::contracts::read_proof_formals(reader, columns.widths.proof_type())
    })?;
    columns.observed.proof_formals(&erased_proof_formals);
    let structural_parameters =
        read_present(reader, header & 8 != 0, List::<StructuralParameter>::read)?;
    let terminator = super::branch_columns::read(reader, columns)?;
    let assembly_exit = Optional::<AssemblyExit>::read(reader)?;
    Ok((
        terminal_psi::Block {
            id,
            parameters: parameters.into(),
            erased_scalar_formals: erased_scalar_formals.into(),
            erased_proof_formals: erased_proof_formals.into(),
            structural_parameters: structural_parameters.into(),
            operations: Default::default(),
            terminator,
            assembly_exit,
        },
        count as usize,
    ))
}

fn read_present<Row>(
    reader: &mut Reader<'_>,
    present: bool,
    read: impl FnOnce(&mut Reader<'_>) -> Result<Vec<Row>, CodecError>,
) -> Result<Vec<Row>, CodecError> {
    if !present {
        return Ok(Vec::new());
    }
    let rows = read(reader)?;
    if rows.is_empty() {
        return Err(CodecError::NonCanonicalEncoding);
    }
    Ok(rows)
}

pub(crate) fn read_block_row(
    tables: &mut Tables<Reader<'_>>,
    projections: &mut BodyColumns,
) -> Result<terminal_psi::Block, CodecError> {
    let (mut block, count) = read_header(&mut tables[BLOCKS], projections)?;
    block.operations = crate::columns::rows(tables, OPERATIONS, count, |tables| {
        super::read_operation_row(tables, projections)
    })?
    .into();
    Ok(block)
}

/// Append one machine's rows to the block and operation tables.
pub(crate) fn write_body_rows(
    tables: &mut Tables<Writer>,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> Result<(), CodecError> {
    let mut widths = Widths::default();
    for (position, row) in slab.blocks(span).iter().enumerate() {
        let fields = slab.block_fields(span, position);
        widths.parameters(fields.parameters);
        widths.parameters(fields.erased_scalar_formals);
        widths.proof_formals(fields.erased_proof_formals);
        widths.block(
            fields.id.get(),
            &slab.terminator(row).decode_terminator(slab),
        );
        for operation in slab.block_ops(row) {
            widths.operation(operation.header(slab));
            super::observe_inputs(&mut widths, &operation.decode_kind(slab));
        }
    }
    let mut projections = widths.start(&mut tables[BLOCKS]);
    for (position, row) in slab.blocks(span).iter().enumerate() {
        let fields = slab.block_fields(span, position);
        let writer = &mut tables[BLOCKS];
        let operations = slab.block_ops(row);
        write_header(
            writer,
            &fields,
            operations.len(),
            &slab.terminator(row).decode_terminator(slab),
            widths,
        )?;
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
    let mut projections = BodyColumns::open(&mut tables[BLOCKS])?;
    for _ in 0..count {
        let reader = &mut tables[BLOCKS];
        let (block, length) = read_header(reader, &mut projections)?;
        let operations = &mut tables[OPERATIONS];
        if length > operations.remaining() {
            return Err(CodecError::UnexpectedEnd);
        }
        for _ in 0..length {
            let (header, kind) = read_operation_fields(operations, &mut projections)?;
            builder.push_operation(header, &kind);
        }
        let term = builder.terminator_row(&block.terminator);
        builder.finish_block(block_fields(&block), term);
    }
    projections.finish()?;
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
    let mut projections = Widths::for_blocks(blocks).start(&mut reference[BLOCKS]);
    for block in blocks {
        super::write_block_row(&mut reference, block, &mut projections).unwrap();
    }
    let (headers, operations) = EncodedPsiTables::encode_body_slab(slab, span).unwrap();
    assert_eq!(headers, reference[BLOCKS].as_bytes());
    assert_eq!(operations, reference[OPERATIONS].as_bytes());
    let mut check: Tables<Reader<'_>> = std::array::from_fn(|_| Reader::new(&[]));
    check[OPERATIONS] = Reader::new(&operations);
    let mut projections = BodyColumns::open(&mut Reader::new(&headers)).unwrap();
    for operation in blocks.iter().flat_map(|block| block.operations.iter()) {
        let decoded = super::read_operation_row(&mut check, &mut projections)
            .unwrap_or_else(|error| panic!("{operation:?}: {error:?}"));
        assert_eq!(decoded, *operation);
    }
    check[BLOCKS] = Reader::new(&headers);
    check[OPERATIONS] = Reader::new(&operations);
    let mut projections = BodyColumns::open(&mut check[BLOCKS]).unwrap();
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

#[test]
fn canonical_block_header() {
    use semantic_vocabulary::{BlockId, EdgeId};
    use terminal_psi::{Block, Terminator};
    let block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Default::default(),
        },
    );
    let mut writer = Writer::default();
    write_header(
        &mut writer,
        &block_fields(&block),
        2,
        &block.terminator,
        Widths::default(),
    )
    .unwrap();
    let bytes = writer.as_bytes();
    assert_eq!(bytes, &[1, 32, 13, 1, 0, 0, 0, 0, 0]);
    let (decoded, count) = read_header(&mut Reader::new(bytes), &mut Default::default()).unwrap();
    assert_eq!(count, 2);
    assert_eq!(decoded, block);
    for bit in [1, 2, 4, 8] {
        let empty = [&[1, 32 | bit, 0, 0, 0, 0][..], &bytes[2..]].concat();
        assert!(matches!(
            read_header(&mut Reader::new(&empty), &mut Default::default()),
            Err(CodecError::NonCanonicalEncoding)
        ));
    }
    let overflow = [&[1, 128, 128, 128, 128, 128, 2][..], &bytes[2..]].concat();
    assert!(matches!(
        read_header(&mut Reader::new(&overflow), &mut Default::default()),
        Err(CodecError::NonCanonicalEncoding)
    ));
}

// Shared with the Omega machine column test. A single parameter determines
// the value width, while a proof formal determines a different type width.
#[test]
fn parameter_and_proof_formal_widths() {
    let bytes = [
        16, 0, 8, 1, 5, 1, 0, 0, 0, 0, 1, 5, 8, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 13,
        1, 0, 0, 0, 0, 0,
    ];
    let mut reader = Reader::new(&bytes);
    let mut columns = BodyColumns::open(&mut reader).unwrap();
    let (block, count) = read_header(&mut reader, &mut columns).unwrap();
    assert_eq!(count, 0);
    assert_eq!(reader.remaining(), 0);
    columns.finish().unwrap();
    assert_eq!(block.parameters[0].id.get(), 256);
    assert_eq!(block.erased_proof_formals[0].type_identity.0, 65536);
    let mut writer = Writer::default();
    let widths = Widths::for_blocks(std::slice::from_ref(&block));
    widths.start(&mut writer);
    write_header(
        &mut writer,
        &block_fields(&block),
        count,
        &block.terminator,
        widths,
    )
    .unwrap();
    assert_eq!(writer.as_bytes(), bytes);
}
