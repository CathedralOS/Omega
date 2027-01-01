//! Body columns are unframed slices of the PSITERM block and operation
//! tables. The enclosing machine supplies the block count. Packing,
//! module headers and semantic admission stay with the module codec.
use super::id_widths::BodyColumns;
use super::{
    AssemblyExit, CodecError, Field, List, Optional, Reader, StructuralParameter, Tables,
    ValueDeclarationField, Writer, decode_proof_formals, encode_proof_formals,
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
) -> Result<(), CodecError> {
    let count = u32::try_from(count).map_err(|_| CodecError::NonCanonicalEncoding)?;
    let lists = u64::from(!fields.parameters.is_empty())
        | (u64::from(!fields.erased_scalar_formals.is_empty()) << 1)
        | (u64::from(!fields.erased_proof_formals.is_empty()) << 2)
        | (u64::from(!fields.structural_parameters.is_empty()) << 3);
    writer.id(fields.id);
    put(writer, (u64::from(count) << 4) | lists);
    if !fields.parameters.is_empty() {
        write_list::<_, ValueDeclarationField>(writer, fields.parameters)?;
    }
    if !fields.erased_scalar_formals.is_empty() {
        write_list::<_, ValueDeclarationField>(writer, fields.erased_scalar_formals)?;
    }
    if !fields.erased_proof_formals.is_empty() {
        encode_proof_formals(writer, fields.erased_proof_formals)?;
    }
    if !fields.structural_parameters.is_empty() {
        write_list::<_, StructuralParameter>(writer, fields.structural_parameters)?;
    }
    super::branch_columns::write(writer, terminator)?;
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
    )?;
    for operation in &block.operations {
        super::write_operation_row(tables, operation, projections)?;
    }
    Ok(())
}

fn read_header(reader: &mut Reader<'_>) -> Result<(terminal_psi::Block, usize), CodecError> {
    let id = reader.id("block")?;
    let header = get(reader)?;
    let count = u32::try_from(header >> 4).map_err(|_| CodecError::NonCanonicalEncoding)?;
    let parameters = read_present(reader, header & 1 != 0, List::<ValueDeclarationField>::read)?;
    let erased_scalar_formals =
        read_present(reader, header & 2 != 0, List::<ValueDeclarationField>::read)?;
    let erased_proof_formals = read_present(reader, header & 4 != 0, decode_proof_formals)?;
    let structural_parameters =
        read_present(reader, header & 8 != 0, List::<StructuralParameter>::read)?;
    let terminator = super::branch_columns::read(reader)?;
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
    let (mut block, count) = read_header(&mut tables[BLOCKS])?;
    block.operations = crate::columns::rows(tables, OPERATIONS, count, |tables| {
        super::read_operation_row(tables, projections)
    })?
    .into();
    Ok(block)
}

fn write_body_rows_inner(
    tables: &mut Tables<Writer>,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
    projections: &mut BodyColumns,
) -> Result<(), CodecError> {
    for (position, row) in slab.blocks(span).iter().enumerate() {
        let fields = slab.block_fields(span, position);
        let operations = slab.block_ops(row);
        write_header(
            &mut tables[BLOCKS],
            &fields,
            operations.len(),
            &slab.terminator(row).decode_terminator(slab),
        )?;
        for operation in operations {
            write_operation_fields(
                &mut tables[OPERATIONS],
                operation.header(slab),
                &operation.decode_kind(slab),
                projections,
            )?;
        }
    }
    Ok(())
}

/// Append one machine's rows to the block and operation tables.
pub(crate) fn write_body_rows(
    tables: &mut Tables<Writer>,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> Result<(), CodecError> {
    let mut measure: Tables<Writer> = std::array::from_fn(|_| Writer::measuring());
    let mut measure_columns = BodyColumns::default();
    write_body_rows_inner(&mut measure, slab, span, &mut measure_columns)?;
    let [_, _, _, _, blk, ops] = measure;
    let mut widths = blk.finish_measured_widths();
    widths.merge(ops.finish_measured_widths());

    let mut projections = BodyColumns::start_write(tables, widths);
    let result = write_body_rows_inner(tables, slab, span, &mut projections);
    BodyColumns::end_write(tables);
    result
}

/// Read one machine's rows from the current table positions into the wave.
pub(crate) fn read_body_rows(
    tables: &mut Tables<Reader<'_>>,
    count: usize,
    builder: &mut WaveBodyBuilder,
) -> Result<MachineBodySpan, CodecError> {
    builder.begin_machine();
    let mut projections = BodyColumns::open_tables(tables)?;
    for _ in 0..count {
        let (block, length) = read_header(&mut tables[BLOCKS])?;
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
    projections.finish_tables(tables)?;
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
    let widths = BodyColumns::measure_blocks(blocks).unwrap();
    let mut projections = BodyColumns::start_write(&mut reference, widths);
    for block in blocks {
        super::write_block_row(&mut reference, block, &mut projections).unwrap();
    }
    BodyColumns::end_write(&mut reference);
    let (headers, operations) = EncodedPsiTables::encode_body_slab(slab, span).unwrap();
    assert_eq!(headers, reference[BLOCKS].as_bytes());
    assert_eq!(operations, reference[OPERATIONS].as_bytes());
    let mut check: Tables<Reader<'_>> = std::array::from_fn(|_| Reader::new(&[]));
    check[BLOCKS] = Reader::new(&headers);
    check[OPERATIONS] = Reader::new(&operations);
    let mut projections = BodyColumns::open_tables(&mut check).unwrap();
    for operation in blocks.iter().flat_map(|block| block.operations.iter()) {
        let decoded = super::read_operation_row(&mut check, &mut projections)
            .unwrap_or_else(|error| panic!("{operation:?}: {error:?}"));
        assert_eq!(decoded, *operation);
    }
    check[BLOCKS] = Reader::new(&headers);
    check[OPERATIONS] = Reader::new(&operations);
    let mut projections = BodyColumns::open_tables(&mut check).unwrap();
    for block in blocks {
        let decoded = super::read_block_row(&mut check, &mut projections)
            .unwrap_or_else(|error| panic!("{:?}: {error:?}", block.terminator));
        assert_eq!(decoded, *block);
    }
    projections.finish_tables(&mut check).unwrap();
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
    use super::id_widths::Widths;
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
    writer.set_id_widths(Widths::default());
    write_header(&mut writer, &block_fields(&block), 2, &block.terminator).unwrap();
    let bytes = writer.as_bytes();
    assert_eq!(bytes, &[1, 32, 13, 1, 0, 0, 0, 0, 0]);
    let mut reader = Reader::new(bytes);
    reader.set_id_widths(Widths::default());
    let (decoded, count) = read_header(&mut reader).unwrap();
    assert_eq!(count, 2);
    assert_eq!(decoded, block);
    for bit in [1, 2, 4, 8] {
        let empty = [&[1, 32 | bit, 0, 0, 0, 0][..], &bytes[2..]].concat();
        let mut reader = Reader::new(&empty);
        reader.set_id_widths(Widths::default());
        assert!(matches!(
            read_header(&mut reader),
            Err(CodecError::NonCanonicalEncoding)
        ));
    }
    let overflow = [&[1, 128, 128, 128, 128, 128, 2][..], &bytes[2..]].concat();
    let mut reader = Reader::new(&overflow);
    reader.set_id_widths(Widths::default());
    assert!(matches!(
        read_header(&mut reader),
        Err(CodecError::NonCanonicalEncoding)
    ));
}
