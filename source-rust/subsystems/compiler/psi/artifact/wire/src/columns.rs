//! Flat table order and the shared traversal for machine and block rows.
use crate::{CodecError, Reader};
pub(crate) const IDENTITIES: usize = 0;
pub(crate) const DECLARATIONS: usize = 1;
pub(crate) const PROOFS: usize = 2;
pub(crate) const MACHINES: usize = 3;
pub(crate) const BLOCKS: usize = 4;
pub(crate) const OPERATIONS: usize = 5;
pub(crate) type Tables<T> = [T; 6];

/// Same roster and bounded decode as a wire List, with a borrowed range on write.
pub(crate) struct RangeField<Element>(std::marker::PhantomData<Element>);

impl<Row, Element: crate::wire_fields::Field<Row>>
    crate::wire_fields::Field<terminal_psi::SlabRange<Row>> for RangeField<Element>
{
    fn write(
        writer: &mut crate::Writer,
        rows: &terminal_psi::SlabRange<Row>,
    ) -> Result<(), CodecError> {
        writer.len("wire roster", rows.len())?;
        for row in rows {
            Element::write(writer, row)?;
        }
        Ok(())
    }

    fn read(reader: &mut Reader<'_>) -> Result<terminal_psi::SlabRange<Row>, CodecError> {
        <crate::wire_fields::List<Element> as crate::wire_fields::Field<Vec<Row>>>::read(reader)
            .map(Into::into)
    }
}

// The digest uses the original interleaved record. Publication stores only
// the child count in the parent and advances the next table in row order.
macro_rules! split_record {
    ($marker:ident: $model:ident, $table:ident, $next:ident,
     $write:ident, $read:ident, $write_child:path, $read_child:path,
     { $($before:ident: $first:ty,)* }
     $children:ident: $list:ty,
     { $($after:ident: $last:ty,)* }) => {
        wire_record! { $marker: $model {
            $($before: $first,)* $children: $list, $($after: $last,)*
        }}
        pub(crate) fn $write(
            tables: &mut crate::columns::Tables<Writer>,
            value: &$model,
        ) -> Result<(), CodecError> {
            let $model { $($before,)* $children, $($after,)* } = value;
            let writer = &mut tables[crate::columns::$table];
            $(<$first as Field<_>>::write(writer, $before)?;)*
            writer.len(stringify!($children), $children.len())?;
            $(<$last as Field<_>>::write(writer, $after)?;)*
            let mut projections = crate::block_wire::id_widths::Widths::for_blocks($children).start(&mut tables[crate::columns::$next]);
            for child in $children {
                $write_child(tables, child, &mut projections)?;
            }
            Ok(())
        }

        pub(crate) fn $read(
            tables: &mut crate::columns::Tables<Reader<'_>>,
        ) -> Result<$model, CodecError> {
            let reader = &mut tables[crate::columns::$table];
            $(let $before = <$first as Field<_>>::read(reader)?;)*
            let count = reader.count()? as usize;
            $(let $after = <$last as Field<_>>::read(reader)?;)*
            let mut projections = crate::block_wire::id_widths::BodyColumns::open(&mut tables[crate::columns::$next])?;
            let $children = crate::columns::rows(tables, crate::columns::$next, count, |tables| $read_child(tables, &mut projections))?.into();
            projections.finish()?;
            Ok($model { $($before,)* $children, $($after,)* })
        }
    };
}
pub(crate) use split_record;

pub(crate) fn rows<T>(
    tables: &mut Tables<Reader<'_>>,
    table: usize,
    count: usize,
    mut read: impl FnMut(&mut Tables<Reader<'_>>) -> Result<T, CodecError>,
) -> Result<Vec<T>, CodecError> {
    if count > tables[table].remaining() {
        return Err(CodecError::UnexpectedEnd);
    }
    let mut values = Vec::with_capacity(count);
    for _ in 0..count {
        values.push(read(tables)?);
    }
    Ok(values)
}

#[cfg(test)]
fn unpack_module(bytes: &[u8]) -> Tables<Vec<u8>> {
    let mut reader = Reader::new(&bytes[12..]);
    let mut account = crate::LoadAccount::open(Default::default(), bytes.len()).unwrap();
    std::array::from_fn(|_| {
        crate::packed::read(&mut reader, &mut account)
            .unwrap()
            .to_vec()
    })
}

#[cfg(test)]
pub(crate) fn unpack(bytes: &[u8], index: usize) -> Vec<u8> {
    std::mem::take(&mut unpack_module(bytes)[index])
}

#[cfg(test)]
pub(crate) fn replace_table(bytes: &[u8], index: usize, mutate: impl FnOnce(&mut [u8])) -> Vec<u8> {
    let mut tables = unpack_module(bytes);
    mutate(&mut tables[index]);
    let mut writer = crate::Writer::with_bytes(bytes[..12].to_vec());
    for table in tables {
        crate::packed::write(&mut writer, &table).unwrap();
    }
    writer.finish()
}
