//! Variable-length rows packed into two flat arrays.
//!
//! Row `r` is `items[offsets[r]..offsets[r + 1]]`. `offsets` has one entry more
//! than there are rows, starts at zero, never decreases and ends at
//! `items.len()`. Building takes two passes over the same input: count each
//! row, then scatter the items. Items keep their input order within a row.

/// Why a CSR table could not be built.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CsrError {
    /// More items than a `u32` offset can address.
    TooManyItems,
    /// A row index outside the table.
    RowOutOfRange { row: u32, rows: u32 },
    /// The scatter pass gave a row more items than the count pass did.
    RowOverfilled { row: u32 },
    /// The scatter pass gave a row fewer items than the count pass did.
    RowUnderfilled { row: u32 },
}

impl std::fmt::Display for CsrError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TooManyItems => write!(formatter, "CSR table exceeds u32 item offsets"),
            Self::RowOutOfRange { row, rows } => {
                write!(formatter, "CSR row {row} is outside {rows} rows")
            }
            Self::RowOverfilled { row } => {
                write!(formatter, "CSR row {row} received more items than counted")
            }
            Self::RowUnderfilled { row } => {
                write!(formatter, "CSR row {row} received fewer items than counted")
            }
        }
    }
}

impl std::error::Error for CsrError {}

/// Immutable rows of `T` in two contiguous allocations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CsrTable<T> {
    offsets: Box<[u32]>,
    items: Box<[T]>,
}

impl<T> CsrTable<T> {
    #[inline]
    pub fn row_count(&self) -> usize {
        self.offsets.len() - 1
    }

    /// Every item, row by row.
    #[inline]
    pub fn items(&self) -> &[T] {
        &self.items
    }

    /// Items of `row`. Panics when `row` is outside the table.
    #[inline]
    pub fn row(&self, row: u32) -> &[T] {
        let row = row as usize;
        &self.items[self.offsets[row] as usize..self.offsets[row + 1] as usize]
    }

    #[inline]
    pub fn get(&self, row: u32) -> Option<&[T]> {
        ((row as usize) < self.row_count()).then(|| self.row(row))
    }

    pub fn rows(&self) -> impl ExactSizeIterator<Item = &[T]> + '_ {
        self.offsets
            .windows(2)
            .map(|bounds| &self.items[bounds[0] as usize..bounds[1] as usize])
    }
}

/// Count pass. Call [`count`](Self::count) once per item, then
/// [`start_fill`](Self::start_fill).
#[derive(Debug)]
pub struct CsrBuilder {
    offsets: Vec<u32>, // `offsets[row + 1]` holds the count of `row`.
}

impl CsrBuilder {
    pub fn new(rows: u32) -> Self {
        Self {
            offsets: vec![0; rows as usize + 1],
        }
    }

    #[inline]
    pub fn count(&mut self, row: u32) -> Result<(), CsrError> {
        let rows = (self.offsets.len() - 1) as u32;
        if row >= rows {
            return Err(CsrError::RowOutOfRange { row, rows });
        }
        let slot = &mut self.offsets[row as usize + 1];
        *slot = slot.checked_add(1).ok_or(CsrError::TooManyItems)?;
        Ok(())
    }

    /// Turns the counts into offsets and opens the scatter pass.
    pub fn start_fill<T: Copy + Default>(mut self) -> Result<CsrFill<T>, CsrError> {
        let mut end = 0u32;
        for offset in &mut self.offsets {
            end = end.checked_add(*offset).ok_or(CsrError::TooManyItems)?;
            *offset = end;
        }
        let rows = self.offsets.len() - 1;
        Ok(CsrFill {
            cursors: self.offsets[..rows].to_vec(),
            offsets: self.offsets,
            items: vec![T::default(); end as usize],
        })
    }
}

/// Scatter pass. It must supply exactly the items the count pass announced.
#[derive(Debug)]
pub struct CsrFill<T> {
    cursors: Vec<u32>, // Next write position of each row.
    offsets: Vec<u32>,
    items: Vec<T>,
}

impl<T: Copy + Default> CsrFill<T> {
    #[inline]
    pub fn push(&mut self, row: u32, item: T) -> Result<(), CsrError> {
        let Some(cursor) = self.cursors.get_mut(row as usize) else {
            return Err(CsrError::RowOutOfRange {
                row,
                rows: self.cursors.len() as u32,
            });
        };
        if *cursor == self.offsets[row as usize + 1] {
            return Err(CsrError::RowOverfilled { row });
        }
        self.items[*cursor as usize] = item;
        *cursor += 1;
        Ok(())
    }

    /// Refuses a table with an unwritten slot, which would hold `T::default()`.
    pub fn finish(self) -> Result<CsrTable<T>, CsrError> {
        for (row, &cursor) in self.cursors.iter().enumerate() {
            if cursor != self.offsets[row + 1] {
                return Err(CsrError::RowUnderfilled { row: row as u32 });
            }
        }
        Ok(CsrTable {
            offsets: self.offsets.into_boxed_slice(),
            items: self.items.into_boxed_slice(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{CsrBuilder, CsrError, CsrTable};

    fn build(rows: u32, pairs: &[(u32, u32)]) -> Result<CsrTable<u32>, CsrError> {
        let mut builder = CsrBuilder::new(rows);
        for &(row, _) in pairs {
            builder.count(row)?;
        }
        let mut fill = builder.start_fill()?;
        for &(row, item) in pairs {
            fill.push(row, item)?;
        }
        fill.finish()
    }

    #[test]
    fn scatters_unordered_input_stably_with_empty_rows() {
        let table = build(5, &[(3, 30), (1, 10), (3, 31), (1, 9), (3, 29)]).unwrap();
        assert_eq!(table.row_count(), 5);
        assert_eq!(table.row(1), [10, 9]);
        assert_eq!(table.row(3), [30, 31, 29]);
        assert!([0, 2, 4].iter().all(|&row| table.row(row).is_empty()));
        assert_eq!(table.items(), [10, 9, 30, 31, 29]);
        assert_eq!(table.get(3), Some([30, 31, 29].as_slice()));
        assert_eq!(table.get(5), None);
        assert_eq!(table.rows().map(<[u32]>::len).sum::<usize>(), 5);
    }

    #[test]
    fn agrees_with_nested_vectors() {
        let pairs: Vec<(u32, u32)> = (0..500u32)
            .map(|index| (index.wrapping_mul(7919) % 37, index))
            .collect();
        let mut nested = vec![Vec::new(); 37];
        for &(row, item) in &pairs {
            nested[row as usize].push(item);
        }
        let table = build(37, &pairs).unwrap();
        assert!(table.rows().eq(nested.iter().map(Vec::as_slice)));
    }

    #[test]
    fn empty_tables_have_no_rows_or_items() {
        let table = build(0, &[]).unwrap();
        assert_eq!((table.row_count(), table.items().len()), (0, 0));
        assert_eq!(table.get(0), None);
    }

    #[test]
    fn passes_that_disagree_are_refused() {
        assert_eq!(
            build(2, &[(2, 0)]),
            Err(CsrError::RowOutOfRange { row: 2, rows: 2 })
        );
        let counted = || {
            let mut builder = CsrBuilder::new(2);
            builder.count(1).unwrap();
            builder.start_fill::<u32>().unwrap()
        };
        assert_eq!(counted().finish(), Err(CsrError::RowUnderfilled { row: 1 }));
        let mut fill = counted();
        assert_eq!(fill.push(0, 1), Err(CsrError::RowOverfilled { row: 0 }));
        assert_eq!(
            fill.push(2, 1),
            Err(CsrError::RowOutOfRange { row: 2, rows: 2 })
        );
        fill.push(1, 1).unwrap();
        assert_eq!(fill.push(1, 2), Err(CsrError::RowOverfilled { row: 1 }));
        assert_eq!(fill.finish().unwrap().row(1), [1]);
    }

    #[test]
    fn offsets_that_overflow_u32_are_refused() {
        let mut builder = CsrBuilder::new(2);
        builder.offsets[1] = u32::MAX;
        assert_eq!(builder.count(0), Err(CsrError::TooManyItems));
        builder.count(1).unwrap();
        assert!(matches!(
            builder.start_fill::<u32>(),
            Err(CsrError::TooManyItems)
        ));
    }
}
