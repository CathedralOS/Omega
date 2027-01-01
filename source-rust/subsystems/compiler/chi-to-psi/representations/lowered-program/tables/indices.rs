/// Fixed-width, machine-local row indices. Narrow only after checking
/// every column. Wider numeric identities stay in the construction form.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Indices<const COLUMNS: usize> {
    Narrow(Box<[[u16; COLUMNS]]>),
    Wide(Box<[[u32; COLUMNS]]>),
}

impl<const COLUMNS: usize> Indices<COLUMNS> {
    pub(super) fn new(rows: Vec<[u32; COLUMNS]>) -> Self {
        if rows
            .iter()
            .flatten()
            .all(|&index| u16::try_from(index).is_ok())
        {
            Self::Narrow(
                rows.into_iter()
                    .map(|row| row.map(|index| index as u16))
                    .collect(),
            )
        } else {
            Self::Wide(rows.into_boxed_slice())
        }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            Self::Narrow(rows) => rows.len(),
            Self::Wide(rows) => rows.len(),
        }
    }

    #[inline]
    pub(super) fn get(&self, slot: usize) -> Option<[u32; COLUMNS]> {
        match self {
            Self::Narrow(rows) => Some(rows.get(slot)?.map(u32::from)),
            Self::Wide(rows) => rows.get(slot).copied(),
        }
    }

    pub(super) fn rehome_exact(&mut self) {
        match self {
            Self::Narrow(rows) => {
                *rows = rows.to_vec().into_boxed_slice();
            }
            Self::Wide(rows) => {
                *rows = rows.to_vec().into_boxed_slice();
            }
        }
    }
}
