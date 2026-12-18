// We represent canonical sets of physical terminal-authority classes
// (`TerminalAuthorityDisposition`) and the portable filesystem facet projection
// (`PortableFilesystemAuthorityFacet`). Each disposition stores both a `u16`
// bitmask for O(1) subset and first-missing-class queries and a strictly
// ascending `Vec<TerminalAuthorityClass>` for slice inspection and wire encoding.

// Round-trip wire-order and bitmask tests live in `tests.rs`.

use crate::TerminalAuthorityClass;
use record_storage::{Record, RecordError, RecordReader, RecordWriter};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortableFilesystemAuthorityFacet {
    ContentRead,
    ContentWrite,
    MetadataQuery,
    DirectoryEnumeration,
    NamespaceMutation,
    MetadataMutation,
}

impl PortableFilesystemAuthorityFacet {
    pub const ALL: [Self; 6] = [
        Self::ContentRead,
        Self::ContentWrite,
        Self::MetadataQuery,
        Self::DirectoryEnumeration,
        Self::NamespaceMutation,
        Self::MetadataMutation,
    ];

    pub const fn terminal_authority_class(self) -> TerminalAuthorityClass {
        match self {
            Self::ContentRead => TerminalAuthorityClass::FilesystemContentRead,
            Self::ContentWrite => TerminalAuthorityClass::FilesystemContentWrite,
            Self::MetadataQuery => TerminalAuthorityClass::FilesystemMetadataQuery,
            Self::DirectoryEnumeration => TerminalAuthorityClass::DirectoryEnumeration,
            Self::NamespaceMutation => TerminalAuthorityClass::FilesystemNamespaceMutation,
            Self::MetadataMutation => TerminalAuthorityClass::FilesystemMetadataMutation,
        }
    }
}

impl From<PortableFilesystemAuthorityFacet> for TerminalAuthorityClass {
    fn from(facet: PortableFilesystemAuthorityFacet) -> Self {
        facet.terminal_authority_class()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAuthorityDisposition {
    mask: u16, // @Volatile: bit `class.canonical_tag()` is set iff `class` is in `classes`; assumes <= 16 authority classes.
    classes: Vec<TerminalAuthorityClass>, // Strictly ascending, deduplicated mirror of `mask`; encoded directly on the wire.
}

impl Record for TerminalAuthorityDisposition {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| self.classes.write(output))
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let classes = Vec::<TerminalAuthorityClass>::read(input)?;
            // Re-validate strict canonical order on decode so unsorted or duplicate
            // wire payloads cannot construct a non-canonical disposition.
            Self::try_from_canonical_classes(classes)
                .map_err(|_| input.error("authority classes are not strictly ordered"))
        })
    }
}

impl TerminalAuthorityDisposition {
    pub fn try_from_canonical_classes(
        classes: Vec<TerminalAuthorityClass>,
    ) -> Result<Self, Vec<TerminalAuthorityClass>> {
        let mut mask = 0u16;
        let mut previous: Option<TerminalAuthorityClass> = None;
        for &class in &classes {
            if previous.is_some_and(|prev| prev >= class) {
                return Err(classes);
            }
            mask |= 1u16 << class.canonical_tag();
            previous = Some(class);
        }
        Ok(Self { mask, classes })
    }

    pub fn from_classes(classes: impl IntoIterator<Item = TerminalAuthorityClass>) -> Self {
        let mut mask = 0u16;
        for class in classes {
            mask |= 1u16 << class.canonical_tag();
        }
        let mut sorted = Vec::with_capacity(mask.count_ones() as usize);
        let mut remaining = mask;
        while remaining != 0 {
            let tag = remaining.trailing_zeros() as usize;
            sorted.push(TerminalAuthorityClass::ALL[tag]);
            // Clearing the lowest set bit visits tags in ascending canonical order
            // without probing unset bit positions.
            remaining &= remaining - 1;
        }
        Self {
            mask,
            classes: sorted,
        }
    }

    pub fn from_filesystem_facets(
        facets: impl IntoIterator<Item = PortableFilesystemAuthorityFacet>,
    ) -> Self {
        Self::from_classes(facets.into_iter().map(TerminalAuthorityClass::from))
    }

    pub fn classes(&self) -> &[TerminalAuthorityClass] {
        &self.classes
    }

    pub fn contains_all(&self, other: &Self) -> bool {
        (other.mask & !self.mask) == 0
    }

    pub fn first_missing_class(&self, other: &Self) -> Option<TerminalAuthorityClass> {
        let missing = other.mask & !self.mask;
        (missing != 0).then(|| TerminalAuthorityClass::ALL[missing.trailing_zeros() as usize])
    }
}

#[cfg(test)]
mod tests;
