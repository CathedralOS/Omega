// We expand fixed-array storage layouts into canonical nominal paths and check
// active sum-case overlays for borrowed-storage capture and decode.

use super::{encode, invalid_operands, scalar_extent};
use runtime_abi::{
    NativeBorrowedStorageDiscriminator, NativeBorrowedStorageField, NativeBorrowedStorageLayout,
    NativeStorageRepetition,
};
use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
use terminal_interpreter::{
    TerminalBoundaryStorageValue, TerminalEffectRejection, TerminalStorageContents,
};

#[derive(Clone, Copy)]
pub(super) enum NativeCellKind<'layout> {
    Scalar(&'layout NativeBorrowedStorageField),
    Case(&'layout NativeBorrowedStorageDiscriminator),
}

pub(super) struct NativeCell<'layout> {
    pub path: Vec<Path>, // Canonical nominal path; ancestor discriminators sort before their payload cells.
    pub byte_offset: usize, // Byte offset from the start of the borrowed native storage buffer.
    pub kind: NativeCellKind<'layout>,
}

impl NativeCell<'_> {
    pub fn byte_size(&self) -> Result<usize, TerminalEffectRejection> {
        match self.kind {
            NativeCellKind::Scalar(field) => scalar_extent(field.stored_scalar),
            NativeCellKind::Case(discriminator) => match discriminator.tag_byte_size {
                width @ 1..=8 => Ok(usize::from(width)),
                _ => Err(invalid_operands()),
            },
        }
    }

    pub fn encode(
        &self,
        layout: &NativeBorrowedStorageLayout,
        contents: TerminalStorageContents,
    ) -> Result<Vec<u8>, TerminalEffectRejection> {
        match (self.kind, contents) {
            (
                NativeCellKind::Scalar(field),
                TerminalStorageContents::Scalar {
                    value,
                    stored_scalar,
                },
            ) if stored_scalar == field.stored_scalar
                && value.scalar_type() == field.logical_scalar =>
            {
                Ok(encode(value, stored_scalar)?[..self.byte_size()?].to_vec())
            }
            (NativeCellKind::Case(discriminator), TerminalStorageContents::Case(case)) => {
                let mut matches = layout
                    .discriminator_cases(discriminator)
                    .filter(|mapping| mapping.case == case);
                let (Some(mapping), None) = (matches.next(), matches.next()) else {
                    return Err(invalid_operands());
                };
                encode_discriminator_tag(mapping.native_tag, self.byte_size()?)
            }
            _ => Err(invalid_operands()),
        }
    }
}

pub(super) fn expand(
    layout: &NativeBorrowedStorageLayout,
) -> Result<Vec<NativeCell<'_>>, TerminalEffectRejection> {
    let mut cells = Vec::new();
    for field in layout.fields() {
        expand_coordinates(
            layout.field_path(field).collect(),
            usize::try_from(field.byte_offset).map_err(|_| invalid_operands())?,
            layout.field_repetitions(field),
            &mut |path, byte_offset| {
                cells.push(NativeCell {
                    path,
                    byte_offset,
                    kind: NativeCellKind::Scalar(field),
                });
                Ok(())
            },
        )?;
    }
    for discriminator in layout.discriminators() {
        expand_coordinates(
            layout.discriminator_path(discriminator).collect(),
            usize::try_from(discriminator.byte_offset).map_err(|_| invalid_operands())?,
            layout.discriminator_repetitions(discriminator),
            &mut |path, byte_offset| {
                cells.push(NativeCell {
                    path,
                    byte_offset,
                    kind: NativeCellKind::Case(discriminator),
                });
                Ok(())
            },
        )?;
    }
    Ok(cells)
}

pub(super) fn input_coverage(
    layout: &NativeBorrowedStorageLayout,
    values: &[TerminalBoundaryStorageValue],
    cells: &[NativeCell<'_>],
    byte_count: usize,
) -> Result<Vec<(usize, usize)>, TerminalEffectRejection> {
    for region in layout.opaque_regions() {
        let mut path: Vec<Path> = layout.opaque_region_path(region).collect();
        expand_coordinates_in_place(
            &mut path,
            usize::try_from(region.byte_offset).map_err(|_| invalid_operands())?,
            layout.opaque_region_repetitions(region),
            &mut |path, offset| {
                if offset < byte_count && region.byte_size != 0 && is_active(path, values)? {
                    return Err(TerminalEffectRejection::new(
                        "input accesses unmodeled permission or byte-descriptor storage",
                    ));
                }
                Ok(())
            },
        )?;
    }
    cells
        .iter()
        .map(|cell| {
            Ok((
                cell.byte_offset,
                cell.byte_offset
                    .checked_add(cell.byte_size()?)
                    .ok_or_else(invalid_operands)?,
            ))
        })
        .collect()
}

pub(in crate::execution::host_imports) fn expand_coordinates(
    mut path: Vec<Path>,
    byte_offset: usize,
    dimensions: &[NativeStorageRepetition],
    visit: &mut impl FnMut(Vec<Path>, usize) -> Result<(), TerminalEffectRejection>,
) -> Result<(), TerminalEffectRejection> {
    if dimensions.is_empty() {
        return visit(path, byte_offset);
    }
    expand_coordinates_in_place(&mut path, byte_offset, dimensions, &mut |slice, offset| {
        visit(slice.to_vec(), offset)
    })
}

// We mutate `path` in place across every coordinate and restore the placeholder
// `FixedIndex(0)` on unwind so outer dimensions see the canonical template again.
fn expand_coordinates_in_place(
    path: &mut [Path],
    byte_offset: usize,
    dimensions: &[NativeStorageRepetition],
    visit: &mut impl FnMut(&[Path], usize) -> Result<(), TerminalEffectRejection>,
) -> Result<(), TerminalEffectRejection> {
    let Some((dimension, remaining)) = dimensions.split_first() else {
        return visit(path, byte_offset);
    };
    if dimension.length == 0 {
        return Ok(());
    }
    let Some(Path::FixedIndex(0)) = path.get(dimension.path_position) else {
        return Err(invalid_operands());
    };
    for element_index in 0..dimension.length {
        path[dimension.path_position] = Path::FixedIndex(element_index);
        let displacement = element_index
            .checked_mul(u64::from(dimension.byte_stride))
            .ok_or_else(invalid_operands)?;
        let offset = byte_offset
            .checked_add(usize::try_from(displacement).map_err(|_| invalid_operands())?)
            .ok_or_else(invalid_operands)?;
        expand_coordinates_in_place(path, offset, remaining, visit)?;
    }
    path[dimension.path_position] = Path::FixedIndex(0);
    Ok(())
}

// Values arrive in canonical path order, so checking both endpoints first lets
// flat or two-element layouts avoid binary-search setup on the interior slice.
fn find_discriminator_position(
    values: &[TerminalBoundaryStorageValue],
    target_path: &[Path],
) -> Option<usize> {
    let first = values.first()?;
    match first.path.as_slice().cmp(target_path) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = values.len() - 1;
    if last_index == 0 {
        return None;
    }
    match values[last_index].path.as_slice().cmp(target_path) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    values[1..last_index]
        .binary_search_by(|value| value.path.as_slice().cmp(target_path))
        .ok()
        .map(|offset| offset + 1)
}

pub(super) fn is_active(
    path: &[Path],
    values: &[TerminalBoundaryStorageValue],
) -> Result<bool, TerminalEffectRejection> {
    for (position, segment) in path.iter().enumerate() {
        if let Path::Case(case) = segment {
            let selector_position = find_discriminator_position(values, &path[..position])
                .ok_or_else(invalid_operands)?;
            let discriminator = &values[selector_position];
            let TerminalStorageContents::Case(active) = discriminator.contents else {
                return Err(invalid_operands());
            };
            if active != *case {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn encode_discriminator_tag(
    native_tag: u64,
    byte_size: usize,
) -> Result<Vec<u8>, TerminalEffectRejection> {
    if !(1..=8).contains(&byte_size) {
        return Err(invalid_operands());
    }
    if byte_size < 8 && (native_tag >> (byte_size * 8)) != 0 {
        return Err(invalid_operands());
    }
    Ok(native_tag.to_le_bytes()[..byte_size].to_vec())
}

#[cfg(test)]
mod tests {
    use super::encode_discriminator_tag;

    #[test]
    fn discriminator_tag_encoding_rejects_truncation_and_invalid_widths() {
        assert_eq!(encode_discriminator_tag(0xff, 1).unwrap(), vec![0xff]);
        assert_eq!(
            encode_discriminator_tag(0x1234, 2).unwrap(),
            vec![0x34, 0x12]
        );
        assert_eq!(
            encode_discriminator_tag(u64::MAX, 8).unwrap(),
            u64::MAX.to_le_bytes().to_vec()
        );
        assert!(encode_discriminator_tag(0x100, 1).is_err());
        assert!(encode_discriminator_tag(0x1_0000, 2).is_err());
        assert!(encode_discriminator_tag(0, 0).is_err());
        assert!(encode_discriminator_tag(0, 9).is_err());
    }
}
