// Resolve private scalar reads, writes, and view-length queries across
// primitive places, record fields, byte sequences, and element views into
// uniform `Access` operations.

use super::{Bindings, Location, Storage, Stored, field_location};
use semantic_vocabulary::ValueId;
use terminal_psi::{Operation, OperationKind, StructuralPathSegment};

pub(super) enum Access {
    Read(Option<Location>),
    Write(Option<Location>, ValueId),
    Length(Option<Location>),
}

pub(super) fn resolve(
    bindings: &Bindings<'_>,
    memory: &Storage,
    kind: &OperationKind,
) -> Option<Access> {
    let place = |root, path: &[StructuralPathSegment], field| {
        field_location(
            bindings.module,
            bindings.machine,
            bindings,
            memory,
            root,
            path,
            field,
        )
    };
    let element = |view: Option<Location>, index, path: &[StructuralPathSegment]| {
        memory.view_element(&view?, bindings.contents(index), path)
    };
    use OperationKind::*;
    Some(match kind {
        PrimitiveScalarRead { source, path } => Access::Read(place(*source, path, None)),
        WriteOnlyPrimitiveStore {
            destination,
            path,
            value,
            ..
        } => Access::Write(place(*destination, path, None), *value),
        StructuralScalarFieldStore {
            destination,
            path,
            field,
            value,
            ..
        } => Access::Write(place(*destination, path, Some(*field)), *value),
        ByteSequenceRead { source, index, .. } => {
            Access::Read(element(place(source.place, &source.path, None), index, &[]))
        }
        ByteSequenceWrite {
            destination,
            index,
            value,
            ..
        } => Access::Write(
            element(
                place(destination.place, &destination.path, None),
                index,
                &[],
            ),
            *value,
        ),
        ElementViewRead {
            source,
            index,
            path,
            ..
        } => Access::Read(element(
            place(source.place, &source.path, None),
            index,
            path,
        )),
        ElementViewWrite {
            destination,
            index,
            value,
            path,
            ..
        } => Access::Write(
            element(
                place(destination.place, &destination.path, None),
                index,
                path,
            ),
            *value,
        ),
        StructuralByteSequenceFieldRead {
            source,
            path,
            field,
            index,
            ..
        } => Access::Read(element(place(*source, path, Some(*field)), index, &[])),
        StructuralByteSequenceFieldByteStore {
            destination,
            path,
            field,
            index,
            value,
            ..
        } => Access::Write(
            element(place(*destination, path, Some(*field)), index, &[]),
            *value,
        ),
        ByteSequenceLength { source } | ElementViewLength { source } => {
            Access::Length(place(source.place, &source.path, None))
        }
        StructuralByteSequenceFieldLength {
            source,
            path,
            field,
        } => Access::Length(place(*source, path, Some(*field))),
        _ => return None,
    })
}

impl Access {
    pub(super) fn apply(
        self,
        bindings: &mut Bindings<'_>,
        memory: &mut Storage,
        op: &Operation,
    ) -> Option<()> {
        match self {
            Self::Write(location, value) => {
                memory.set(&location?, bindings.contents(&value));
            }
            Self::Read(location) => {
                let result = op.result.scalar()?;
                if let Some(location) = location
                    && !location.includes_shared()
                    && let Some(value) = memory.get(&location).scalar_snapshot(result.scalar_type)
                {
                    bindings.values.insert(result.id, value);
                }
            }
            Self::Length(location) => {
                let result = op.result.scalar()?;
                if let Some(location) = location
                    && let Stored::View(views) = memory.get(&location)
                {
                    let length = memory.unsigned_extent(result.scalar_type, &views)?;
                    bindings
                        .values
                        .insert(result.id, views.length_value(length));
                }
            }
        }
        Some(())
    }
}
