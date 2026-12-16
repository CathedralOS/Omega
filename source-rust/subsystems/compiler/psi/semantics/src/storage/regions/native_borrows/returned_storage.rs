//! Storage an address-returning invocation can expose across its return.
//! Only a borrowed formal has a caller-visible home. Addresses inside an
//! inline field may be projected onto the corresponding caller argument.
use super::Position;
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralArgument, StructuralPathSegment as Segment};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReturnedStorage {
    Borrowed {
        ordinal: usize,
        path: Vec<Segment>,
        /// False when the caller can identify only an enclosing inline array.
        exact: bool,
    },
    Local,
    Opaque,
}

/// A fresh reference must describe the value still in its slot when observed.
/// A stage reader supplies this evidence for an immediately preceding formation.
pub enum StorageHome<'a> {
    Formal(usize, StructuralAccess, StructuralTypeId),
    Local(StructuralTypeId),
    FreshReference(&'a StructuralArgument, Position),
    Other,
}

impl ReturnedStorage {
    pub fn classify<'a>(
        types: &[terminal_psi::StructuralTypeDeclaration],
        source: &StructuralArgument,
        at: Position,
        home: impl FnMut(PlaceId, Position) -> StorageHome<'a>,
    ) -> Self {
        let index = std::cell::OnceCell::new();
        Self::classify_with(source, at, home, |root, ty, path| {
            let type_index =
                index.get_or_init(|| crate::descriptor_lifetimes::StructuralTypeIndex::new(types));
            crate::descriptor_results::descriptor_contents_query_with_indexed(
                type_index,
                root,
                ty,
                path,
                None,
                |_| None,
            )
            .and_then(|query| query.inline_layout_indexed(type_index, ty))
            .is_some_and(|layout| layout.is_inline())
        })
    }

    pub(crate) fn classify_indexed<'a>(
        type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
        source: &StructuralArgument,
        at: Position,
        home: impl FnMut(PlaceId, Position) -> StorageHome<'a>,
    ) -> Self {
        Self::classify_with(source, at, home, |root, ty, path| {
            crate::descriptor_results::descriptor_contents_query_with_indexed(
                type_index,
                root,
                ty,
                path,
                None,
                |_| None,
            )
            .and_then(|query| query.inline_layout_indexed(type_index, ty))
            .is_some_and(|layout| layout.is_inline())
        })
    }

    fn classify_with<'a>(
        source: &StructuralArgument,
        mut at: Position,
        mut home: impl FnMut(PlaceId, Position) -> StorageHome<'a>,
        mut path_is_inline: impl FnMut(PlaceId, StructuralTypeId, &[Segment]) -> bool,
    ) -> Self {
        let mut root = source.place;
        let mut path = source.path.as_slice();
        // Keep the current projection borrowed. When two paths must be joined,
        // stack the suffix backwards so prepending never shifts earlier segments.
        let mut reversed_suffix = Vec::new();
        let (storage_type, returned) = loop {
            match home(root, at) {
                StorageHome::FreshReference(parent, formed) => {
                    if formed.0 != at.0 || formed.1 >= at.1 {
                        return Self::Opaque;
                    }
                    match path {
                        [Segment::Referent, rest @ ..] if parent.path.is_empty() => path = rest,
                        [Segment::Referent, rest @ ..] => {
                            reversed_suffix.extend(rest.iter().rev().cloned());
                            path = &parent.path;
                        }
                        [] => {
                            if reversed_suffix.pop() != Some(Segment::Referent) {
                                return Self::Opaque;
                            }
                            path = &parent.path;
                        }
                        _ => return Self::Opaque,
                    }
                    root = parent.place;
                    at = formed;
                }
                StorageHome::Formal(_, StructuralAccess::Owned, storage_type)
                | StorageHome::Local(storage_type) => break (storage_type, None),
                StorageHome::Formal(ordinal, _, storage_type) => {
                    break (storage_type, Some(ordinal));
                }
                StorageHome::Other => return Self::Opaque,
            }
        };

        if !reversed_suffix.is_empty() {
            reversed_suffix.extend(path.iter().rev().cloned());
            reversed_suffix.reverse();
            path = &reversed_suffix;
        }
        if !path.is_empty() && !path_is_inline(root, storage_type, path) {
            return Self::Opaque;
        }
        let Some(ordinal) = returned else {
            return Self::Local;
        };
        // A runtime index stays inside its fixed array, but its scalar and
        // bounds proof belong to this invocation. Export only the enclosing
        // path that a caller can name in its own machine.
        let portable = path
            .iter()
            .take_while(|segment| {
                matches!(
                    segment,
                    Segment::Field(_) | Segment::Case(_) | Segment::FixedIndex(_)
                )
            })
            .count();
        let exact = portable == path.len();
        let path = if reversed_suffix.is_empty() {
            path[..portable].to_vec()
        } else {
            reversed_suffix.truncate(portable);
            reversed_suffix
        };
        Self::Borrowed {
            ordinal,
            path,
            exact,
        }
    }

    pub(super) fn project(&self, suffix: &[Segment]) -> Self {
        match self {
            Self::Borrowed {
                ordinal,
                path,
                exact: true,
            } => Self::Borrowed {
                ordinal: *ordinal,
                path: path.iter().cloned().chain(suffix.iter().cloned()).collect(),
                exact: true,
            },
            other => other.clone(),
        }
    }
}

#[test]
fn returned_storage_preserves_nested_projections() {
    use semantic_vocabulary::{BlockId, ObligationId, ValueId};
    let block = BlockId::new(1).unwrap();
    let storage_type = StructuralTypeId::new(1).unwrap();
    let access = StructuralAccess::SharedBorrow;
    let field = Segment::Field(terminal_psi::TerminalIdentityIndex(7));
    let mut source = StructuralArgument {
        place: PlaceId::new(65).unwrap(),
        access,
        path: vec![Segment::Referent, Segment::Referent, field.clone()],
    };
    let intermediate = StructuralArgument::whole(PlaceId::new(1).unwrap(), access);
    let parent = StructuralArgument {
        place: PlaceId::new(2).unwrap(),
        access,
        path: vec![Segment::FixedIndex(2)],
    };
    let classify = |source: &StructuralArgument,
                    intermediate: &StructuralArgument,
                    expected: &[Segment]| {
        ReturnedStorage::classify_with(
            source,
            (block, 2),
            |place, position| match position.1 {
                2 if place == source.place => StorageHome::FreshReference(intermediate, (block, 1)),
                1 if place == intermediate.place => {
                    StorageHome::FreshReference(&parent, (block, 0))
                }
                0 if place == parent.place => StorageHome::Formal(5, access, storage_type),
                _ => StorageHome::Other,
            },
            |root, _, path| {
                assert_eq!(root, parent.place);
                assert_eq!(path, expected);
                true
            },
        )
    };
    let mut expected = vec![Segment::FixedIndex(2), field.clone()];
    assert_eq!(
        classify(&source, &intermediate, &expected),
        ReturnedStorage::Borrowed {
            ordinal: 5,
            path: expected.clone(),
            exact: true,
        }
    );
    let runtime = Segment::RuntimeIndex {
        index: ValueId::new(1).unwrap(),
        obligation: ObligationId::new(1).unwrap(),
    };
    source.path.push(runtime.clone());
    expected.push(runtime);
    assert_eq!(
        classify(&source, &intermediate, &expected),
        ReturnedStorage::Borrowed {
            ordinal: 5,
            path: expected[..2].to_vec(),
            exact: false,
        }
    );

    // Two nonempty suffixes must follow the parent's projection in order.
    let intermediate = StructuralArgument {
        path: vec![Segment::Referent, Segment::FixedIndex(4)],
        ..intermediate
    };
    source.path = vec![Segment::Referent, field.clone()];
    let expected = vec![Segment::FixedIndex(2), Segment::FixedIndex(4), field];
    assert_eq!(
        classify(&source, &intermediate, &expected),
        ReturnedStorage::Borrowed {
            ordinal: 5,
            path: expected,
            exact: true,
        }
    );
}

#[test]
fn returned_storage_consumes_a_referent_from_a_stacked_suffix() {
    let block = semantic_vocabulary::BlockId::new(1).unwrap();
    let access = StructuralAccess::SharedBorrow;
    let source = StructuralArgument {
        place: PlaceId::new(1).unwrap(),
        access,
        path: vec![Segment::Referent, Segment::Referent, Segment::FixedIndex(7)],
    };
    let intermediate = StructuralArgument {
        place: PlaceId::new(2).unwrap(),
        access,
        path: vec![Segment::Referent],
    };
    let empty = StructuralArgument::whole(PlaceId::new(3).unwrap(), access);
    let parent = StructuralArgument::whole(PlaceId::new(4).unwrap(), access);
    let storage_type = StructuralTypeId::new(1).unwrap();
    let returned = ReturnedStorage::classify_with(
        &source,
        (block, 3),
        |_, position| match position.1 {
            3 => StorageHome::FreshReference(&intermediate, (block, 2)),
            2 => StorageHome::FreshReference(&empty, (block, 1)),
            1 => StorageHome::FreshReference(&parent, (block, 0)),
            _ => StorageHome::Formal(0, access, storage_type),
        },
        |_, _, path| path == [Segment::FixedIndex(7)],
    );
    assert_eq!(
        returned,
        ReturnedStorage::Borrowed {
            ordinal: 0,
            path: vec![Segment::FixedIndex(7)],
            exact: true,
        }
    );
    let position = (block, 1);
    let stalled = ReturnedStorage::classify(&[], &source, position, |_, at| {
        StorageHome::FreshReference(&source, at)
    });
    assert_eq!(stalled, ReturnedStorage::Opaque);
}

/// Keep one enclosing projection per formal. Joins can only shorten the
/// common prefix, including when a recursive call adds a further field.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct StorageInput {
    pub ordinal: usize,
    pub path: Vec<Segment>,
}

impl StorageInput {
    pub fn join(inputs: &mut Vec<Self>, ordinal: usize, path: Vec<Segment>) -> bool {
        match inputs.binary_search_by_key(&ordinal, |row| row.ordinal) {
            Ok(index) => {
                let known = &mut inputs[index].path;
                if *known == path {
                    return true;
                }
                let prefix = known.iter().zip(&path).take_while(|(a, b)| a == b).count();
                known.truncate(prefix);
                false
            }
            Err(index) => {
                inputs.insert(index, Self { ordinal, path });
                true
            }
        }
    }
}
