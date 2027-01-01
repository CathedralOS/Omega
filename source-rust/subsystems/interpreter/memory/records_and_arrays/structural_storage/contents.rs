// Describes active structural storage leaves and captures boundary snapshots
// and pinned mutable scalar endpoints across records, sums, arrays, and views.

use crate::boundary::effects::scalar_loans::{
    captured_scalar_restoration_owner, satisfies_source_restriction,
};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
    TerminalStructuralValue,
};
use crate::engine::execution::TerminalExecution;
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::primitive_storage::{
    PrimitiveStorage, PrimitiveStorageEndpoint, scalar_fits_storage,
};
use semantic_vocabulary::{
    AuthoredFieldStorage, CanonicalStructuralPathSegment as Path, PlaceId, ScalarType,
    StructuralCaseId, StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralTypeShape,
};

fn lookup_replacement_value<'a>(
    values: &'a [TerminalBoundaryStorageValue],
    path: &[Path],
) -> Option<&'a TerminalBoundaryStorageValue> {
    let first = values.first()?;
    match path.cmp(first.path.as_slice()) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(first),
        std::cmp::Ordering::Greater => {}
    }
    let last_index = values.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &values[last_index];
    match path.cmp(last.path.as_slice()) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(last),
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return None;
    }
    values[1..last_index]
        .binary_search_by(|value| value.path.as_slice().cmp(path))
        .ok()
        .map(|offset| &values[offset + 1])
}

fn lookup_replacement_value_cursor<'a>(
    values: &'a [TerminalBoundaryStorageValue],
    cursor: &mut usize,
    path: &[Path],
) -> Option<&'a TerminalBoundaryStorageValue> {
    let mut index = *cursor;
    if index < values.len() {
        match values[index].path.as_slice().cmp(path) {
            std::cmp::Ordering::Equal => {
                *cursor = index + 1;
                return Some(&values[index]);
            }
            std::cmp::Ordering::Less => {
                let mut steps = 0;
                while index < values.len() && steps < 8 {
                    match values[index].path.as_slice().cmp(path) {
                        std::cmp::Ordering::Equal => {
                            *cursor = index + 1;
                            return Some(&values[index]);
                        }
                        std::cmp::Ordering::Greater => return None,
                        std::cmp::Ordering::Less => {
                            index += 1;
                            steps += 1;
                        }
                    }
                }
                if index < values.len() {
                    if let Ok(offset) =
                        values[index..].binary_search_by(|value| value.path.as_slice().cmp(path))
                    {
                        *cursor = index + offset + 1;
                        return Some(&values[index + offset]);
                    }
                    return None;
                }
            }
            std::cmp::Ordering::Greater => {}
        }
    }
    lookup_replacement_value(values, path)
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TerminalStorageContents {
    Scalar {
        value: TerminalScalarValue,
        stored_scalar: ScalarType,
    },
    Case(StructuralCaseId),
    /// Plain immutable contents; the receiving declaration still owns
    /// the view's access and predicates. This supplies no qualification.
    Bytes(std::sync::Arc<[u8]>),
    /// Complete immutable backing, including a descriptor for an empty
    /// roster. Element contents use canonical FixedIndex prefixes.
    Elements {
        length: usize,
        values: std::sync::Arc<[TerminalBoundaryStorageValue]>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TerminalBoundaryStorageValue {
    pub path: Vec<Path>,
    pub contents: TerminalStorageContents,
}

pub(crate) struct StorageLeaf {
    pub path: Vec<Path>,
    pub kind: StorageLeafKind,
}

#[derive(Default)]
pub(crate) struct StorageDescription {
    pub leaves: Vec<StorageLeaf>,
    pub requires_erased_establishment: bool,
    pub requires_atomic_storage: bool,
    // Component calls can lend the actual cell. Snapshot and replacement paths
    // still exclude shared atomic leaves from their ordinary scalar contents.
    lend_atomic_cells: bool,
    // Read-only selection retains the actual backing root and the
    // logical prefix crossed to reach it. Capture must not replay a
    // stored-length index as inline storage beneath the outer record.
    observation_root: Option<(TerminalStructuralValue, usize)>,
    // When true and no path selection or replacement is active, `[u8; N]`
    // records only a single `ByteArray` leaf instead of `N` scalar leaves.
    compact_byte_arrays: bool,
}

fn validate_scalar_contents_ref(
    scalar: ScalarType,
    restriction: Option<&StructuralFieldType>,
    stored_scalar: ScalarType,
    value: &TerminalScalarValue,
    actual: ScalarType,
) -> Result<(), &'static str> {
    if value.scalar_type() != scalar || !terminal_scalar_belongs_to_type(value) {
        return Err(
            "internal compiler error: scalar value does not match its declared logical type",
        );
    }
    if actual != stored_scalar || !scalar_fits_storage(actual, value) {
        return Err(
            "internal compiler error: scalar value does not match its declared storage type",
        );
    }
    if restriction.is_some_and(|field| !value.satisfies_field(field)) {
        return Err("scalar contents do not satisfy the declaration restriction");
    }
    Ok(())
}

pub(crate) fn validate_scalar_contents(
    scalar: ScalarType,
    restriction: Option<&StructuralFieldType>,
    stored_scalar: ScalarType,
    value: TerminalScalarValue,
    actual: ScalarType,
) -> Result<(), &'static str> {
    validate_scalar_contents_ref(scalar, restriction, stored_scalar, &value, actual)
}

impl StorageLeaf {
    pub(crate) fn validate_value(
        &self,
        value: &TerminalBoundaryStorageValue,
    ) -> Result<(), &'static str> {
        if self.path != value.path {
            return Err("contents do not name the complete active declaration paths");
        }
        match (&self.kind, &value.contents) {
            (
                StorageLeafKind::Scalar {
                    scalar,
                    restriction,
                    stored_scalar,
                    ..
                },
                TerminalStorageContents::Scalar {
                    value,
                    stored_scalar: actual,
                },
            ) => validate_scalar_contents_ref(
                *scalar,
                restriction.as_ref(),
                *stored_scalar,
                value,
                *actual,
            ),
            (StorageLeafKind::Case { case, .. }, TerminalStorageContents::Case(actual))
                if actual == case =>
            {
                Ok(())
            }
            _ => Err("contents kind differs from the active scalar or case declaration"),
        }
    }
}

pub(crate) enum StorageLeafKind {
    Scalar {
        destination: PrimitiveStorageEndpoint,
        scalar: ScalarType,
        restriction: Option<StructuralFieldType>,
        stored_scalar: ScalarType,
    },
    Case {
        destination: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
        case: StructuralCaseId,
    },
    Opaque {
        destination: StructuralRuntimePlace,
        declaration: StructuralTypeId,
    },
    ByteField {
        parent: StructuralRuntimePlace,
        field: semantic_vocabulary::StructuralFieldId,
        declaration: StructuralFieldType,
    },
    ByteArray {
        destination: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
        length: u64,
        compact: bool,
    },
    EmptyScalarArray {
        destination: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    },
}

pub(crate) struct PinnedScalar {
    pub path: Vec<Path>, // Canonical path from the described root.
    pub storage: PrimitiveStorage,
    pub scalar: ScalarType,
    pub shared: bool,
    pub original: TerminalScalarValue, // Value observed at capture time, used to detect mutations or restore on rejection.
    pub restriction: Option<StructuralFieldType>, // Source field/type restriction enforced when writing back.
    pub restoration_owner: StructuralRuntimePlace,
}

pub(crate) fn describe(
    execution: &TerminalExecution,
    referent: &TerminalStructuralValue,
    access: StructuralAccess,
    replacement: Option<&[TerminalBoundaryStorageValue]>,
) -> Result<StorageDescription, TerminalInterpretError> {
    let mut description = StorageDescription::default();
    description.collect(execution, referent, access, replacement, &[])?;
    Ok(description)
}

/// Like `describe`, except `[u8; N]` arrays emit only their single `ByteArray`
/// descriptor leaf when no path selection or replacement is active.
pub(crate) fn describe_for_owned_capture(
    execution: &TerminalExecution,
    referent: &TerminalStructuralValue,
    access: StructuralAccess,
) -> Result<StorageDescription, TerminalInterpretError> {
    let mut description = StorageDescription {
        compact_byte_arrays: true,
        ..Default::default()
    };
    description.collect(execution, referent, access, None, &[])?;
    Ok(description)
}

/// A loan keeps the original backing. Include shared atomic leaves so
/// checked atomic events in the borrower can observe that same cell.
pub(crate) fn describe_loan(
    execution: &TerminalExecution,
    referent: &TerminalStructuralValue,
    access: StructuralAccess,
) -> Result<StorageDescription, TerminalInterpretError> {
    let mut description = StorageDescription {
        lend_atomic_cells: true,
        ..Default::default()
    };
    description.collect(execution, referent, access, None, &[])?;
    Ok(description)
}

impl StorageDescription {
    pub(crate) fn collect(
        &mut self,
        execution: &TerminalExecution,
        referent: &TerminalStructuralValue,
        access: StructuralAccess,
        replacement: Option<&[TerminalBoundaryStorageValue]>,
        prefix: &[Path],
    ) -> Result<(), TerminalInterpretError> {
        let mut destination = StructuralRuntimePlace::from(referent);
        let mut replacement_cursor = 0;
        collect(
            execution,
            referent.structural_type,
            &mut destination,
            access,
            replacement,
            &mut replacement_cursor,
            None,
            &mut prefix.to_vec(),
            self,
        )
    }
}

pub(crate) fn select(
    execution: &TerminalExecution,
    referent: &TerminalStructuralValue,
    selected_path: &[Path],
) -> Result<Option<(TerminalStructuralValue, StorageLeaf)>, TerminalInterpretError> {
    let mut leaves = StorageDescription {
        observation_root: Some((referent.clone(), 0)),
        ..Default::default()
    };
    let mut destination = StructuralRuntimePlace::from(referent);
    let mut replacement_cursor = 0;
    collect(
        execution,
        referent.structural_type,
        &mut destination,
        StructuralAccess::SharedBorrow,
        None,
        &mut replacement_cursor,
        Some(selected_path),
        &mut Vec::new(),
        &mut leaves,
    )?;
    let (root, prefix) = leaves.observation_root.ok_or(malformed())?;
    let Some(mut leaf) = leaves
        .leaves
        .into_iter()
        .find(|leaf| leaf.path == selected_path)
    else {
        return Ok(None);
    };
    if prefix > leaf.path.len() {
        return Err(malformed());
    }
    drop(leaf.path.drain(..prefix));
    Ok(Some((root, leaf)))
}

fn collect(
    execution: &TerminalExecution,
    root: StructuralTypeId,
    destination: &mut StructuralRuntimePlace,
    access: StructuralAccess,
    replacement: Option<&[TerminalBoundaryStorageValue]>,
    replacement_cursor: &mut usize,
    selected_path: Option<&[Path]>,
    path: &mut Vec<Path>,
    leaves: &mut StorageDescription,
) -> Result<(), TerminalInterpretError> {
    let declaration = execution.structural_declaration(root)?;
    match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => leaves.leaves.push(StorageLeaf {
            path: path.clone(),
            kind: StorageLeafKind::Scalar {
                destination: PrimitiveStorageEndpoint::Scalar(destination.clone()),
                scalar: *scalar,
                restriction: declaration.scalar_restriction.clone(),
                stored_scalar: *scalar,
            },
        }),
        StructuralTypeShape::AtomicCell(cell) => {
            leaves.requires_atomic_storage = true;
            if leaves.lend_atomic_cells || access == StructuralAccess::MutableBorrow {
                leaves.leaves.push(StorageLeaf {
                    path: path.clone(),
                    kind: StorageLeafKind::Scalar {
                        destination: PrimitiveStorageEndpoint::Scalar(destination.clone()),
                        scalar: cell.scalar_type(),
                        restriction: Some((*cell).into()),
                        stored_scalar: cell.scalar_type(),
                    },
                });
            }
        }
        StructuralTypeShape::Record { fields, .. } => collect_fields(
            execution,
            fields,
            destination,
            access,
            replacement,
            replacement_cursor,
            selected_path,
            path,
            leaves,
            false,
        )?,
        StructuralTypeShape::ElementView { element, .. } => {
            let selected =
                selected_path.and_then(|selected| selected.strip_prefix(path.as_slice()));
            if let Some((Path::FixedIndex(index), _)) =
                selected.and_then(|selected| selected.split_first())
            {
                if access != StructuralAccess::SharedBorrow || replacement.is_some() {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "typed sequence snapshots require read-only established backing",
                    ));
                }
                let descriptor = TerminalStructuralValue {
                    opaque_identity: destination.opaque_identity,
                    structural_type: root,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    path: destination.path.clone(),
                };
                let view = execution.element_view_at_resolved_home(&descriptor)?;
                let index_usize = usize::try_from(*index).map_err(|_| malformed())?;
                if index_usize >= view.len() {
                    return Err(malformed());
                }
                let (selected, suffix) = view.structural_projection(
                    &execution.structural_types(),
                    &[StructuralPathSegment::FixedIndex(*index)],
                    false,
                )?;
                let tip = terminal_semantics::runtime_structural_path_tip(
                    execution.structural_types(),
                    selected.structural_type,
                    &suffix,
                )
                .ok_or(malformed())?;
                if tip.id != *element {
                    return Err(malformed());
                }
                let mut child = StructuralRuntimePlace::from(&selected);
                child.path.extend_from_slice(&suffix);
                path.push(Path::FixedIndex(*index));
                let actual = crate::engine::custody::project_structural_value(
                    &execution.structural_types(),
                    &selected,
                    &suffix,
                )
                .map_err(|error| error.in_argument_preparation("retain selected backing source"))?;
                leaves.observation_root = Some((actual, path.len()));
                let mut nested_cursor = 0;
                collect(
                    execution,
                    *element,
                    &mut child,
                    access,
                    None,
                    &mut nested_cursor,
                    selected_path,
                    path,
                    leaves,
                )?;
                path.pop();
            } else {
                leaves.leaves.push(StorageLeaf {
                    path: path.clone(),
                    kind: StorageLeafKind::Opaque {
                        destination: destination.clone(),
                        declaration: root,
                    },
                });
            }
        }
        StructuralTypeShape::FixedArray {
            length:
                terminal_psi::ArrayExtent::Application(_) | terminal_psi::ArrayExtent::Parameter { .. },
            ..
        } => return Err(TerminalInterpretError::UnclosedArrayExtent(root)),
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } => {
            let types = execution.structural_types();
            let scalar_array_shape = types.scalar_array_leaf_shape(root);
            if !selected_path.is_some_and(|selected| selected != path.as_slice())
                && scalar_array_shape.is_some_and(|(_, count)| count == 0)
            {
                leaves.leaves.push(StorageLeaf {
                    path: path.clone(),
                    kind: StorageLeafKind::EmptyScalarArray {
                        destination: destination.clone(),
                        structural_type: root,
                    },
                });
                return Ok(());
            }
            // A zero-leaf schema can contain an enormous array of
            // empty records. Validate that schema once instead of
            // expanding absent storage. Erased obligations remain
            // explicit even when no executable leaf is stored.
            // A pure scalar array with non-zero count never has zero leaves or
            // erased fields, so skip building a plan for it.
            if selected_path.is_none()
                && scalar_array_shape.is_none()
                && let Ok(plan) =
                    crate::boundary::values::AggregatePlan::new(declaration, |identity| {
                        types.get(&identity)
                    })
                && plan.count()? == 0
            {
                leaves.requires_erased_establishment |= plan.requires_erased_establishment();
                return Ok(());
            }
            let is_byte_array = types.get(element).is_some_and(|row| {
                row.scalar_restriction.is_none()
                    && matches!(
                        row.shape,
                        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(carrier))
                            if carrier.bits() == Some(8)
                                && !carrier.is_address()
                                && carrier.sign() == semantic_vocabulary::IntegerSign::Unsigned
                    )
            });
            if is_byte_array {
                let compact =
                    leaves.compact_byte_arrays && selected_path.is_none() && replacement.is_none();
                leaves.leaves.push(StorageLeaf {
                    path: path.clone(),
                    kind: StorageLeafKind::ByteArray {
                        destination: destination.clone(),
                        structural_type: root,
                        length: *length,
                        compact,
                    },
                });
                if compact {
                    return Ok(());
                }
            }
            let elements = match selected_path {
                None => 0..*length,
                Some(selected) => match selected.get(path.len()) {
                    Some(Path::FixedIndex(index)) if index < length => *index..index + 1,
                    _ => 0..0,
                },
            };
            if elements.start < elements.end {
                let saved_len = destination.path.len();
                destination.path.push(StructuralPathSegment::FixedIndex(0));
                for element_index in elements {
                    path.push(Path::FixedIndex(element_index));
                    *destination.path.last_mut().expect("pushed element index") =
                        StructuralPathSegment::FixedIndex(element_index);
                    collect(
                        execution,
                        *element,
                        destination,
                        access,
                        replacement,
                        replacement_cursor,
                        selected_path,
                        path,
                        leaves,
                    )?;
                    path.pop();
                }
                destination.path.truncate(saved_len);
            }
        }
        StructuralTypeShape::Sum { cases }
        | StructuralTypeShape::Mixed { cases, .. }
        | StructuralTypeShape::TargetSum { cases, .. } => {
            let case = if let Some(values) = replacement {
                let value = lookup_replacement_value_cursor(values, replacement_cursor, path)
                    .ok_or_else(malformed)?;
                let TerminalStorageContents::Case(case) = value.contents else {
                    return Err(malformed());
                };
                case
            } else {
                let contents = execution.require_case(destination)?;
                if contents.structural_type != root {
                    return Err(malformed());
                }
                contents.case
            };
            let selected = cases
                .iter()
                .find(|selected| selected.id == case)
                .ok_or(malformed())?;
            if !selected_path.is_some_and(|selected| selected.len() != path.len()) {
                leaves.leaves.push(StorageLeaf {
                    path: path.clone(),
                    kind: StorageLeafKind::Case {
                        destination: destination.clone(),
                        structural_type: root,
                        case,
                    },
                });
            }
            if let Some(fields) = declaration.shape.direct_fields()
                && !selected_path
                    .is_some_and(|selected| matches!(selected.get(path.len()), Some(Path::Case(_))))
            {
                collect_fields(
                    execution,
                    fields,
                    destination,
                    access,
                    replacement,
                    replacement_cursor,
                    selected_path,
                    path,
                    leaves,
                    false,
                )?;
            }
            if selected_path
                .is_some_and(|selected| selected.get(path.len()) != Some(&Path::Case(case)))
            {
                return Ok(());
            }
            path.push(Path::Case(case));
            collect_fields(
                execution,
                &selected.fields,
                destination,
                access,
                replacement,
                replacement_cursor,
                selected_path,
                path,
                leaves,
                true,
            )?;
            path.pop();
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::TypeParameter => leaves.leaves.push(StorageLeaf {
            path: path.clone(),
            kind: StorageLeafKind::Opaque {
                destination: destination.clone(),
                declaration: root,
            },
        }),
    }
    Ok(())
}

fn collect_fields(
    execution: &TerminalExecution,
    fields: &[StructuralFieldDeclaration],
    parent: &mut StructuralRuntimePlace,
    access: StructuralAccess,
    replacement: Option<&[TerminalBoundaryStorageValue]>,
    replacement_cursor: &mut usize,
    selected_path: Option<&[Path]>,
    path: &mut Vec<Path>,
    leaves: &mut StorageDescription,
    payload: bool,
) -> Result<(), TerminalInterpretError> {
    for field in fields {
        if selected_path
            .is_some_and(|selected| selected.get(path.len()) != Some(&Path::Field(field.id)))
        {
            continue;
        }
        if field.relevance.is_erased()
            || matches!(field.field_type, StructuralFieldType::Erased { .. })
        {
            leaves.requires_erased_establishment = true;
            continue;
        }
        let atomic = matches!(
            field.field_type,
            StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
        );
        leaves.requires_atomic_storage |= atomic;
        if atomic && !leaves.lend_atomic_cells && access != StructuralAccess::MutableBorrow {
            continue;
        }
        path.push(Path::Field(field.id));
        if let Some(scalar) = field.field_type.scalar_type() {
            if matches!(field.storage, Some(AuthoredFieldStorage::Fragmented(_))) {
                return Err(malformed());
            }
            let destination = if payload {
                StructuralScalarRuntimeField::case_payload(parent.clone(), field.id)
            } else {
                StructuralScalarRuntimeField::member(parent.clone(), field.id)
            };
            leaves.leaves.push(StorageLeaf {
                path: path.clone(),
                kind: StorageLeafKind::Scalar {
                    destination: PrimitiveStorageEndpoint::ScalarField(destination),
                    scalar,
                    restriction: Some(field.field_type.clone()),
                    stored_scalar: field
                        .storage
                        .as_ref()
                        .and_then(|storage| storage.stored_scalar())
                        .unwrap_or(scalar),
                },
            });
        } else if let Some(child_type) = field.field_type.as_structural() {
            let saved_len = parent.path.len();
            if payload {
                let Some(Path::Case(case)) = path.iter().rev().nth(1) else {
                    return Err(malformed());
                };
                parent.path.push(StructuralPathSegment::Case(*case));
            }
            parent
                .path
                .push(StructuralPathSegment::Field(field.identity));
            let result = collect(
                execution,
                child_type,
                parent,
                access,
                replacement,
                replacement_cursor,
                selected_path,
                path,
                leaves,
            );
            parent.path.truncate(saved_len);
            result?;
        } else {
            leaves.leaves.push(StorageLeaf {
                path: path.clone(),
                kind: StorageLeafKind::ByteField {
                    parent: parent.clone(),
                    field: field.id,
                    declaration: field.field_type.clone(),
                },
            });
        }
        path.pop();
    }
    Ok(())
}

pub(crate) fn scalar_storage(
    execution: &TerminalExecution,
    referent: &TerminalStructuralValue,
    array_loan: Option<&crate::storage::element_views::ElementView>,
    aggregate: Option<&crate::storage::reference::AggregateBacking>,
    access: StructuralAccess,
    leaf: &StorageLeaf,
) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
    let StorageLeafKind::Scalar { scalar, .. } = leaf.kind else {
        return Err(malformed());
    };
    if let Some(backing) = aggregate {
        if backing.placed.is_some() || array_loan.is_some() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "host aggregate storage has no resident codec for placed cells",
            ));
        }
        let path = terminal_semantics::canonical_structural_storage_path(
            execution.structural_types(),
            referent.structural_type,
            &leaf.path,
        )
        .ok_or(malformed())?;
        if let Some(region) = backing.region {
            execution.aggregate_view_primitive_access(
                &backing.value,
                crate::storage::reference::AggregateViewTip::Aggregate {
                    view: region,
                    backing: backing.value.structural_type,
                },
                &path,
                backing.collection_home.as_ref(),
                matches!(access, terminal_psi::exclusive_borrow_pair_pattern!()),
            )
        } else {
            let region = backing.byte_region.as_ref().ok_or(malformed())?;
            let (storage, scalar) =
                execution.captured_byte_region_access(&backing.value, region, &path)?;
            Ok((storage, scalar, access == StructuralAccess::SharedBorrow))
        }
    } else if let Some(loan) = array_loan {
        let path = leaf
            .path
            .iter()
            .map(|step| match step {
                Path::FixedIndex(index) => Ok(StructuralPathSegment::FixedIndex(*index)),
                Path::Field(_) | Path::Case(_) | Path::Referent => Err(malformed()),
            })
            .collect::<Result<Vec<_>, _>>()?;
        loan.scalar_storage(execution, &path, access == StructuralAccess::MutableBorrow)
    } else {
        execution.boundary_scalar_storage(referent, &leaf.path, scalar, access)
    }
}

fn capture_single_scalar_leaf(
    execution: &TerminalExecution,
    source: PlaceId,
    referent: &TerminalStructuralValue,
    array_loan: Option<&crate::storage::element_views::ElementView>,
    aggregate: Option<&crate::storage::reference::AggregateBacking>,
    access: StructuralAccess,
    leaf: &StorageLeaf,
    normal_qualifications: &[crate::boundary::effects::normal_qualifications::CapturedNormalQualification],
    source_owner: Option<&TerminalStructuralValue>,
    values: &mut Vec<TerminalBoundaryStorageValue>,
    mut endpoints: Option<&mut Vec<PinnedScalar>>,
) -> Result<(), TerminalInterpretError> {
    let StorageLeafKind::Scalar {
        destination,
        scalar,
        restriction,
        stored_scalar,
    } = &leaf.kind
    else {
        return Err(malformed());
    };
    if array_loan.is_none()
        && aggregate.is_none()
        && source_owner.is_none()
        && access != StructuralAccess::MutableBorrow
        && !execution.has_reference_byte_region_for(referent.opaque_identity)
        && let PrimitiveStorageEndpoint::ScalarField(cell) = destination
        && let Some(crate::storage::scalar_storage::ScalarCell::Local(value)) =
            execution.scalar_field_cell(cell)?
    {
        if value.scalar_type() != *scalar || !terminal_scalar_belongs_to_type(&value) {
            return Err(malformed());
        }
        if restriction
            .as_ref()
            .is_some_and(|field| !value.satisfies_field(field))
        {
            return Err(malformed());
        }
        if let Some(endpoints) = endpoints.as_deref_mut() {
            endpoints.push(PinnedScalar {
                path: leaf.path.clone(),
                storage: PrimitiveStorage::canonical(PrimitiveStorageEndpoint::ScalarField(
                    cell.clone(),
                )),
                scalar: *scalar,
                shared: access == StructuralAccess::SharedBorrow,
                original: value.clone(),
                restriction: restriction.clone(),
                restoration_owner: StructuralRuntimePlace::from(referent),
            });
        }
        values.push(TerminalBoundaryStorageValue {
            path: leaf.path.clone(),
            contents: TerminalStorageContents::Scalar {
                value,
                stored_scalar: *stored_scalar,
            },
        });
        return Ok(());
    }
    let (storage, logical, shared) =
        scalar_storage(execution, referent, array_loan, aggregate, access, leaf)
            .map_err(|error| error.in_argument_preparation("project captured host scalar"))?;
    if logical != *scalar {
        return Err(malformed());
    }
    let presentation = StructuralRuntimePlace::from(referent);
    let restoration_owner = if access == StructuralAccess::MutableBorrow {
        captured_scalar_restoration_owner(&storage, presentation)?
    } else {
        presentation
    };
    if access == StructuralAccess::MutableBorrow {
        execution
            .validate_scalar_loan_restoration(&storage, &restoration_owner, normal_qualifications)
            .map_err(|error| {
                error.in_argument_preparation("preserve captured scalar source owner")
            })?;
    }
    let value =
        execution.read_primitive_storage(source, storage.clone(), logical, logical, shared)?;
    if restriction
        .as_ref()
        .is_some_and(|field| !value.satisfies_field(field))
    {
        return Err(malformed());
    }
    let original_restriction = execution
        .captured_scalar_restriction(&storage, access, source_owner)
        .map_err(|error| error.in_argument_preparation("retain captured scalar restriction"))?;
    if original_restriction
        .as_ref()
        .is_some_and(|field| !satisfies_source_restriction(&value, field, storage.encoding))
    {
        return Err(malformed());
    }
    let resolved_stored_scalar = storage.storage_scalar().unwrap_or(*stored_scalar);
    if let Some(endpoints) = endpoints {
        endpoints.push(PinnedScalar {
            path: leaf.path.clone(),
            storage,
            scalar: logical,
            shared,
            original: value.clone(),
            restriction: original_restriction,
            restoration_owner,
        });
    }
    values.push(TerminalBoundaryStorageValue {
        path: leaf.path.clone(),
        contents: TerminalStorageContents::Scalar {
            value,
            stored_scalar: resolved_stored_scalar,
        },
    });
    Ok(())
}

pub(crate) fn capture_values(
    execution: &TerminalExecution,
    source: PlaceId,
    referent: &TerminalStructuralValue,
    array_loan: Option<&crate::storage::element_views::ElementView>,
    aggregate: Option<&crate::storage::reference::AggregateBacking>,
    access: StructuralAccess,
    leaves: &[StorageLeaf],
    normal_qualifications: &[crate::boundary::effects::normal_qualifications::CapturedNormalQualification],
    source_owner: Option<&TerminalStructuralValue>,
) -> Result<Vec<TerminalBoundaryStorageValue>, TerminalInterpretError> {
    let (values, _) = capture_inner(
        execution,
        source,
        referent,
        array_loan,
        aggregate,
        access,
        leaves,
        normal_qualifications,
        source_owner,
        false,
    )?;
    Ok(values)
}

pub(crate) fn capture(
    execution: &TerminalExecution,
    source: PlaceId,
    referent: &TerminalStructuralValue,
    array_loan: Option<&crate::storage::element_views::ElementView>,
    aggregate: Option<&crate::storage::reference::AggregateBacking>,
    access: StructuralAccess,
    leaves: &[StorageLeaf],
    normal_qualifications: &[crate::boundary::effects::normal_qualifications::CapturedNormalQualification],
    source_owner: Option<&TerminalStructuralValue>,
) -> Result<(Vec<TerminalBoundaryStorageValue>, Vec<PinnedScalar>), TerminalInterpretError> {
    capture_inner(
        execution,
        source,
        referent,
        array_loan,
        aggregate,
        access,
        leaves,
        normal_qualifications,
        source_owner,
        true,
    )
}

fn capture_inner(
    execution: &TerminalExecution,
    source: PlaceId,
    referent: &TerminalStructuralValue,
    array_loan: Option<&crate::storage::element_views::ElementView>,
    aggregate: Option<&crate::storage::reference::AggregateBacking>,
    access: StructuralAccess,
    leaves: &[StorageLeaf],
    normal_qualifications: &[crate::boundary::effects::normal_qualifications::CapturedNormalQualification],
    source_owner: Option<&TerminalStructuralValue>,
    capture_endpoints: bool,
) -> Result<(Vec<TerminalBoundaryStorageValue>, Vec<PinnedScalar>), TerminalInterpretError> {
    let allow_bulk_bytes = !capture_endpoints
        && array_loan.is_none()
        && aggregate.is_none()
        && access != StructuralAccess::MutableBorrow
        && !execution.has_reference_byte_region_for(referent.opaque_identity);
    let mut estimated_values = 0usize;
    for leaf in leaves {
        match &leaf.kind {
            StorageLeafKind::Case { .. } | StorageLeafKind::Scalar { .. } => {
                estimated_values += 1;
            }
            StorageLeafKind::ByteArray {
                length, compact, ..
            } if *compact => {
                estimated_values += usize::try_from(*length).map_err(|_| malformed())?;
            }
            StorageLeafKind::ByteArray { .. }
            | StorageLeafKind::Opaque { .. }
            | StorageLeafKind::ByteField { .. }
            | StorageLeafKind::EmptyScalarArray { .. } => {}
        }
    }
    let mut values = Vec::with_capacity(estimated_values);
    let mut endpoints = Vec::new();
    let mut index = 0usize;
    while index < leaves.len() {
        let leaf = &leaves[index];
        if aggregate.is_some()
            && !matches!(
                leaf.kind,
                StorageLeafKind::Scalar { .. } | StorageLeafKind::ByteArray { .. }
            )
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "host aggregate re-view requires independently represented scalar leaves",
            ));
        }
        match &leaf.kind {
            StorageLeafKind::Case { case, .. } => {
                values.push(TerminalBoundaryStorageValue {
                    path: leaf.path.clone(),
                    contents: TerminalStorageContents::Case(*case),
                });
            }
            StorageLeafKind::Scalar { .. } => {
                capture_single_scalar_leaf(
                    execution,
                    source,
                    referent,
                    array_loan,
                    aggregate,
                    access,
                    leaf,
                    normal_qualifications,
                    source_owner,
                    &mut values,
                    capture_endpoints.then_some(&mut endpoints),
                )?;
            }
            StorageLeafKind::EmptyScalarArray {
                destination,
                structural_type,
            } => {
                let initialized = if let Some(loan) = array_loan {
                    let selected = terminal_semantics::canonical_structural_storage_path(
                        execution.structural_types(),
                        referent.structural_type,
                        &leaf.path,
                    )
                    .ok_or(malformed())?;
                    loan.initialized_empty_scalar_array(execution, &selected, *structural_type)?
                } else {
                    execution.initialized_empty_scalar_array(destination, *structural_type)?
                };
                if !initialized {
                    return Err(malformed());
                }
            }
            StorageLeafKind::ByteArray {
                destination,
                structural_type,
                length,
                compact,
            } => {
                let length_usize = usize::try_from(*length).map_err(|_| malformed())?;
                let next_end = index + 1 + length_usize;
                let has_expanded = !*compact
                    && next_end <= leaves.len()
                    && leaves[index + 1..next_end].iter().all(|elem| {
                        matches!(
                            &elem.kind,
                            StorageLeafKind::Scalar {
                                scalar: ScalarType::Integer(carrier),
                                restriction: None,
                                stored_scalar: ScalarType::Integer(stored_carrier),
                                ..
                            } if carrier.bits() == Some(8)
                                && !carrier.is_address()
                                && carrier.sign() == semantic_vocabulary::IntegerSign::Unsigned
                                && stored_carrier == carrier
                        ) && elem.path.len() == leaf.path.len() + 1
                            && elem.path[..leaf.path.len()] == leaf.path[..]
                    });
                if allow_bulk_bytes {
                    let types = execution.structural_types();
                    let direct_bytes: Option<Option<&[u8]>> = if !execution
                        .structural_primitive_storage
                        .has_prefix(destination.opaque_identity, &destination.path)
                    {
                        if let Some(stored) = execution.structural_byte_storage.get(destination) {
                            if stored.structural_type != *structural_type
                                || stored.len() != length_usize
                            {
                                return Err(malformed());
                            }
                            stored.local_view().map(|view| Some(view.bytes()))
                        } else if let Some((zero_type, zero_len)) =
                            execution
                                .array_initialization
                                .zero_byte_array(&types, destination)?
                        {
                            if zero_type != *structural_type || zero_len != length_usize {
                                return Err(malformed());
                            }
                            Some(None)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(bytes_opt) = direct_bytes {
                        let length_matches = if let Some(slice) = bytes_opt {
                            slice.len() == length_usize
                        } else {
                            // Verified zero-filled byte array with exact matching length.
                            true
                        };
                        if length_matches {
                            let carrier = semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                8,
                            )
                            .map_err(|_| malformed())?;
                            let scalar = ScalarType::Integer(carrier);
                            values.reserve(length_usize);
                            for offset in 0..length_usize {
                                let byte = match bytes_opt {
                                    None => 0u8,
                                    Some(slice) => slice[offset],
                                };
                                let elem_path = if has_expanded {
                                    leaves[index + 1 + offset].path.clone()
                                } else {
                                    let mut path = Vec::with_capacity(leaf.path.len() + 1);
                                    path.extend_from_slice(&leaf.path);
                                    path.push(Path::FixedIndex(offset as u64));
                                    path
                                };
                                values.push(TerminalBoundaryStorageValue {
                                    path: elem_path,
                                    contents: TerminalStorageContents::Scalar {
                                        value: TerminalScalarValue::Integer {
                                            scalar_type: carrier,
                                            value: semantic_vocabulary::IntegerValue::Unsigned(
                                                u128::from(byte),
                                            ),
                                        },
                                        stored_scalar: scalar,
                                    },
                                });
                            }
                            index = if has_expanded { next_end } else { index + 1 };
                            continue;
                        }
                    }
                }
                if !has_expanded {
                    let carrier = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        8,
                    )
                    .map_err(|_| malformed())?;
                    let scalar = ScalarType::Integer(carrier);
                    let mut elem_dest = destination.clone();
                    elem_dest.path.push(StructuralPathSegment::FixedIndex(0));
                    let mut elem_path = Vec::with_capacity(leaf.path.len() + 1);
                    elem_path.extend_from_slice(&leaf.path);
                    elem_path.push(Path::FixedIndex(0));
                    for offset in 0..length_usize {
                        let offset_u64 = u64::try_from(offset).map_err(|_| malformed())?;
                        *elem_dest.path.last_mut().expect("pushed element index") =
                            StructuralPathSegment::FixedIndex(offset_u64);
                        *elem_path.last_mut().expect("pushed element path") =
                            Path::FixedIndex(offset_u64);
                        let elem_leaf = StorageLeaf {
                            path: elem_path.clone(),
                            kind: StorageLeafKind::Scalar {
                                destination: PrimitiveStorageEndpoint::Scalar(elem_dest.clone()),
                                scalar,
                                restriction: None,
                                stored_scalar: scalar,
                            },
                        };
                        capture_single_scalar_leaf(
                            execution,
                            source,
                            referent,
                            array_loan,
                            aggregate,
                            access,
                            &elem_leaf,
                            normal_qualifications,
                            source_owner,
                            &mut values,
                            capture_endpoints.then_some(&mut endpoints),
                        )?;
                    }
                }
            }
            StorageLeafKind::Opaque { .. } | StorageLeafKind::ByteField { .. } => {}
        }
        index += 1;
    }
    Ok((values, endpoints))
}

struct OwnedDirectState<'a> {
    execution: &'a TerminalExecution<'a>,
    source: PlaceId,
    referent: &'a TerminalStructuralValue,
    access: StructuralAccess,
    allow_bulk_bytes: bool,
    values: Vec<TerminalBoundaryStorageValue>,
    byte_lease: Option<build_model::accounting::EvaluationStorageLease>,
    pushed_bytes: bool,
}

impl OwnedDirectState<'_> {
    fn capture_readable_bytes(
        &mut self,
        leaf: &StorageLeaf,
        path: &[Path],
    ) -> Result<(), TerminalInterpretError> {
        let view = leaf.read_byte_view(self.execution, path, None)?;
        if let Some(account) = &self.execution.account {
            let size = u64::try_from(view.len()).map_err(|_| malformed())?;
            match &mut self.byte_lease {
                Some(lease) => lease.grow(0, size),
                None => account
                    .reserve_storage(0, size)
                    .map(|reserved| self.byte_lease = Some(reserved)),
            }
            .map_err(TerminalInterpretError::Storage)?;
        }
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(view.len()).map_err(|error| {
            TerminalInterpretError::StorageAllocationFailed {
                requested_bytes: view.len(),
                reason: error.to_string().into(),
            }
        })?;
        bytes.resize(view.len(), 0);
        view.copy_to(&mut bytes)?;
        self.values.push(TerminalBoundaryStorageValue {
            path: path.to_vec(),
            contents: TerminalStorageContents::Bytes(bytes.into()),
        });
        self.pushed_bytes = true;
        Ok(())
    }

    fn capture_scalar_leaf(
        &mut self,
        destination: PrimitiveStorageEndpoint,
        scalar: ScalarType,
        restriction: Option<StructuralFieldType>,
        stored_scalar: ScalarType,
        path: &[Path],
    ) -> Result<(), TerminalInterpretError> {
        if self.allow_bulk_bytes
            && let PrimitiveStorageEndpoint::ScalarField(cell) = &destination
            && let Some(crate::storage::scalar_storage::ScalarCell::Local(value)) =
                self.execution.scalar_field_cell(cell)?
        {
            if value.scalar_type() != scalar || !terminal_scalar_belongs_to_type(&value) {
                return Err(malformed());
            }
            if restriction
                .as_ref()
                .is_some_and(|field| !value.satisfies_field(field))
            {
                return Err(malformed());
            }
            self.values.push(TerminalBoundaryStorageValue {
                path: path.to_vec(),
                contents: TerminalStorageContents::Scalar {
                    value,
                    stored_scalar,
                },
            });
            return Ok(());
        }
        let (storage, logical, shared) = self
            .execution
            .boundary_scalar_storage(self.referent, path, scalar, self.access)
            .map_err(|error| error.in_argument_preparation("project captured host scalar"))?;
        if logical != scalar {
            return Err(malformed());
        }
        let value = self.execution.read_primitive_storage(
            self.source,
            storage.clone(),
            logical,
            logical,
            shared,
        )?;
        if restriction
            .as_ref()
            .is_some_and(|field| !value.satisfies_field(field))
        {
            return Err(malformed());
        }
        let original_restriction = self
            .execution
            .captured_scalar_restriction(&storage, self.access, None)
            .map_err(|error| error.in_argument_preparation("retain captured scalar restriction"))?;
        if original_restriction
            .as_ref()
            .is_some_and(|field| !satisfies_source_restriction(&value, field, storage.encoding))
        {
            return Err(malformed());
        }
        let resolved_stored_scalar = storage.storage_scalar().unwrap_or(stored_scalar);
        self.values.push(TerminalBoundaryStorageValue {
            path: path.to_vec(),
            contents: TerminalStorageContents::Scalar {
                value,
                stored_scalar: resolved_stored_scalar,
            },
        });
        Ok(())
    }

    fn walk_type(
        &mut self,
        root: StructuralTypeId,
        destination: &mut StructuralRuntimePlace,
        path: &mut Vec<Path>,
    ) -> Result<(), TerminalInterpretError> {
        let declaration = self.execution.structural_declaration(root)?;
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => {
                self.capture_scalar_leaf(
                    PrimitiveStorageEndpoint::Scalar(destination.clone()),
                    *scalar,
                    declaration.scalar_restriction.clone(),
                    *scalar,
                    path,
                )?;
            }
            StructuralTypeShape::AtomicCell(_) => {}
            StructuralTypeShape::Record { fields, .. } => {
                self.walk_fields(fields, destination, path, false)?;
            }
            StructuralTypeShape::FixedArray {
                length:
                    terminal_psi::ArrayExtent::Application(_)
                    | terminal_psi::ArrayExtent::Parameter { .. },
                ..
            } => return Err(TerminalInterpretError::UnclosedArrayExtent(root)),
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                let types = self.execution.structural_types();
                let scalar_array_shape = types.scalar_array_leaf_shape(root);
                if scalar_array_shape.is_some_and(|(_, count)| count == 0) {
                    if !self
                        .execution
                        .initialized_empty_scalar_array(destination, root)?
                    {
                        return Err(malformed());
                    }
                    return Ok(());
                }
                if scalar_array_shape.is_none()
                    && let Ok(plan) =
                        crate::boundary::values::AggregatePlan::new(declaration, |identity| {
                            types.get(&identity)
                        })
                    && plan.count()? == 0
                {
                    return Ok(());
                }
                let is_byte_array = types.get(element).is_some_and(|row| {
                    row.scalar_restriction.is_none()
                        && matches!(
                            row.shape,
                            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(carrier))
                                if carrier.bits() == Some(8)
                                    && !carrier.is_address()
                                    && carrier.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        )
                });
                if is_byte_array {
                    let length_usize = usize::try_from(*length).map_err(|_| malformed())?;
                    if self.allow_bulk_bytes
                        && !self
                            .execution
                            .structural_primitive_storage
                            .has_prefix(destination.opaque_identity, &destination.path)
                    {
                        let direct_bytes: Option<Option<&[u8]>> = if let Some(stored) =
                            self.execution.structural_byte_storage.get(destination)
                        {
                            if stored.structural_type != root || stored.len() != length_usize {
                                return Err(malformed());
                            }
                            stored.local_view().map(|view| Some(view.bytes()))
                        } else if let Some((zero_type, zero_len)) = self
                            .execution
                            .array_initialization
                            .zero_byte_array(&types, destination)?
                        {
                            if zero_type != root || zero_len != length_usize {
                                return Err(malformed());
                            }
                            Some(None)
                        } else {
                            None
                        };
                        if let Some(bytes_opt) = direct_bytes
                            && !bytes_opt.is_some_and(|slice| slice.len() != length_usize)
                        {
                            let carrier = semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                8,
                            )
                            .map_err(|_| malformed())?;
                            let scalar = ScalarType::Integer(carrier);
                            self.values.reserve(length_usize);
                            for offset in 0..length_usize {
                                let byte = bytes_opt.map_or(0u8, |slice| slice[offset]);
                                let mut elem_path = Vec::with_capacity(path.len() + 1);
                                elem_path.extend_from_slice(path);
                                elem_path.push(Path::FixedIndex(offset as u64));
                                self.values.push(TerminalBoundaryStorageValue {
                                    path: elem_path,
                                    contents: TerminalStorageContents::Scalar {
                                        value: TerminalScalarValue::Integer {
                                            scalar_type: carrier,
                                            value: semantic_vocabulary::IntegerValue::Unsigned(
                                                u128::from(byte),
                                            ),
                                        },
                                        stored_scalar: scalar,
                                    },
                                });
                            }
                            return Ok(());
                        }
                    }
                    let carrier = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        8,
                    )
                    .map_err(|_| malformed())?;
                    let scalar = ScalarType::Integer(carrier);
                    let saved_len = destination.path.len();
                    destination.path.push(StructuralPathSegment::FixedIndex(0));
                    path.push(Path::FixedIndex(0));
                    for offset in 0..length_usize {
                        let offset_u64 = u64::try_from(offset).map_err(|_| malformed())?;
                        *destination.path.last_mut().expect("pushed element index") =
                            StructuralPathSegment::FixedIndex(offset_u64);
                        *path.last_mut().expect("pushed element path") =
                            Path::FixedIndex(offset_u64);
                        self.capture_scalar_leaf(
                            PrimitiveStorageEndpoint::Scalar(destination.clone()),
                            scalar,
                            None,
                            scalar,
                            path,
                        )?;
                    }
                    path.pop();
                    destination.path.truncate(saved_len);
                    return Ok(());
                }
                if *length > 0 {
                    let saved_len = destination.path.len();
                    destination.path.push(StructuralPathSegment::FixedIndex(0));
                    for element_index in 0..*length {
                        path.push(Path::FixedIndex(element_index));
                        *destination.path.last_mut().expect("pushed element index") =
                            StructuralPathSegment::FixedIndex(element_index);
                        self.walk_type(*element, destination, path)?;
                        path.pop();
                    }
                    destination.path.truncate(saved_len);
                }
            }
            StructuralTypeShape::Sum { cases }
            | StructuralTypeShape::Mixed { cases, .. }
            | StructuralTypeShape::TargetSum { cases, .. } => {
                let contents = self.execution.require_case(destination)?;
                if contents.structural_type != root {
                    return Err(malformed());
                }
                let case = contents.case;
                let selected = cases
                    .iter()
                    .find(|selected| selected.id == case)
                    .ok_or(malformed())?;
                self.values.push(TerminalBoundaryStorageValue {
                    path: path.clone(),
                    contents: TerminalStorageContents::Case(case),
                });
                if let Some(fields) = declaration.shape.direct_fields() {
                    self.walk_fields(fields, destination, path, false)?;
                }
                path.push(Path::Case(case));
                self.walk_fields(&selected.fields, destination, path, true)?;
                path.pop();
            }
            StructuralTypeShape::ElementView {
                element,
                access: view_access,
            } => {
                if declaration.shape.is_shared_readable_byte_view() {
                    let leaf = StorageLeaf {
                        path: path.clone(),
                        kind: StorageLeafKind::Opaque {
                            destination: destination.clone(),
                            declaration: root,
                        },
                    };
                    self.capture_readable_bytes(&leaf, path)?;
                } else if matches!(view_access, None | Some(StructuralAccess::SharedBorrow)) {
                    let descriptor = TerminalStructuralValue {
                        opaque_identity: destination.opaque_identity,
                        structural_type: root,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        path: destination.path.clone(),
                    };
                    if let Ok(view) = self.execution.element_view_at_resolved_home(&descriptor) {
                        let element_count = view.len();
                        let saved_values = std::mem::take(&mut self.values);
                        let saved_pushed = self.pushed_bytes;
                        self.pushed_bytes = false;
                        let mut sub_path = Vec::new();
                        let walk_result = (|| -> Result<(), TerminalInterpretError> {
                            for element_index in 0..element_count {
                                let index_u64 =
                                    u64::try_from(element_index).map_err(|_| malformed())?;
                                let (collection, suffix) = view.structural_projection(
                                    &self.execution.structural_types(),
                                    &[StructuralPathSegment::FixedIndex(index_u64)],
                                    false,
                                )?;
                                let mut child_destination =
                                    StructuralRuntimePlace::from(&collection);
                                child_destination.path.extend_from_slice(&suffix);
                                sub_path.clear();
                                sub_path.push(Path::FixedIndex(index_u64));
                                self.walk_type(*element, &mut child_destination, &mut sub_path)?;
                            }
                            Ok(())
                        })();
                        let mut element_values = std::mem::replace(&mut self.values, saved_values);
                        let element_pushed = self.pushed_bytes;
                        self.pushed_bytes = saved_pushed;
                        walk_result?;
                        if element_pushed
                            && !element_values.is_sorted_by(|left, right| left.path <= right.path)
                        {
                            element_values
                                .sort_unstable_by(|left, right| left.path.cmp(&right.path));
                        }
                        self.values.push(TerminalBoundaryStorageValue {
                            path: path.clone(),
                            contents: TerminalStorageContents::Elements {
                                length: element_count,
                                values: element_values.into(),
                            },
                        });
                        self.pushed_bytes = true;
                    }
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::TypeParameter => {
                if declaration.shape.is_shared_readable_byte_view() {
                    let leaf = StorageLeaf {
                        path: path.clone(),
                        kind: StorageLeafKind::Opaque {
                            destination: destination.clone(),
                            declaration: root,
                        },
                    };
                    self.capture_readable_bytes(&leaf, path)?;
                }
            }
        }
        Ok(())
    }

    fn walk_fields(
        &mut self,
        fields: &[StructuralFieldDeclaration],
        parent: &mut StructuralRuntimePlace,
        path: &mut Vec<Path>,
        payload: bool,
    ) -> Result<(), TerminalInterpretError> {
        for field in fields {
            if field.relevance.is_erased()
                || matches!(field.field_type, StructuralFieldType::Erased { .. })
            {
                continue;
            }
            if matches!(
                field.field_type,
                StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
            ) {
                continue;
            }
            path.push(Path::Field(field.id));
            if let Some(scalar) = field.field_type.scalar_type() {
                if matches!(field.storage, Some(AuthoredFieldStorage::Fragmented(_))) {
                    return Err(malformed());
                }
                let destination = if payload {
                    StructuralScalarRuntimeField::case_payload(parent.clone(), field.id)
                } else {
                    StructuralScalarRuntimeField::member(parent.clone(), field.id)
                };
                let stored_scalar = field
                    .storage
                    .as_ref()
                    .and_then(|storage| storage.stored_scalar())
                    .unwrap_or(scalar);
                self.capture_scalar_leaf(
                    PrimitiveStorageEndpoint::ScalarField(destination),
                    scalar,
                    Some(field.field_type.clone()),
                    stored_scalar,
                    path,
                )?;
            } else if let Some(child_type) = field.field_type.as_structural() {
                let saved_len = parent.path.len();
                if payload {
                    let Some(Path::Case(case)) = path.iter().rev().nth(1) else {
                        return Err(malformed());
                    };
                    parent.path.push(StructuralPathSegment::Case(*case));
                }
                parent
                    .path
                    .push(StructuralPathSegment::Field(field.identity));
                let result = self.walk_type(child_type, parent, path);
                parent.path.truncate(saved_len);
                result?;
            } else if field
                .field_type
                .byte_sequence_carrier()
                .is_some_and(|carrier| carrier.is_shared_readable_view())
            {
                let leaf = StorageLeaf {
                    path: path.clone(),
                    kind: StorageLeafKind::ByteField {
                        parent: parent.clone(),
                        field: field.id,
                        declaration: field.field_type.clone(),
                    },
                };
                self.capture_readable_bytes(&leaf, path)?;
            }
            path.pop();
        }
        Ok(())
    }
}

/// Single-pass owned boundary capture omitting the intermediate `Vec<StorageLeaf>`.
pub(crate) fn capture_owned_direct(
    execution: &TerminalExecution,
    source: PlaceId,
    referent: &TerminalStructuralValue,
    access: StructuralAccess,
) -> Result<
    (
        Vec<TerminalBoundaryStorageValue>,
        Option<build_model::accounting::EvaluationStorageLease>,
    ),
    TerminalInterpretError,
> {
    let allow_bulk_bytes = access != StructuralAccess::MutableBorrow
        && !execution.has_reference_byte_region_for(referent.opaque_identity);
    let mut state = OwnedDirectState {
        execution,
        source,
        referent,
        access,
        allow_bulk_bytes,
        values: Vec::new(),
        byte_lease: None,
        pushed_bytes: false,
    };
    let mut destination = StructuralRuntimePlace::from(referent);
    let mut path = Vec::new();
    state.walk_type(referent.structural_type, &mut destination, &mut path)?;
    if state.pushed_bytes
        && !state
            .values
            .is_sorted_by(|left, right| left.path <= right.path)
    {
        state
            .values
            .sort_unstable_by(|left, right| left.path.cmp(&right.path));
    }
    Ok((state.values, state.byte_lease))
}
