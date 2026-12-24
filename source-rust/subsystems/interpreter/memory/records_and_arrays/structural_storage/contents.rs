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
            if !selected_path.is_some_and(|selected| selected != path.as_slice())
                && types
                    .scalar_array_leaf_shape(root)
                    .is_some_and(|(_, count)| count == 0)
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
            // A single-path selection visits at most one element and does not
            // consult `requires_erased_establishment`, so skip building a plan.
            if selected_path.is_none()
                && let Ok(plan) =
                    crate::boundary::values::AggregatePlan::new(declaration, |identity| {
                        types.get(&identity)
                    })
                && plan.count()? == 0
            {
                leaves.requires_erased_establishment |= plan.requires_erased_establishment();
                return Ok(());
            }
            if types.get(element).is_some_and(|row| matches!(row.shape, StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(carrier)) if carrier.bits() == Some(8) && !carrier.is_address() && carrier.sign() == semantic_vocabulary::IntegerSign::Unsigned)) {
                leaves.leaves.push(StorageLeaf { path: path.clone(), kind: StorageLeafKind::ByteArray { destination: destination.clone(), structural_type: root, length: *length } });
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
    let mut values = Vec::with_capacity(leaves.len());
    let mut endpoints = Vec::new();
    for leaf in leaves {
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
        let contents = match &leaf.kind {
            StorageLeafKind::Case { case, .. } => TerminalStorageContents::Case(*case),
            StorageLeafKind::Scalar {
                scalar,
                restriction,
                stored_scalar,
                ..
            } => {
                let (storage, logical, shared) =
                    scalar_storage(execution, referent, array_loan, aggregate, access, leaf)
                        .map_err(|error| {
                            error.in_argument_preparation("project captured host scalar")
                        })?;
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
                        .validate_scalar_loan_restoration(
                            &storage,
                            &restoration_owner,
                            normal_qualifications,
                        )
                        .map_err(|error| {
                            error.in_argument_preparation("preserve captured scalar source owner")
                        })?;
                }
                let value = execution.read_primitive_storage(
                    source,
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
                let original_restriction = execution
                    .captured_scalar_restriction(&storage, access, source_owner)
                    .map_err(|error| {
                        error.in_argument_preparation("retain captured scalar restriction")
                    })?;
                if original_restriction.as_ref().is_some_and(|field| {
                    !satisfies_source_restriction(&value, field, storage.encoding)
                }) {
                    return Err(malformed());
                }
                let resolved_stored_scalar = storage.storage_scalar().unwrap_or(*stored_scalar);
                endpoints.push(PinnedScalar {
                    path: leaf.path.clone(),
                    storage,
                    scalar: logical,
                    shared,
                    original: value.clone(),
                    restriction: original_restriction,
                    restoration_owner,
                });
                TerminalStorageContents::Scalar {
                    value,
                    stored_scalar: resolved_stored_scalar,
                }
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
                continue;
            }
            StorageLeafKind::Opaque { .. }
            | StorageLeafKind::ByteField { .. }
            | StorageLeafKind::ByteArray { .. } => continue,
        };
        values.push(TerminalBoundaryStorageValue {
            path: leaf.path.clone(),
            contents,
        });
    }
    Ok((values, endpoints))
}
