// Construct local records and sum variants in abstract `Storage` and dispatch
// `StructuralCase` terminators by known tag or by forking over admitted arms.

use super::activation::{Bindings, Frame};
use super::storage::{Location, Storage, Stored};
use semantic_vocabulary::PlaceId;
use terminal_psi::{
    OperationKind, RecordFieldValue, StructuralCaseSuccessorEdge, StructuralPathSegment as Segment,
    StructuralTypeShape, TerminalModule,
};

fn field_contents(
    value: &RecordFieldValue,
    bindings: &Bindings,
    storage: &Storage,
) -> Option<Stored> {
    match value {
        RecordFieldValue::Uninitialized => None,
        RecordFieldValue::Scalar { value, .. } | RecordFieldValue::PendingScalar { value } => {
            Some(bindings.contents(value))
        }
        RecordFieldValue::Structural(arg) => Some(
            storage
                .locate(bindings, arg.place, &arg.path)
                .map(|location| storage.get(&location))
                .unwrap_or_default(),
        ),
    }
}

pub(super) fn establish(
    shape: &StructuralTypeShape,
    operation: &OperationKind,
    bindings: &Bindings,
    storage: &mut Storage,
) -> Option<Location> {
    match operation {
        OperationKind::EstablishRecord { fields } => {
            let root = storage.allocate(Stored::Unknown);
            let direct_fields = if fields.is_empty() {
                &[][..]
            } else {
                shape.direct_fields()?
            };
            for field in fields {
                let identity = terminal_psi::live_field_by_id(direct_fields, field.field)?.identity;
                let location = storage.project(root.clone(), &[Segment::Field(identity)])?;
                if let Some(contents) = field_contents(&field.value, bindings, storage) {
                    storage.set(&location, contents);
                }
            }
            Some(root)
        }
        OperationKind::EstablishStructuralCase {
            result_case,
            fields,
        } => {
            let root = storage.allocate(Stored::variant(*result_case));
            for (ordinal, field) in fields.iter().enumerate() {
                let path = terminal_psi::structural_case_initializer_path(
                    shape,
                    *result_case,
                    ordinal,
                    field.field,
                )?;
                let location = storage.project(root.clone(), &path)?;
                if let Some(contents) = field_contents(&field.value, bindings, storage) {
                    storage.set(&location, contents);
                }
            }
            Some(root)
        }
        OperationKind::EstablishScalarCase {
            result_case,
            fields,
        } => {
            let root = storage.allocate(Stored::variant(*result_case));
            for (ordinal, field) in fields.iter().enumerate() {
                let path = terminal_psi::structural_case_initializer_path(
                    shape,
                    *result_case,
                    ordinal,
                    field.field,
                )?;
                let location = storage.project(root.clone(), &path)?;
                storage.set(&location, bindings.contents(&field.value));
            }
            Some(root)
        }
        _ => None,
    }
}

pub(super) enum Dispatch<'m> {
    Fork(Vec<usize>),
    Selected(&'m StructuralCaseSuccessorEdge, Vec<Option<Stored>>),
}

pub(super) fn dispatch<'m>(
    module: &TerminalModule,
    frame: &Frame<'_>,
    storage: &mut Storage,
    source: PlaceId,
    path: &[Segment],
    cases: &'m [StructuralCaseSuccessorEdge],
) -> Option<Dispatch<'m>> {
    let location = storage.locate(&frame.bindings, source, path);
    let value = location
        .as_ref()
        .map_or(Stored::Unknown, |v| storage.get(v));
    let root = frame.machine.structural_place_type(source)?;
    let zero = if value.is_zero() {
        Some(
            crate::runtime_structural_path_tip(module.types.structural_types.iter(), root, path)?
                .shape
                .cases()
                .first()?
                .id,
        )
    } else {
        None
    };
    let edge = if let Some(arm) = frame.selected_arm {
        cases.get(arm)?
    } else if let Some(tag) = zero.or_else(|| value.tag()) {
        cases.iter().find(|edge| edge.case == tag)?
    } else {
        let tags = value.tags();
        let mut admitted = cases.iter().enumerate().filter_map(|(i, edge)| {
            (tags.is_empty() || tags.binary_search(&edge.case).is_ok()).then_some(i)
        });
        let first = admitted.next()?;
        if let Some(second) = admitted.next() {
            let mut arms = vec![first, second];
            arms.extend(admitted);
            return Some(Dispatch::Fork(arms));
        }
        &cases[first]
    };
    let destination = frame.machine.block(&edge.target)?;
    if edge.payload_fields.len() != destination.parameters.len() {
        return None;
    }
    let Some(location) = location else {
        // Borrowed external input or merged aliases can leave the home
        // unknown. Its checked tag still selects one of the declared edges.
        return Some(Dispatch::Selected(
            edge,
            vec![None; edge.payload_fields.len()],
        ));
    };
    storage.select_outcome(&value, edge.case);
    if value.tag() != Some(edge.case) {
        let selected = value.select_case(edge.case);
        storage.set(&location, selected);
    }
    if edge.payload_fields.is_empty() {
        return Some(Dispatch::Selected(edge, Vec::new()));
    }
    let mut payload_path = Vec::with_capacity(path.len() + 1);
    payload_path.extend_from_slice(path);
    payload_path.push(Segment::Case(edge.case));
    let payload = storage.project(location, &[Segment::Case(edge.case)])?;
    let mut fields = Vec::with_capacity(edge.payload_fields.len());
    for (&field, formal) in edge.payload_fields.iter().zip(&destination.parameters) {
        let declared = crate::projected_field_declaration(
            module.types.structural_types.iter(),
            root,
            &payload_path,
            field,
        )?;
        let field = storage.project(payload.clone(), &[Segment::Field(declared.identity)])?;
        fields.push(storage.get(&field).scalar_snapshot(formal.scalar_type));
    }
    Some(Dispatch::Selected(edge, fields))
}
