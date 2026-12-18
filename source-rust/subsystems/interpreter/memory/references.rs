/*
    Placed and origin-backed structural references, aggregate reference views,
    and entry-return loan verification in the Terminal Psi interpreter.

    We resolve typed reference projections to their underlying primitive, byte,
    or aggregate storage homes and check loan ancestry on return.
*/

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::custody::consume_affine_projection_if_present;
use crate::engine::custody::project_structural_value;
use crate::engine::custody::resolve_structural_path_type;
use crate::engine::custody::whole_path_discard;
use crate::engine::execution::SuspendedCall;
use crate::engine::execution::SuspendedCallResult;
use crate::engine::execution::TerminalExecution;
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::PlaceId;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::OperationResult;
use terminal_psi::StructuralAccess;
use terminal_psi::StructuralAffineDiscard;
use terminal_psi::StructuralArgument;
use terminal_psi::StructuralMultiplicity;
use terminal_psi::StructuralParameterDeclaration;
use terminal_psi::StructuralPathSegment;
use terminal_psi::StructuralTypeShape;
use terminal_psi::{Operation, StructuralResultDeclaration};

#[derive(Clone)]
pub(crate) struct ReferenceReferent {
    pub(crate) placed: Option<AccessReference>,
    pub(crate) view: TerminalStructuralValue,
    pub(crate) primitive_loan: Option<crate::storage::primitive_storage::PrimitiveLoan>,
    pub(crate) collection_loan: Option<crate::storage::element_views::ElementView>,
    pub(crate) byte_owner: Option<crate::storage::byte_sequences::binding::ByteSequenceBinding>,
    pub(crate) byte_region: Option<ReferenceByteRegion>,
    pub(crate) aggregate_view: Option<AggregateViewRegion>,
}

impl ReferenceReferent {
    pub(crate) fn from_view(view: TerminalStructuralValue) -> Self {
        Self {
            view,
            placed: None,
            primitive_loan: None,
            collection_loan: None,
            byte_owner: None,
            byte_region: None,
            aggregate_view: None,
        }
    }
}

pub(crate) struct PreparedReference {
    pub(crate) referent: ReferenceReferent,
    pub(crate) projected_qualifications: Vec<terminal_psi::StructuralPathQualification>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum AggregateViewTip {
    Aggregate {
        view: AggregateViewRegion,
        backing: StructuralTypeId,
    },
    Scalar {
        view: terminal_semantics::ReferenceStorageProjection,
        backing: terminal_semantics::ReferenceStorageProjection,
    },
    ScalarRegion {
        view: terminal_semantics::ReferenceStorageProjection,
        byte_length: u64,
    },
}

#[derive(Clone)]
pub(crate) struct ResolvedStructuralProjection {
    pub(crate) array_loan: Option<crate::storage::element_views::ElementView>,
    placed: Option<AccessReference>,
    pub(crate) value: TerminalStructuralValue,
    pub(crate) view_tip: Option<AggregateViewTip>,
    endpoint_field: Option<semantic_vocabulary::StructuralFieldId>,
    pub(crate) primitive_storage: Option<crate::storage::primitive_storage::PrimitiveStorage>,
    pub(crate) collection_home: Option<crate::storage::element_views::ElementViewHome>,
}

#[derive(Clone)]
pub(crate) struct ReferenceBacking {
    // Captured from the exact declared package field named by this return origin.
    package_referent: Option<StructuralTypeId>,
    array_loan: Option<crate::storage::element_views::ElementView>,
    placed: Option<AccessReference>,
    pub(crate) value: TerminalStructuralValue,
    aggregate_view: Option<AggregateViewRegion>,
    primitive_storage: Option<crate::storage::primitive_storage::PrimitiveStorage>,
    suffix: Vec<terminal_psi::ReferenceOriginProjection>,
    extent: semantic_vocabulary::ReferenceOriginExtent,
    element_view: Option<crate::storage::element_views::ElementView>,
    byte_binding: Option<crate::storage::byte_sequences::binding::ByteSequenceBinding>,
    access: StructuralAccess,
}

#[derive(Clone, Default)]
pub(crate) struct ReferenceBackingRows {
    items: Vec<ReferenceBacking>,
    spans: Vec<(u32, u32)>,
}

impl ReferenceBackingRows {
    pub(crate) fn with_row_capacity(row_count: usize) -> Self {
        Self {
            items: Vec::with_capacity(row_count),
            spans: Vec::with_capacity(row_count),
        }
    }

    pub(crate) fn row_count(&self) -> usize {
        self.spans.len()
    }

    pub(crate) fn row(&self, index: usize) -> &[ReferenceBacking] {
        let (start, len) = self.spans[index];
        let start = start as usize;
        &self.items[start..start + len as usize]
    }

    pub(crate) fn all_items(&self) -> &[ReferenceBacking] {
        &self.items
    }

    pub(crate) fn begin_row(&self) -> usize {
        self.items.len()
    }

    pub(crate) fn push_item(&mut self, item: ReferenceBacking) {
        self.items.push(item);
    }

    pub(crate) fn finish_row(&mut self, start: usize) {
        let len = self.items.len() - start;
        let start = u32::try_from(start).expect("ReferenceBackingRows offset fits in u32");
        let len = u32::try_from(len).expect("ReferenceBackingRows length fits in u32");
        self.spans.push((start, len));
    }
}

pub(crate) mod aggregate_views;
mod capture;
pub(crate) mod entry_returns;
pub(crate) mod origin_backings;
#[cfg(test)]
mod package_opening_tests;
#[path = "references/placed/placed.rs"]
pub(crate) mod placed;
mod projection;
mod returns;

pub(crate) use aggregate_views::{
    AggregateBacking, AggregateViewRegion, backing_scalar_path, scalar_storage_fragments,
    translate_aggregate_view_field, translate_aggregate_view_path,
};
pub(crate) use entry_returns::EntryReferenceBackings;
pub(crate) use placed::AccessReference;
pub(crate) use terminal_psi::structural_access_covers as access_covers;

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ReferenceByteRegion {
    pub(crate) endpoint: crate::storage::primitive_storage::PrimitiveStorageEndpoint,
    pub(crate) byte_length: usize,
}

pub(crate) fn push_retired_structural_home(
    retired: &mut Vec<(
        PlaceId,
        TerminalStructuralValue,
        Option<Box<ReferenceReferent>>,
    )>,
    machine: Option<&terminal_psi::TerminalMachine>,
    place: PlaceId,
    value: TerminalStructuralValue,
    origin: Option<ReferenceReferent>,
) {
    // Only machines with a structural result ever consult `retired_structural_homes`
    // (`memory/references/returns.rs`), and only for places produced by an operation.
    if machine.is_some_and(|machine| {
        machine.result.structural().is_none() || machine.producing_operation(place).is_none()
    }) {
        return;
    }
    let boxed = origin.map(Box::new);
    if let Some((_, existing_value, existing_origin)) =
        retired.iter_mut().find(|(p, _, _)| *p == place)
    {
        *existing_value = value;
        *existing_origin = boxed;
        return;
    }
    retired.push((place, value, boxed));
}

pub(crate) fn discard_structural_value(
    values: &mut RuntimeRows<PlaceId, TerminalStructuralValue>,
    referents: &mut RuntimeRows<StructuralRuntimePlace, ReferenceReferent>,
    element_views: &mut RuntimeRows<
        StructuralRuntimePlace,
        crate::storage::element_views::ElementView,
    >,
    retired: &mut Vec<(
        PlaceId,
        TerminalStructuralValue,
        Option<Box<ReferenceReferent>>,
    )>,
    place: PlaceId,
    machine: &terminal_psi::TerminalMachine,
) -> Option<TerminalStructuralValue> {
    let value = values.remove(&place)?;
    let origin = referents
        .get(&StructuralRuntimePlace::from(&value))
        .cloned();
    push_retired_structural_home(retired, Some(machine), place, value.clone(), origin);
    if machine
        .structural_parameter(place)
        .is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
    {
        return Some(value);
    }
    referents.retain(|carrier, _| {
        carrier.opaque_identity != value.opaque_identity || !carrier.path.starts_with(&value.path)
    });
    element_views.retain(|carrier, _| {
        carrier.opaque_identity != value.opaque_identity || !carrier.path.starts_with(&value.path)
    });
    Some(value)
}
