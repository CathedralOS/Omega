// Placed and origin-backed structural references, aggregate reference views, and
// entry-return loan verification in the Terminal Psi interpreter.
//
// A live reference value in the interpreter is a minted `TerminalStructuralValue`
// whose `StructuralRuntimePlace` indexes `reference_referents` to reach a
// `ReferenceReferent`. That referent carries the underlying storage view plus
// whichever backing adapters apply: a placed RAM or provider `AccessReference`,
// a scalar `PrimitiveLoan`, an array `ElementView`, a byte-sequence owner or
// shifted byte region, or an `AggregateViewRegion` recast. When a local
// operation-produced place is discarded, `discard_structural_value` records its
// last value and referent in `retired_structural_homes` (via
// `push_retired_structural_home`) so `returns.rs` can still verify
// invocation-originated returned references after the local binding ends.

// Scope boundary: static borrow checking, loan-origin admission, and type
// compatibility rules belong to the source checker and `terminal_semantics`.
// This module enforces those admitted contracts at runtime over live storage
// homes and refuses any malformed carrier, mismatched backing, or undeclared
// returned reference leaf.

// Submodules: `capture` (reference establishment, mutability upgrade, release),
// `projection` (path resolution across views and reference hops), `returns` and
// `origin_backings` (call-entry backing capture and return-origin verification),
// `entry_returns` (host-entry return backings), `aggregate_views` (byte-level
// recast translation), `placed` (RAM and provider access views), and
// `package_opening_tests`.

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
    pub(crate) placed: Option<AccessReference>, // Set when the referent is a placed RAM or provider access view.
    pub(crate) view: TerminalStructuralValue, // Backing structural value (or placed source allocation).
    pub(crate) primitive_loan: Option<crate::storage::primitive_storage::PrimitiveLoan>, // Direct scalar storage home when referencing a primitive scalar.
    pub(crate) collection_loan: Option<crate::storage::element_views::ElementView>, // Live array/slice element view backing collection projections.
    pub(crate) byte_owner: Option<crate::storage::byte_sequences::binding::ByteSequenceBinding>, // Retained byte-sequence binding for owned/borrowed byte carriers.
    pub(crate) byte_region: Option<ReferenceByteRegion>, // Shifted byte-window endpoint when viewing an aggregate over raw bytes.
    pub(crate) aggregate_view: Option<AggregateViewRegion>, // Recast sub-region when presenting backing storage as another aggregate type.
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
    pub(crate) array_loan: Option<crate::storage::element_views::ElementView>, // Active fixed-array or element-view loan along the resolved path.
    placed: Option<AccessReference>, // Placed access reference projected to the resolved presentation.
    pub(crate) value: TerminalStructuralValue, // Resolved structural value at the path tip.
    pub(crate) view_tip: Option<AggregateViewTip>, // Present when the path crossed an aggregate representation view.
    endpoint_field: Option<semantic_vocabulary::StructuralFieldId>, // Terminal inline field id when the path ends on a direct field.
    pub(crate) primitive_storage: Option<crate::storage::primitive_storage::PrimitiveStorage>, // Concrete scalar storage endpoint when the tip is a primitive scalar.
    pub(crate) collection_home: Option<crate::storage::element_views::ElementViewHome>, // Captured storage home when the tip is a fixed array inside a view.
    pub(crate) byte_region: Option<ReferenceByteRegion>, // Byte-backed element region when projecting through a RepresentationView.
}

#[derive(Clone)]
pub(crate) struct ReferenceBacking {
    // Captured from the exact declared package field named by this return origin.
    package_referent: Option<StructuralTypeId>,
    array_loan: Option<crate::storage::element_views::ElementView>,
    placed: Option<AccessReference>,
    pub(crate) value: TerminalStructuralValue, // Captured input backing value at call entry.
    aggregate_view: Option<AggregateViewRegion>,
    primitive_storage: Option<crate::storage::primitive_storage::PrimitiveStorage>,
    suffix: Vec<terminal_psi::ReferenceOriginProjection>, // Remaining origin steps (exact segments or Element wildcards) resolved at return time.
    extent: semantic_vocabulary::ReferenceOriginExtent, // Whether the returned reference must match the exact projection or any sub-region within it.
    element_view: Option<crate::storage::element_views::ElementView>,
    byte_binding: Option<crate::storage::byte_sequences::binding::ByteSequenceBinding>,
    access: StructuralAccess, // Minimum borrow authority captured from the source parameter.
}

#[derive(Clone, Default)]
pub(crate) struct ReferenceBackingRows {
    items: Vec<ReferenceBacking>, // Flat backing pool shared across all reference_sources rows.
    spans: Vec<(u32, u32)>, // (start, len) slice in `items` for each declared reference_sources entry.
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
    pub(crate) endpoint: crate::storage::primitive_storage::PrimitiveStorageEndpoint, // Base byte endpoint (already shifted by any view offset).
    pub(crate) byte_length: usize, // Exact byte span admitted for this view.
}

pub(crate) fn push_retired_structural_home(
    retired: &mut Vec<(
        PlaceId,
        TerminalStructuralValue,
        Option<Box<ReferenceReferent>>,
    )>,
    machine: Option<(
        &terminal_psi::TerminalMachine,
        crate::embedding::program::body_view::MachineBodyView<'_>,
    )>,
    place: PlaceId,
    value: TerminalStructuralValue,
    origin: Option<ReferenceReferent>,
) {
    // Only machines whose structural return declares `reference_sources` ever
    // consult `retired_structural_homes` (`memory/references/returns.rs`), and
    // only for places produced by an operation.
    if let Some((machine, body)) = machine {
        let needs_record = machine
            .result
            .structural()
            .is_some_and(|signature| !signature.reference_sources.is_empty())
            && body.producing_operation(machine, place).is_some();
        if !needs_record {
            return;
        }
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
    values: &mut crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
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
    body: crate::embedding::program::body_view::MachineBodyView<'_>,
) -> Option<TerminalStructuralValue> {
    let value = values.remove(&place)?;
    let origin = referents
        .get(&StructuralRuntimePlace::from(&value))
        .cloned();
    push_retired_structural_home(retired, Some((machine, body)), place, value.clone(), origin);
    if body
        .structural_parameter(machine, place)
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
