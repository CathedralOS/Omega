mod access;
pub(crate) mod aggregate_projection;
pub(crate) mod encoding;
mod homes;
mod operations;

/// What a `WriteOnlyPrimitiveStore` checks that depends only on the
/// program's declarations: the destination's declared root, the scalar
/// restriction its declared memberships impose at the written path, and
/// whether its byte predicates require a UTF-8 check of the result. The
/// program prepares this once per store operation. The stored value
/// itself is still checked against the restriction on every store.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PrimitiveStorePlan {
    pub(crate) root: StructuralTypeId,
    pub(crate) restriction: Option<terminal_psi::StructuralFieldType>,
    pub(crate) validates_utf8: bool,
}

/// The plan for a store to `destination` at `path` in `machine`; none
/// when the destination or its memberships are malformed.
pub(crate) fn primitive_store_plan(
    program: &crate::embedding::program::AdmittedTerminalProgram<'_>,
    machine: &terminal_psi::TerminalMachine,
    destination: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<PrimitiveStorePlan> {
    let (root, whole, projected, additional_input) = machine
        .structural_parameter(destination)
        .map(|parameter| {
            (
                parameter.structural_type,
                parameter.qualifications.as_slice(),
                parameter.projected_qualifications.as_slice(),
                parameter.additional_input_qualifications.as_slice(),
            )
        })
        .or_else(|| {
            machine
                .operations()
                .filter_map(|operation| operation.result.structural())
                .find(|result| result.place == destination)
                .map(|result| {
                    (
                        result.structural_type,
                        result.qualifications.as_slice(),
                        result.projected_qualifications.as_slice(),
                        result.additional_input_qualifications.as_slice(),
                    )
                })
        })?;
    let restriction = terminal_semantics::primitive_store_restriction(
        program.structural_types().values(),
        program.catalogs.types.structural_domains.iter(),
        root,
        whole,
        projected,
        additional_input,
        path,
    )?;
    let predicates = terminal_semantics::primitive_store_byte_predicates(
        program.structural_types().values(),
        program.catalogs.types.structural_domains.iter(),
        root,
        whole,
        projected,
        additional_input,
        path,
    )?;
    let validates_utf8 = predicates
        .predicates()
        .any(|predicate| predicate == terminal_psi::ByteSequencePredicate::ValidUtf8)
        && !predicates
            .predicates()
            .any(|predicate| predicate == terminal_psi::ByteSequencePredicate::AsciiOnly);
    Some(PrimitiveStorePlan {
        root,
        restriction,
        validates_utf8,
    })
}

use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, MachineId, PlaceId, ScalarType, StructuralPlaceKind,
    StructuralTypeId, ValueId,
};
use terminal_psi::{
    Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathSegment,
    live_field_by_id,
};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralFieldNamespace, StructuralRuntimePlace, StructuralScalarRuntimeField,
};
use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
use crate::engine::custody::resolve_structural_path_type;
use crate::engine::execution::TerminalExecution;
use crate::engine::execution::frame_field_mut;
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use terminal_psi::TerminalMachine;

pub(crate) use encoding::{scalar_fits_storage, shifted_byte_endpoint};

pub(crate) struct ObservedScalarField<'a> {
    pub(crate) carrier: TerminalStructuralValue,
    pub(crate) leaf: TerminalStructuralValue,
    pub(crate) declaration: &'a terminal_psi::StructuralFieldDeclaration,
    pub(crate) stored_type: ScalarType,
    pub(crate) cell: StructuralScalarRuntimeField,
}

pub(crate) fn scalar_field_projection(
    path: &[StructuralPathSegment],
) -> Option<(&[StructuralPathSegment], &[StructuralPathSegment])> {
    let (StructuralPathSegment::Field(_), carrier) = path.split_last()? else {
        return None;
    };
    let split = if matches!(carrier.last(), Some(StructuralPathSegment::Case(_))) {
        carrier.len() - 1
    } else {
        carrier.len()
    };
    Some(path.split_at(split))
}

#[derive(Clone, Copy)]
enum ScalarStorageObservation {
    OrdinaryReference { shared_view: bool },
    ExclusiveSnapshot,
    OwnedSnapshot,
    AtomicEvent,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct PrimitiveStorageHome {
    depth: usize,
    machine: MachineId,
    place: PlaceId,
    structural_type: StructuralTypeId,
}

impl PrimitiveStorageHome {
    pub(crate) fn captured_frame(
        depth: usize,
        machine: MachineId,
        place: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Self {
        Self {
            depth,
            machine,
            place,
            structural_type,
        }
    }
    pub(crate) fn scalar_array_frame(self) -> (usize, PlaceId, StructuralTypeId) {
        (self.depth, self.place, self.structural_type)
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) enum PrimitiveStorageEndpoint {
    CaseTagByte {
        home: StructuralRuntimePlace,
        owner: StructuralTypeId,
        index: u8,
    },
    RepresentationByte(RepresentationByte),
    Projection {
        fragments: Vec<PrimitiveStorageFragment>,
        logical: ScalarType,
        stored: ScalarType,
    },
    Scalar(StructuralRuntimePlace),
    ScalarField(StructuralScalarRuntimeField),
    ArrayElement {
        array: crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage,
        index: usize,
    },
    OwnedArrayElement {
        home: PrimitiveStorageHome,
        index: usize,
    },
    ViewByte {
        bytes: crate::storage::byte_sequences::ByteSequenceView,
        index: usize,
    },
}

#[derive(Clone)]
pub(crate) struct RepresentationByte {
    pub(crate) view: std::sync::Arc<crate::storage::element_views::ElementView>,
    pub(crate) index: usize,
}

impl PartialEq for RepresentationByte {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.view, &other.view) && self.index == other.index
    }
}
impl Eq for RepresentationByte {}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct PrimitiveStorageFragment {
    pub(crate) storage: PrimitiveStorage,
    logical: ScalarType,
    stored: ScalarType,
    pub(crate) source_bit_offset: u8,
    destination_bit_offset: u8,
    bit_length: u8,
    addressable_cell: bool,
}

impl PrimitiveStorageFragment {
    pub(crate) fn contiguous_address_endpoint(
        &self,
        observed: ScalarType,
    ) -> Option<PrimitiveStorageEndpoint> {
        let width = terminal_semantics::reference_storage_byte_width(observed)?;
        (self.addressable_cell
            && self.source_bit_offset == 0
            && self.destination_bit_offset == 0
            && u16::from(self.bit_length) == u16::from(width) * 8)
            .then(|| self.storage.endpoint.clone())
    }
}

pub(crate) enum ArrayCell {
    Frame {
        home: crate::storage::primitive_storage::PrimitiveStorageHome,
        index: usize,
    },
    Structural {
        array: StructuralRuntimePlace,
        index: usize,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct PrimitiveStorage {
    pub(crate) endpoint: PrimitiveStorageEndpoint,
    pub(crate) encoding: Option<PrimitiveStorageEncoding>,
}

/// A shared byte snapshot can still refer to an original array window.
/// Host storage bindings and address exposure resolve that window through
/// one checked endpoint, preserving the referent instead of the snapshot.
pub(crate) fn original_scalar_storage_endpoint(
    execution: &TerminalExecution<'_>,
    endpoint: &PrimitiveStorageEndpoint,
) -> Result<PrimitiveStorageEndpoint, TerminalInterpretError> {
    let PrimitiveStorageEndpoint::ViewByte { bytes, index } = endpoint else {
        return Ok(endpoint.clone());
    };
    let Some(window) = bytes.original_array() else {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "original byte-view scalar requires its captured array window",
        ));
    };
    if *index >= bytes.len() || *index >= window.length {
        return Err(malformed());
    }
    let index = window.offset.checked_add(*index).ok_or(malformed())?;
    if index >= execution.stored_byte_array_length(&window.array)? {
        return Err(malformed());
    }
    Ok(PrimitiveStorageEndpoint::ArrayElement {
        array: window.array.clone(),
        index,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PrimitiveStorageEncoding {
    pub(crate) source: ScalarType,
    pub(crate) view: ScalarType,
}

impl PrimitiveStorageEncoding {
    pub(crate) fn source_value(
        self,
        value: TerminalScalarValue,
        source: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let bits = encoding::encode(self.view, value)?;
        encoding::convert_scalar(encoding::decode(self.source, bits)?, source)
    }
}

impl PrimitiveStorage {
    pub(crate) fn canonical(endpoint: PrimitiveStorageEndpoint) -> Self {
        Self {
            endpoint,
            encoding: None,
        }
    }

    pub(crate) fn storage_scalar(&self) -> Option<ScalarType> {
        self.encoding
            .map(|encoding| encoding.view)
            .or(match &self.endpoint {
                PrimitiveStorageEndpoint::Projection { stored, .. } => Some(*stored),
                _ => None,
            })
    }
}

struct PreparedPrimitiveWrite {
    destination: PlaceId,
    endpoint: PrimitiveStorageEndpoint,
    value: TerminalScalarValue,
}

#[derive(Default)]
pub(crate) struct PrimitiveStorageWrites {
    first_write: Option<PreparedPrimitiveWrite>,
    remaining_writes: Vec<PreparedPrimitiveWrite>,
}

impl PrimitiveStorageWrites {
    pub(crate) fn stage(
        &mut self,
        execution: &TerminalExecution,
        destination: PlaceId,
        storage: PrimitiveStorage,
        scalar_type: ScalarType,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if value.scalar_type() != scalar_type || !terminal_scalar_belongs_to_type(&value) {
            return Err(malformed());
        }
        match &storage.endpoint {
            PrimitiveStorageEndpoint::Scalar(home) => {
                execution.require_guest_storage_mutation(home)?;
            }
            PrimitiveStorageEndpoint::ScalarField(field) => {
                execution.require_guest_storage_mutation(&field.parent)?;
            }
            _ => {}
        }
        if let PrimitiveStorageEndpoint::Projection {
            fragments,
            logical,
            stored,
        } = &storage.endpoint
        {
            if *logical != scalar_type {
                return Err(malformed());
            }
            return self.stage_projection(execution, destination, fragments, *stored, value);
        }
        if let Some(encoding) = storage.encoding {
            let value = if encoding.view != encoding.source {
                encoding.source_value(value, encoding.source)?
            } else {
                value
            };
            return execution.prepare_encoded_primitive(
                self,
                destination,
                &storage.endpoint,
                encoding.source,
                value,
            );
        }
        match &storage.endpoint {
            PrimitiveStorageEndpoint::OwnedArrayElement { home, index } => {
                execution.owned_array_home(home)?;
                let arrays = crate::storage_primitives::frame_fields!(
                    execution,
                    home.depth => scalar_array_values
                );
                let stored = arrays
                    .backing(&home.place)
                    .filter(|array| array.structural_type == home.structural_type)
                    .and_then(|array| array.cell(*index))
                    .ok_or(TerminalInterpretError::StructuralPrimitiveStorageMissing(
                        destination,
                    ))?;
                if stored.scalar_type() != scalar_type {
                    return Err(malformed());
                }
            }
            PrimitiveStorageEndpoint::Scalar(home) => {
                if execution
                    .primitive_cell(home)?
                    .is_some_and(|stored| stored.scalar_type() != scalar_type)
                {
                    return Err(malformed());
                }
            }
            PrimitiveStorageEndpoint::ScalarField(field) => {
                let stored = execution.scalar_field_cell(field)?.ok_or(
                    TerminalInterpretError::StructuralScalarFieldMissing {
                        source: destination,
                        field: field.field,
                    },
                )?;
                if stored.scalar_type() != scalar_type {
                    return Err(malformed());
                }
            }
            PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                let TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(byte),
                    ..
                } = value
                else {
                    return Err(malformed());
                };
                u8::try_from(byte).map_err(|_| malformed())?;
                if *index >= execution.stored_byte_array_length(array)? {
                    return Err(malformed());
                }
            }
            PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::ViewByte { .. }
            | PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::Projection { .. } => return Err(malformed()),
        }
        let write = PreparedPrimitiveWrite {
            destination,
            endpoint: storage.endpoint,
            value,
        };
        if self.first_write.is_none() {
            self.first_write = Some(write);
        } else {
            self.remaining_writes.push(write);
        }
        Ok(())
    }

    pub(crate) fn commit(
        self,
        execution: &mut TerminalExecution,
    ) -> Result<(), TerminalInterpretError> {
        for write in self.first_write.into_iter().chain(self.remaining_writes) {
            execution.commit_primitive_store(write.destination, write.endpoint, write.value)?;
        }
        Ok(())
    }
}

#[derive(Clone)]
pub(crate) struct PrimitiveLoan {
    pub(crate) storage: PrimitiveStorage,
    pub(crate) scalar_type: ScalarType,
    pub(crate) shared_view: bool,
    pub(crate) access: StructuralAccess,
    pub(crate) referent: TerminalStructuralValue,
}

pub(crate) struct ByteElementStorage {
    pub(crate) storage: PrimitiveStorage,
    pub(crate) referent: TerminalStructuralValue,
}

fn local_type(machine: &TerminalMachine, place: PlaceId) -> Option<StructuralTypeId> {
    let declaration = machine.structural_place(place)?;
    let (producer, structural_type) = declaration.kind.as_operation_result()?;
    let operation = machine.operation(producer)?;
    let result = operation.result.structural()?;
    (matches!(
        operation.kind,
        OperationKind::EstablishPrimitiveLocal { .. }
    ) && result.place == place
        && result.structural_type == structural_type
        && result.multiplicity == StructuralMultiplicity::Unrestricted
        && result.qualification_establishments.is_empty()
        && result.projected_qualifications.is_empty()
        && result.claims.is_empty())
    .then_some(structural_type)
}

pub(crate) fn scalar_reference_observation(
    stored: TerminalScalarValue,
    target: ScalarType,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    if stored.scalar_type() == target {
        return Ok(stored);
    }
    let input = crate::boundary::values::scalar_view_value(&stored)?;
    let observed =
        terminal_semantics::scalar_reference_view_value(stored.scalar_type(), target, input)
            .ok_or(malformed())?;
    crate::boundary::values::scalar_from_view(target, observed)
}
