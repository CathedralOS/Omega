// Executes compiler-owned `core/memory/resident.omg` single-cell residency,
// pinned in-place lifecycle, non-moving views, scoped stack backing, and bulk
// slice/zero-init/adopt/retire/relocate primitives in the Terminal Psi
// interpreter over unified `ProviderStorageSlot::CoreBacking` storage.

use super::value_image::{decoding::DecodePlans, geometry::ImageGeometry};
use super::windowed_sequence::PlainElementSequence;
use std::sync::Arc;

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
    TerminalStructuralValue,
};
use crate::engine::custody::{bind_result_claim, complete_claims, whole_path_discard};
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::element_views::ElementView;
use crate::storage::element_views::representation::RepresentationView;
use crate::storage::flat_ordered_map::FlatOrderedMap;
use crate::storage::primitive_storage::{
    PrimitiveLoan, PrimitiveStorage, PrimitiveStorageEndpoint, RepresentationByte,
};
use crate::storage::record::storage::ConstructorStorage;
use crate::storage::reference::{ReferenceByteRegion, ReferenceReferent};
use crate::storage::runtime_rows::RuntimeRows;
use crate::storage_providers::{ProviderBytes, ProviderStorageSlot};
use language_core::sealed_intrinsics::CoreResidentOperation;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarType, StructuralFieldId,
    StructuralTypeId,
};
use terminal_psi::{
    BoundaryMachineDeclaration, ByteSequenceCarrier, Operation, OperationKind, StructuralAccess,
    StructuralFieldType, StructuralMultiplicity, StructuralOperationResult, StructuralPathSegment,
    StructuralTypeShape,
};
use terminal_semantics::{RepresentationElementLayout, RepresentationScalarLeaf};

const STACK_REGION_BASE_START: u64 = 0x4000_0000;
const STACK_REGION_ALIGN: u64 = 4096;

pub(crate) enum CoreResidentPayload {
    Structural {
        value: TerminalStructuralValue,
        structural_type: StructuralTypeId,
    },
    Scalar {
        home: StructuralRuntimePlace,
        scalar_type: ScalarType,
    },
}

impl CoreResidentPayload {
    fn identity(&self) -> u64 {
        match self {
            Self::Structural { value, .. } => value.opaque_identity,
            Self::Scalar { home, .. } => home.opaque_identity,
        }
    }

    fn element(
        &self,
        type_id: StructuralTypeId,
    ) -> Result<&TerminalStructuralValue, TerminalInterpretError> {
        let Self::Structural {
            value,
            structural_type,
        } = self
        else {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "core resident borrow_slice expected structural cell payload",
            ));
        };
        if *structural_type != type_id {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "core resident borrow_slice cell type mismatch",
            ));
        }
        if !value.path.is_empty()
            || !value.qualifications.is_empty()
            || !value.projected_qualifications.is_empty()
        {
            return Err(malformed());
        }
        Ok(value)
    }
}

pub(crate) struct CoreBackingRegion {
    pub(crate) base: u64,
    pub(crate) byte_length: u64,
    pub(crate) allocation: arena::Handle<ProviderStorageSlot>,
    pub(crate) is_stack: bool,
}

pub(crate) struct CoreResidentStorage {
    next_stack_base: u64,
    regions: Vec<CoreBackingRegion>,
    cells: FlatOrderedMap<u64, CoreResidentPayload>,
    plans: DecodePlans,
    transfers: std::collections::VecDeque<(u64, bool)>,
}

impl Default for CoreResidentStorage {
    fn default() -> Self {
        Self {
            next_stack_base: STACK_REGION_BASE_START,
            regions: Vec::new(),
            cells: FlatOrderedMap::new(),
            plans: DecodePlans::default(),
            transfers: Default::default(),
        }
    }
}

impl CoreResidentStorage {
    pub(crate) fn has_elements(&self) -> bool {
        !self.regions.is_empty() || !self.cells.is_empty()
    }

    #[inline(always)]
    pub(crate) fn has_ownership_transfers(&self) -> bool {
        !self.transfers.is_empty()
    }

    // Relocation changes addresses but keeps exactly the same owners.
    pub(crate) fn ownership_transfers(&mut self) -> impl Iterator<Item = (u64, bool)> + '_ {
        self.transfers.drain(..)
    }

    fn reserve_stack_base(&mut self, byte_length: u64) -> Option<u64> {
        let base = self.next_stack_base;
        let span = byte_length.max(16);
        let aligned = span.checked_add(STACK_REGION_ALIGN - 1)? & !(STACK_REGION_ALIGN - 1);
        self.next_stack_base = base.checked_add(aligned)?;
        Some(base)
    }

    fn find_region(
        &self,
        address: u64,
        byte_length: u64,
    ) -> Option<(arena::Handle<ProviderStorageSlot>, usize)> {
        let end = address.checked_add(byte_length)?;
        for region in &self.regions {
            let region_end = region.base.checked_add(region.byte_length)?;
            if address >= region.base && end <= region_end {
                let offset = usize::try_from(address - region.base).ok()?;
                return Some((region.allocation, offset));
            }
        }
        None
    }

    pub(crate) fn insert_cell(
        &mut self,
        address: u64,
        payload: CoreResidentPayload,
    ) -> Result<(), TerminalInterpretError> {
        let id = payload.identity();
        self.cells.insert_vacant(
            address,
            payload,
            || {
                TerminalInterpretError::ContentTransformationMismatch(
                    "core resident address is already occupied",
                )
            },
            || Ok(()),
        )?;
        self.transfers.push_back((id, true));
        Ok(())
    }

    fn get_cell(&self, address: u64) -> Option<&CoreResidentPayload> {
        self.cells.get(&address)
    }

    fn take_cell(&mut self, address: u64) -> Option<CoreResidentPayload> {
        let cell = self.cells.remove(&address)?;
        self.transfers.push_back((cell.identity(), false));
        Some(cell)
    }

    fn occupied(&self, base: u64, end: u64) -> bool {
        self.cells.range(base..end).next().is_some()
    }

    // The caller has checked both endpoints and disjointness before copying bytes.
    fn rebase_cells(&mut self, base: u64, end: u64, destination: u64) {
        let addresses: Vec<_> = self
            .cells
            .range(base..end)
            .map(|(&address, _)| address)
            .collect();
        for address in addresses {
            if let Some(payload) = self.cells.remove(&address) {
                self.cells.insert(destination + (address - base), payload);
            }
        }
    }

    pub(crate) fn clear_cells_in_range(
        &mut self,
        base: u64,
        byte_length: u64,
    ) -> Result<(), TerminalInterpretError> {
        let end = base.checked_add(byte_length).ok_or(malformed())?;
        self.cells.remove_matching_in_range(base..end, |_, cell| {
            self.transfers.push_back((cell.identity(), false));
            true
        });
        Ok(())
    }
}

fn scalar_as_u64(value: &TerminalScalarValue) -> Result<u64, TerminalInterpretError> {
    match value {
        TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(v),
            ..
        } => u64::try_from(*v).map_err(|_| malformed()),
        TerminalScalarValue::Integer {
            value: IntegerValue::Signed(v),
            ..
        } => u64::try_from(*v).map_err(|_| malformed()),
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(..)
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => Err(malformed()),
    }
}

fn address_scalar(value: u64) -> TerminalScalarValue {
    TerminalScalarValue::Integer {
        scalar_type: IntegerType::address(64).expect("64-bit address"),
        value: IntegerValue::Unsigned(u128::from(value)),
    }
}

fn u8_byte_layout() -> Result<RepresentationElementLayout, TerminalInterpretError> {
    let byte_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?);
    Ok(RepresentationElementLayout {
        size: 1,
        alignment: 1,
        leaves: vec![RepresentationScalarLeaf {
            path: Vec::new(),
            offset: 0,
            scalar_type: byte_type,
        }],
    })
}

fn scalar_representation_layout(scalar_type: ScalarType) -> Option<RepresentationElementLayout> {
    let width = match scalar_type {
        ScalarType::Integer(integer) => match integer.bits() {
            Some(8) => 1_u64,
            Some(16) => 2_u64,
            Some(32) => 4_u64,
            Some(64) => 8_u64,
            _ => return None,
        },
        ScalarType::IeeeFloat(float) => match float {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => 4_u64,
            semantic_vocabulary::IeeeFloatFormat::Binary64 => 8_u64,
        },
        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {
            return None;
        }
    };
    Some(RepresentationElementLayout {
        size: width,
        alignment: width,
        leaves: vec![RepresentationScalarLeaf {
            path: Vec::new(),
            offset: 0,
            scalar_type,
        }],
    })
}

impl TerminalExecution<'_> {
    fn structural_representation_layout(
        &self,
        structural_type: StructuralTypeId,
    ) -> Option<RepresentationElementLayout> {
        let layout = terminal_semantics::representation_element_layout(
            self.structural_types(),
            structural_type,
        )?;
        (layout.size > 0
            && layout
                .leaves
                .iter()
                .all(|leaf| scalar_representation_layout(leaf.scalar_type).is_some()))
        .then_some(layout)
    }

    fn ensure_core_backing_region(
        &mut self,
        address: u64,
        byte_length: u64,
    ) -> Result<(arena::Handle<ProviderStorageSlot>, usize), TerminalInterpretError> {
        if let Some(found) = self.core_residents.find_region(address, byte_length) {
            return Ok(found);
        }
        let end = address.checked_add(byte_length).ok_or(malformed())?;
        let mut merged_start = address;
        let mut merged_end = end;
        let mut overlapping_indices = Vec::new();
        for (index, region) in self.core_residents.regions.iter().enumerate() {
            let region_end = region
                .base
                .checked_add(region.byte_length)
                .ok_or(malformed())?;
            if address < region_end && region.base < end {
                if region.is_stack {
                    return Err(TerminalInterpretError::ContentTransformationMismatch(
                        "core resident access exceeds its stack backing region",
                    ));
                }
                merged_start = merged_start.min(region.base);
                merged_end = merged_end.max(region_end);
                overlapping_indices.push(index);
            }
        }
        let total_len = merged_end.checked_sub(merged_start).ok_or(malformed())?;
        let total_len_usize = usize::try_from(total_len).map_err(|_| malformed())?;
        let mut buffer = vec![0_u8; total_len_usize];
        for &index in &overlapping_indices {
            let region = &self.core_residents.regions[index];
            let destination_offset =
                usize::try_from(region.base - merged_start).map_err(|_| malformed())?;
            let copy_len = usize::try_from(region.byte_length).map_err(|_| malformed())?;
            let provider_bytes = self
                .provider_storage
                .allocations
                .get(region.allocation)
                .bytes()
                .ok_or(malformed())?;
            let guard = provider_bytes
                .read()
                .map_err(TerminalInterpretError::ResidentStorage)?;
            let source_slice = guard.get(..copy_len).ok_or(malformed())?;
            buffer[destination_offset..destination_offset + copy_len].copy_from_slice(source_slice);
        }
        for index in overlapping_indices.into_iter().rev() {
            let removed = self.core_residents.regions.swap_remove(index);
            *self
                .provider_storage
                .allocations
                .get_mut(removed.allocation) = ProviderStorageSlot::Empty;
            self.provider_storage.allocations.free(removed.allocation);
        }
        let allocation =
            self.provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned(buffer),
                });
        self.core_residents.regions.push(CoreBackingRegion {
            base: merged_start,
            byte_length: total_len,
            allocation,
            is_stack: false,
        });
        let offset = usize::try_from(address - merged_start).map_err(|_| malformed())?;
        Ok((allocation, offset))
    }

    fn make_byte_region_referent(
        &mut self,
        allocation: arena::Handle<ProviderStorageSlot>,
        offset: usize,
        byte_length: usize,
        access: StructuralAccess,
        referent_type: StructuralTypeId,
        owner_place: PlaceId,
    ) -> Result<ReferenceReferent, TerminalInterpretError> {
        let mut cursor = self.local_structural_identities.cursor();
        let dummy_view = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            referent_type,
            Vec::new(),
        );
        self.local_structural_identities.commit_cursor(cursor);
        let rep = RepresentationView::of_provider_bytes(
            allocation,
            offset,
            byte_length,
            u8_byte_layout()?,
        )?;
        let byte_view = ElementView::representation(rep, dummy_view.clone(), access, owner_place);
        let region = ReferenceByteRegion {
            endpoint: PrimitiveStorageEndpoint::RepresentationByte(RepresentationByte {
                view: Arc::new(byte_view),
                index: 0,
            }),
            byte_length,
        };
        if matches!(
            self.structural_declaration(referent_type)?.shape,
            StructuralTypeShape::PrimitiveScalar(_)
        ) {
            let (storage, scalar_type) =
                self.captured_byte_region_access(&dummy_view, &region, &[])?;
            Ok(ReferenceReferent {
                placed: None,
                view: dummy_view.clone(),
                primitive_loan: Some(PrimitiveLoan {
                    storage,
                    scalar_type,
                    shared_view: access == StructuralAccess::SharedBorrow,
                    access,
                    referent: dummy_view,
                }),
                collection_loan: None,
                byte_owner: None,
                byte_region: None,
                aggregate_view: None,
            })
        } else {
            Ok(ReferenceReferent {
                placed: None,
                view: dummy_view,
                primitive_loan: None,
                collection_loan: None,
                byte_owner: None,
                byte_region: Some(region),
                aggregate_view: None,
            })
        }
    }

    pub(crate) fn execute_core_resident(
        &mut self,
        operation: &Operation,
        resident_op: CoreResidentOperation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        match resident_op {
            CoreResidentOperation::Initialize | CoreResidentOperation::InitializePinned => {
                self.core_resident_initialize(operation, boundary)
            }
            CoreResidentOperation::MoveOut | CoreResidentOperation::DestroyTake => {
                self.core_resident_move_out(operation, boundary)
            }
            CoreResidentOperation::BorrowShared => {
                self.core_resident_borrow(operation, StructuralAccess::SharedBorrow)
            }
            CoreResidentOperation::BorrowMut => {
                self.core_resident_borrow(operation, StructuralAccess::MutableBorrow)
            }
            CoreResidentOperation::BorrowPinnedMut => {
                self.core_resident_borrow_pinned_mut(operation)
            }
            CoreResidentOperation::PinnedAsRef => self.core_resident_pinned_as_ref(operation),
            CoreResidentOperation::StackBackingOpen => {
                self.core_resident_stack_backing_open(operation)
            }
            CoreResidentOperation::StackBackingClose => {
                self.core_resident_stack_backing_close(operation)
            }
            CoreResidentOperation::BorrowSlice => {
                self.core_resident_borrow_slice(operation, StructuralAccess::SharedBorrow)
            }
            CoreResidentOperation::BorrowSliceMut => {
                self.core_resident_borrow_slice(operation, StructuralAccess::MutableBorrow)
            }
            CoreResidentOperation::AdoptZeroed => self.core_resident_adopt_zeroed(operation),
            CoreResidentOperation::ZeroInitialize => self.core_resident_zero_initialize(operation),
            CoreResidentOperation::RetirePlain => self.core_resident_retire_plain(operation),
            CoreResidentOperation::Relocate => self.core_resident_relocate(operation),
        }
    }

    pub(crate) fn execute_core_resident_pinned_field_mut(
        &mut self,
        operation: &Operation,
        owner: StructuralTypeId,
        field: StructuralFieldId,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        if !arguments.is_empty() || !completion_receipts.is_empty() {
            return Err(malformed());
        }
        let [pinned_arg, field_info_arg] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let pinned_val =
            self.resolve_live_projection(pinned_arg.place, &pinned_arg.path, pinned_arg.access)?;
        let address = self.read_pinned_mut_address(&pinned_val)?;
        let result = operation.result.structural().ok_or(malformed())?;
        let (referent_type, result_access) = self.reference_contract(result.structural_type)?;
        if result_access != StructuralAccess::MutableBorrow {
            return Err(malformed());
        }
        let referent = if let Some(cell) = self.core_residents.get_cell(address) {
            let CoreResidentPayload::Structural {
                value: resident_value,
                structural_type: value_type,
                ..
            } = cell
            else {
                return Err(malformed());
            };
            let resident_value = resident_value.clone();
            let value_type = *value_type;
            let value_declaration = self.structural_declaration(value_type)?.clone();
            let field_declaration = value_declaration
                .shape
                .fields()
                .find(|decl| decl.id == field && !decl.relevance.is_erased())
                .ok_or(malformed())?
                .clone();
            match &field_declaration.field_type {
                StructuralFieldType::Scalar(scalar_type) => {
                    let home = StructuralRuntimePlace::from(&resident_value);
                    let field_ref = StructuralScalarRuntimeField::member(home, field);
                    let mut ref_view = resident_value.clone();
                    ref_view
                        .path
                        .push(StructuralPathSegment::Field(field_declaration.identity));
                    ref_view.structural_type = referent_type;
                    ReferenceReferent {
                        placed: None,
                        view: ref_view.clone(),
                        primitive_loan: Some(PrimitiveLoan {
                            storage: PrimitiveStorage::canonical(
                                PrimitiveStorageEndpoint::ScalarField(field_ref),
                            ),
                            scalar_type: *scalar_type,
                            shared_view: false,
                            access: StructuralAccess::MutableBorrow,
                            referent: ref_view,
                        }),
                        collection_loan: None,
                        byte_owner: None,
                        byte_region: None,
                        aggregate_view: None,
                    }
                }
                StructuralFieldType::Structural(field_struct_ty) => {
                    if *field_struct_ty != referent_type {
                        return Err(malformed());
                    }
                    let mut projected = resident_value.clone();
                    projected
                        .path
                        .push(StructuralPathSegment::Field(field_declaration.identity));
                    projected.structural_type = *field_struct_ty;
                    ReferenceReferent::from_view(projected)
                }
                StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => return Err(malformed()),
            }
        } else {
            let owner_declaration = self.structural_declaration(owner)?.clone();
            let field_declaration = owner_declaration
                .shape
                .fields()
                .find(|decl| decl.id == field && !decl.relevance.is_erased())
                .ok_or(malformed())?;
            let geometry = terminal_semantics::reference_storage_region(
                self.structural_types(),
                owner,
                &[StructuralPathSegment::Field(field_declaration.identity)],
            )
            .ok_or(TerminalInterpretError::ContentTransformationMismatch(
                "pinned_field_mut found no live Resident or byte geometry at address",
            ))?;
            let field_address = address
                .checked_add(geometry.byte_offset)
                .ok_or(malformed())?;
            let field_len_usize = usize::try_from(geometry.byte_length).map_err(|_| malformed())?;
            let (allocation, offset) =
                self.ensure_core_backing_region(field_address, geometry.byte_length)?;
            self.make_byte_region_referent(
                allocation,
                offset,
                field_len_usize,
                StructuralAccess::MutableBorrow,
                referent_type,
                pinned_arg.place,
            )?
        };
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(field_info_arg, &mut frontier, &mut consumed)? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let retirement =
            self.prepare_constructor_operands(frontier, &consumed, self.live_claims.clone())?;
        retirement.commit(self)?;
        self.install_core_resident_reference(result, referent)
    }

    fn read_pinned_mut_address(
        &self,
        pinned: &TerminalStructuralValue,
    ) -> Result<u64, TerminalInterpretError> {
        let declaration = self.structural_declaration(pinned.structural_type)?;
        let address_field = declaration
            .shape
            .fields()
            .find(|field| !field.relevance.is_erased())
            .ok_or(malformed())?
            .id;
        let home = StructuralRuntimePlace::from(pinned);
        let value = self
            .scalar_field_contents(&StructuralScalarRuntimeField::member(home, address_field))?
            .ok_or(malformed())?;
        scalar_as_u64(&value)
    }

    pub(crate) fn install_core_resident_reference(
        &mut self,
        result: &StructuralOperationResult,
        referent: ReferenceReferent,
    ) -> Result<(), TerminalInterpretError> {
        if self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
            || !result.qualifications.is_empty()
            || !result.claims.is_empty()
        {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let mut carrier = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            Vec::new(),
        );
        carrier.projected_qualifications = result.projected_qualifications.to_vec();
        let mut ref_row = RuntimeRows::from_rows(
            self.account.as_ref(),
            [(StructuralRuntimePlace::from(&carrier), referent)],
        )?;
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, carrier)],
        )?;
        self.reference_referents.validate_append(&ref_row)?;
        self.structural_values.validate_append(&value_row)?;
        self.reference_referents.append(&mut ref_row)?;
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        if result.multiplicity == StructuralMultiplicity::Affine {
            self.live_affine_frontier
                .insert(whole_path_discard(result.place, result.structural_type));
        }
        Ok(())
    }

    fn core_resident_initialize(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let addr_id = arguments.first().ok_or(malformed())?;
        let addr_value = self.values.get(addr_id).ok_or(malformed())?;
        let addr = scalar_as_u64(addr_value)?;

        // Determine whether `Value` is a scalar (`[runtime_addr, value, addr, length]`)
        // or a structural value (`[runtime_addr, addr, length]`, structural args: `[region, value, (active)?]`).
        let is_scalar_value = arguments.len() == 4;
        if !is_scalar_value && arguments.len() != 3 {
            return Err(malformed());
        }
        let region_arg = structural_arguments.first().ok_or(malformed())?;
        let mut identity_cursor = self.local_structural_identities.cursor();

        // Prepare either direct byte-backed storage (for byte-representable
        // values so bulk `borrow_slice` / `relocate` share the same bytes) or
        // cell-table fallback (for linear/erased/sum/bool/ZST values).
        enum PendingWrite {
            Bytes {
                layout: RepresentationElementLayout,
                leaves: Vec<(Vec<StructuralPathSegment>, TerminalScalarValue)>,
            },
            Cell(CoreResidentPayload),
        }

        let (pending_write, value_arg_opt) = if is_scalar_value {
            let scalar_val = self.values.get(&arguments[1]).ok_or(malformed())?.clone();
            let scalar_type = scalar_val.scalar_type();
            if let Some(layout) = scalar_representation_layout(scalar_type) {
                (
                    PendingWrite::Bytes {
                        layout,
                        leaves: vec![(Vec::new(), scalar_val)],
                    },
                    None,
                )
            } else {
                let home_id = self
                    .local_structural_identities
                    .allocate_staged(&mut identity_cursor)?;
                let home = StructuralRuntimePlace {
                    opaque_identity: home_id,
                    path: Vec::new(),
                };
                self.structural_primitive_storage.insert_cell(
                    home.clone(),
                    crate::storage::scalar_storage::ScalarCell::Local(scalar_val),
                )?;
                (
                    PendingWrite::Cell(CoreResidentPayload::Scalar { home, scalar_type }),
                    None,
                )
            }
        } else {
            let value_arg = structural_arguments.get(1).ok_or(malformed())?;
            let value_param = boundary.structural_parameters.get(1).ok_or(malformed())?;
            if let Some(layout) = self.structural_representation_layout(value_param.structural_type)
            {
                let mut leaves = Vec::with_capacity(layout.leaves.len());
                for leaf in &layout.leaves {
                    let mut full_path = value_arg.path.clone();
                    full_path.extend_from_slice(&leaf.path);
                    let scalar =
                        self.read_primitive_place(value_arg.place, &full_path, leaf.scalar_type)?;
                    leaves.push((leaf.path.clone(), scalar));
                }
                (PendingWrite::Bytes { layout, leaves }, Some(value_arg))
            } else {
                let staged = self.stage_owned_value(
                    value_arg,
                    value_param.structural_type,
                    value_param.multiplicity,
                    &mut identity_cursor,
                )?;
                let stored_value = staged.value;
                staged.storage.publish(self)?;
                (
                    PendingWrite::Cell(CoreResidentPayload::Structural {
                        value: stored_value,
                        structural_type: value_param.structural_type,
                    }),
                    Some(value_arg),
                )
            }
        };

        // Complete consumed claims (region + optional owned value) and bind result Resident claim.
        let mut claims =
            complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        for binding in &result.claims {
            bind_result_claim(&mut claims, binding, result)?;
        }

        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(region_arg, &mut frontier, &mut consumed)? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        if let Some(value_arg) = value_arg_opt
            && !self.stage_constructor_operand(value_arg, &mut frontier, &mut consumed)?
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }

        let mut res_value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        res_value.qualifications = result.qualifications.to_vec();
        res_value.projected_qualifications = result.projected_qualifications.to_vec();
        let storage = ConstructorStorage::new(self.account.as_ref());
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &res_value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        match pending_write {
            PendingWrite::Bytes { layout, leaves } => {
                let byte_size = layout.size;
                let byte_size_usize = usize::try_from(byte_size).map_err(|_| malformed())?;
                self.core_residents.clear_cells_in_range(addr, byte_size)?;
                let (allocation, offset) = self.ensure_core_backing_region(addr, byte_size)?;
                let rep = RepresentationView::of_provider_bytes(
                    allocation,
                    offset,
                    byte_size_usize,
                    layout,
                )?;
                let write_view = ElementView::representation(
                    rep,
                    res_value.clone(),
                    StructuralAccess::MutableBorrow,
                    result.place,
                );
                for (path, scalar) in leaves {
                    self.write_representation_element(&write_view, 0, &path, scalar)?;
                }
            }
            PendingWrite::Cell(payload) => {
                self.core_residents.insert_cell(addr, payload)?;
            }
        }
        self.structural_values.insert(result.place, res_value)?;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }

    fn core_resident_move_out(
        &mut self,
        operation: &Operation,
        _boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let [addr_id, _, _] = arguments.as_slice() else {
            return Err(malformed());
        };
        let address = scalar_as_u64(self.values.get(addr_id).ok_or(malformed())?)?;
        let resident_argument = structural_arguments.first().ok_or(malformed())?;

        let result_declaration = self.structural_declaration(result.structural_type)?.clone();
        let value_field = result_declaration
            .shape
            .fields()
            .find(|field| !field.relevance.is_erased())
            .ok_or(malformed())?
            .clone();

        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut out_value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        out_value.qualifications = result.qualifications.to_vec();
        out_value.projected_qualifications = result.projected_qualifications.to_vec();
        let out_home = StructuralRuntimePlace::from(&out_value);

        let mut storage = ConstructorStorage::new(self.account.as_ref());
        if let Some(cell) = self.core_residents.take_cell(address) {
            match cell {
                CoreResidentPayload::Scalar { home, .. } => {
                    let scalar_val = self.primitive_cell(&home)?.ok_or(malformed())?.read()?;
                    let field_endpoint = PrimitiveStorageEndpoint::ScalarField(
                        StructuralScalarRuntimeField::member(out_home, value_field.id),
                    );
                    storage.stage_scalar_endpoint(&field_endpoint, scalar_val)?;
                }
                CoreResidentPayload::Structural { value: stored, .. } => {
                    let mut field_dest = out_home;
                    field_dest
                        .path
                        .push(StructuralPathSegment::Field(value_field.identity));
                    let stored_place = StructuralRuntimePlace::from(&stored);
                    storage.stage_subtree(self, &stored_place, &field_dest, true)?;
                }
            }
        } else {
            match &value_field.field_type {
                StructuralFieldType::Scalar(scalar_type) => {
                    let layout = scalar_representation_layout(*scalar_type).ok_or(
                        TerminalInterpretError::ContentTransformationMismatch(
                            "move_out / destroy_in_place found no live Resident at address",
                        ),
                    )?;
                    let byte_size_usize = usize::try_from(layout.size).map_err(|_| malformed())?;
                    let (allocation, offset) =
                        self.ensure_core_backing_region(address, layout.size)?;
                    let rep = RepresentationView::of_provider_bytes(
                        allocation,
                        offset,
                        byte_size_usize,
                        layout,
                    )?;
                    let read_view = ElementView::representation(
                        rep,
                        out_value.clone(),
                        StructuralAccess::SharedBorrow,
                        resident_argument.place,
                    );
                    let scalar_val =
                        self.read_representation_element(&read_view, 0, &[], *scalar_type)?;
                    let field_endpoint = PrimitiveStorageEndpoint::ScalarField(
                        StructuralScalarRuntimeField::member(out_home, value_field.id),
                    );
                    storage.stage_scalar_endpoint(&field_endpoint, scalar_val)?;
                }
                StructuralFieldType::Structural(value_struct_ty) => {
                    if let Some(layout) = self.structural_representation_layout(*value_struct_ty) {
                        let byte_size_usize =
                            usize::try_from(layout.size).map_err(|_| malformed())?;
                        let (allocation, offset) =
                            self.ensure_core_backing_region(address, layout.size)?;
                        let rep = RepresentationView::of_provider_bytes(
                            allocation,
                            offset,
                            byte_size_usize,
                            layout,
                        )?;
                        let read_view = ElementView::representation(
                            rep,
                            out_value.clone(),
                            StructuralAccess::SharedBorrow,
                            resident_argument.place,
                        );
                        let types = self.structural_types();
                        let decoded_leaves: Vec<(Vec<StructuralPathSegment>, TerminalScalarValue)> =
                            self.representation_element_leaves(&read_view, 0)?
                                .map(|leaf| leaf.map(|(path, scalar)| (path.to_vec(), scalar)))
                                .collect::<Result<_, _>>()?;
                        for (leaf_path, scalar) in decoded_leaves {
                            let mut full_path = Vec::with_capacity(leaf_path.len() + 1);
                            full_path.push(StructuralPathSegment::Field(value_field.identity));
                            full_path.extend_from_slice(&leaf_path);
                            let mut home = StructuralRuntimePlace {
                                opaque_identity: out_home.opaque_identity,
                                path: full_path,
                            };
                            let endpoint =
                                if let Some(field) = terminal_semantics::runtime_structural_field(
                                    types,
                                    result.structural_type,
                                    &home.path,
                                ) && field.field_type.scalar_type().is_some()
                                {
                                    home.path.pop();
                                    PrimitiveStorageEndpoint::ScalarField(
                                        StructuralScalarRuntimeField::member(home, field.id),
                                    )
                                } else {
                                    PrimitiveStorageEndpoint::Scalar(home)
                                };
                            storage.stage_scalar_endpoint(&endpoint, scalar)?;
                        }
                    } else if let Ok((byte_size, _)) =
                        super::value_image::geometry::ImageGeometry::for_execution(self)
                            .layout(*value_struct_ty)
                        && byte_size > 0
                    {
                        let byte_size_usize =
                            usize::try_from(byte_size).map_err(|_| malformed())?;
                        let (allocation, offset) =
                            self.ensure_core_backing_region(address, byte_size)?;
                        let image_bytes = {
                            let provider_bytes = self
                                .provider_storage
                                .allocations
                                .get(allocation)
                                .bytes()
                                .ok_or(malformed())?;
                            let guard = provider_bytes
                                .read()
                                .map_err(TerminalInterpretError::ResidentStorage)?;
                            let byte_end = offset.checked_add(byte_size_usize).ok_or(malformed())?;
                            guard.get(offset..byte_end).ok_or(malformed())?.to_vec()
                        };
                        let mut field_dest = out_home;
                        field_dest
                            .path
                            .push(StructuralPathSegment::Field(value_field.identity));
                        storage = super::value_image::decoding::restore_structure(
                            self,
                            None,
                            *value_struct_ty,
                            &image_bytes,
                            field_dest,
                        )?;
                    } else {
                        return Err(TerminalInterpretError::ContentTransformationMismatch(
                            "move_out / destroy_in_place found no live Resident at address",
                        ));
                    }
                }
                StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => {
                    return Err(TerminalInterpretError::ContentTransformationMismatch(
                        "move_out / destroy_in_place found no live Resident at address",
                    ));
                }
            }
        }

        let mut claims =
            complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        for binding in &result.claims {
            bind_result_claim(&mut claims, binding, result)?;
        }
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(resident_argument, &mut frontier, &mut consumed)? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &out_value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        storage.into_detached()?.install(self)?;
        self.structural_values.insert(result.place, out_value)?;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }

    fn core_resident_borrow(
        &mut self,
        operation: &Operation,
        access: StructuralAccess,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        if !completion_receipts.is_empty() {
            return Err(malformed());
        }
        let [addr_id, _] = arguments.as_slice() else {
            return Err(malformed());
        };
        let owner_place = structural_arguments.first().ok_or(malformed())?.place;
        let address = scalar_as_u64(self.values.get(addr_id).ok_or(malformed())?)?;
        let result = operation.result.structural().ok_or(malformed())?;
        let (referent_type, result_access) = self.reference_contract(result.structural_type)?;
        if result_access != access {
            return Err(malformed());
        }
        let referent = self.resident_referent_at(address, access, referent_type, owner_place)?;
        self.install_core_resident_reference(result, referent)
    }

    fn core_resident_pinned_as_ref(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        if !arguments.is_empty() || !completion_receipts.is_empty() {
            return Err(malformed());
        }
        let [pinned_arg] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let pinned_val =
            self.resolve_live_projection(pinned_arg.place, &pinned_arg.path, pinned_arg.access)?;
        let address = self.read_pinned_mut_address(&pinned_val)?;
        let result = operation.result.structural().ok_or(malformed())?;
        let (referent_type, result_access) = self.reference_contract(result.structural_type)?;
        if result_access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let referent = self.resident_referent_at(
            address,
            StructuralAccess::SharedBorrow,
            referent_type,
            pinned_arg.place,
        )?;
        self.install_core_resident_reference(result, referent)
    }

    fn resident_referent_at(
        &mut self,
        address: u64,
        access: StructuralAccess,
        referent_type: StructuralTypeId,
        owner_place: PlaceId,
    ) -> Result<ReferenceReferent, TerminalInterpretError> {
        if let Some(cell) = self.core_residents.get_cell(address) {
            return match cell {
                CoreResidentPayload::Structural { value, .. } => {
                    Ok(ReferenceReferent::from_view(value.clone()))
                }
                CoreResidentPayload::Scalar { home, scalar_type } => {
                    let dummy_view = TerminalStructuralValue::minted(
                        home.opaque_identity,
                        referent_type,
                        Vec::new(),
                    );
                    Ok(ReferenceReferent {
                        placed: None,
                        view: dummy_view.clone(),
                        primitive_loan: Some(PrimitiveLoan {
                            storage: PrimitiveStorage::canonical(PrimitiveStorageEndpoint::Scalar(
                                home.clone(),
                            )),
                            scalar_type: *scalar_type,
                            shared_view: access == StructuralAccess::SharedBorrow,
                            access,
                            referent: dummy_view,
                        }),
                        collection_loan: None,
                        byte_owner: None,
                        byte_region: None,
                        aggregate_view: None,
                    })
                }
            };
        }
        let byte_size = match self.structural_declaration(referent_type)?.shape {
            StructuralTypeShape::PrimitiveScalar(scalar_type) => {
                scalar_representation_layout(scalar_type)
                    .map(|layout| layout.size)
                    .ok_or(TerminalInterpretError::ContentTransformationMismatch(
                        "core resident borrow found no live Resident at address",
                    ))?
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => self
                .structural_representation_layout(referent_type)
                .map(|layout| layout.size)
                .or_else(|| {
                    super::value_image::geometry::ImageGeometry::for_execution(self)
                        .layout(referent_type)
                        .ok()
                        .map(|(size, _)| size)
                        .filter(|size| *size > 0)
                })
                .ok_or(TerminalInterpretError::ContentTransformationMismatch(
                    "core resident borrow found no live Resident at address",
                ))?,
        };
        let byte_size_usize = usize::try_from(byte_size).map_err(|_| malformed())?;
        let (allocation, offset) = self.ensure_core_backing_region(address, byte_size)?;
        self.make_byte_region_referent(
            allocation,
            offset,
            byte_size_usize,
            access,
            referent_type,
            owner_place,
        )
    }

    fn core_resident_borrow_pinned_mut(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            completion_receipts,
            ..
        });
        if !completion_receipts.is_empty() {
            return Err(malformed());
        }
        let [addr_id, _] = arguments.as_slice() else {
            return Err(malformed());
        };
        let address = scalar_as_u64(self.values.get(addr_id).ok_or(malformed())?)?;
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let result_declaration = self.structural_declaration(result.structural_type)?.clone();
        let address_field = result_declaration
            .shape
            .fields()
            .find(|field| !field.relevance.is_erased())
            .ok_or(malformed())?
            .id;
        let mut cursor = self.local_structural_identities.cursor();
        let mut value = self.mint_staged(&mut cursor, result.structural_type)?;
        value.qualifications = result.qualifications.to_vec();
        value.projected_qualifications = result.projected_qualifications.to_vec();
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        let endpoint = PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
            StructuralRuntimePlace::from(&value),
            address_field,
        ));
        storage.stage_scalar_endpoint(&endpoint, address_scalar(address))?;
        let mut frontier = self.live_affine_frontier.clone();
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &value, &region.path)
        })?;
        let retirement =
            self.prepare_constructor_operands(frontier, &[], self.live_claims.clone())?;
        storage.into_detached()?.install(self)?;
        self.structural_values.insert(result.place, value)?;
        retirement.commit(self)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }

    fn core_resident_stack_backing_open(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        if !arguments.is_empty() || !completion_receipts.is_empty() {
            return Err(malformed());
        }
        let [buffer_arg] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let buffer_type = self.live_structural_type(buffer_arg.place)?;
        let buffer_declaration = self.structural_declaration(buffer_type)?.clone();
        let words = match &buffer_declaration.shape {
            StructuralTypeShape::FixedArray { length, .. } => length.literal().ok_or(malformed())?,
            StructuralTypeShape::Reference { referent, .. } => {
                match &self.structural_declaration(*referent)?.shape {
                    StructuralTypeShape::FixedArray { length, .. } => {
                        length.literal().ok_or(malformed())?
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => return Err(malformed()),
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Err(malformed()),
        };
        let byte_length = words.checked_mul(8).ok_or(malformed())?;
        let byte_length_usize = usize::try_from(byte_length).map_err(|_| malformed())?;
        let base = self
            .core_residents
            .reserve_stack_base(byte_length)
            .ok_or(TerminalInterpretError::StructuralIdentityExhausted)?;
        let allocation =
            self.provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned(vec![0_u8; byte_length_usize]),
                });
        self.core_residents.regions.push(CoreBackingRegion {
            base,
            byte_length,
            allocation,
            is_stack: true,
        });

        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let result_declaration = self.structural_declaration(result.structural_type)?.clone();
        let base_field = result_declaration
            .shape
            .fields()
            .find(|field| !field.relevance.is_erased())
            .ok_or(malformed())?
            .id;

        let mut cursor = self.local_structural_identities.cursor();
        let mut value = self.mint_staged(&mut cursor, result.structural_type)?;
        value.qualifications = result.qualifications.to_vec();
        value.projected_qualifications = result.projected_qualifications.to_vec();
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        let endpoint = PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
            StructuralRuntimePlace::from(&value),
            base_field,
        ));
        storage.stage_scalar_endpoint(&endpoint, address_scalar(base))?;
        let mut claims = self.live_claims.clone();
        for binding in &result.claims {
            bind_result_claim(&mut claims, binding, result)?;
        }
        let mut frontier = self.live_affine_frontier.clone();
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &[], claims)?;
        storage.into_detached()?.install(self)?;
        self.structural_values.insert(result.place, value)?;
        retirement.commit(self)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }

    fn core_resident_stack_backing_close(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        let [base_id, len_id] = arguments.as_slice() else {
            return Err(malformed());
        };
        let base = scalar_as_u64(self.values.get(base_id).ok_or(malformed())?)?;
        let byte_length = scalar_as_u64(self.values.get(len_id).ok_or(malformed())?)?;
        let [region_arg] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let claims = complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(region_arg, &mut frontier, &mut consumed)? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        let Some(index) = self.core_residents.regions.iter().position(|region| {
            region.is_stack && region.base == base && region.byte_length == byte_length
        }) else {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "stack_backing_close received an unknown stack region",
            ));
        };
        let end = base.checked_add(byte_length).ok_or(malformed())?;
        if self.core_residents.occupied(base, end) {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "stack_backing_close refused because a live Resident still occupies the stack buffer",
            ));
        }
        let removed = self.core_residents.regions.swap_remove(index);
        *self
            .provider_storage
            .allocations
            .get_mut(removed.allocation) = ProviderStorageSlot::Empty;
        self.provider_storage.allocations.free(removed.allocation);
        retirement.commit(self)?;
        Ok(())
    }

    fn core_resident_borrow_slice(
        &mut self,
        operation: &Operation,
        access: StructuralAccess,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        if !completion_receipts.is_empty() {
            return Err(malformed());
        }
        let [base_id, count_id, _, _, _] = arguments.as_slice() else {
            return Err(malformed());
        };
        let owner_place = structural_arguments.first().ok_or(malformed())?.place;
        let base = scalar_as_u64(self.values.get(base_id).ok_or(malformed())?)?;
        let count = scalar_as_u64(self.values.get(count_id).ok_or(malformed())?)?;
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let result_decl = self.structural_declaration(result.structural_type)?.clone();
        enum SlicePlan {
            ByteView(RepresentationElementLayout),
            FlattenedElement(RepresentationElementLayout),
            StructuralElement {
                element: StructuralTypeId,
                stride: u64,
            },
        }
        let plan = match result_decl.shape {
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: view_access,
            }) => {
                let expected = match access {
                    StructuralAccess::SharedBorrow => {
                        view_access.is_none() || view_access == Some(StructuralAccess::SharedBorrow)
                    }
                    StructuralAccess::MutableBorrow => {
                        view_access == Some(StructuralAccess::MutableBorrow)
                    }
                    StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => false,
                };
                if !expected {
                    return Err(malformed());
                }
                SlicePlan::ByteView(u8_byte_layout()?)
            }
            StructuralTypeShape::ElementView {
                element,
                access: view_access,
                ..
            } => {
                let expected = match access {
                    StructuralAccess::SharedBorrow => {
                        view_access.is_none() || view_access == Some(StructuralAccess::SharedBorrow)
                    }
                    StructuralAccess::MutableBorrow => {
                        view_access == Some(StructuralAccess::MutableBorrow)
                    }
                    StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => false,
                };
                if !expected {
                    return Err(malformed());
                }
                if let Some(layout) = terminal_semantics::representation_element_layout(
                    self.structural_types(),
                    element,
                ) {
                    SlicePlan::FlattenedElement(layout)
                } else {
                    let (stride, _) =
                        super::value_image::geometry::ImageGeometry::for_execution(self)
                            .layout(element)
                            .map_err(|_| {
                                TerminalInterpretError::ContentTransformationMismatch(
                                    "core resident borrow_slice requires a representable native element layout",
                                )
                            })?;
                    SlicePlan::StructuralElement { element, stride }
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Err(malformed()),
        };

        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut descriptor_value =
            self.mint_staged(&mut identity_cursor, result.structural_type)?;
        descriptor_value.projected_qualifications = result.projected_qualifications.to_vec();

        match plan {
            SlicePlan::ByteView(layout) => {
                let byte_length = count.checked_mul(layout.size).ok_or(malformed())?;
                let byte_length_usize = usize::try_from(byte_length).map_err(|_| malformed())?;
                let rep = if count == 0 || byte_length == 0 {
                    RepresentationView::empty(layout)
                } else {
                    let (allocation, offset) =
                        self.ensure_core_backing_region(base, byte_length)?;
                    RepresentationView::of_provider_bytes(
                        allocation,
                        offset,
                        byte_length_usize,
                        layout,
                    )?
                };
                self.local_structural_identities
                    .commit_cursor(identity_cursor);
                let element_view =
                    ElementView::representation(rep, descriptor_value.clone(), access, owner_place);
                self.byte_sequence_values.insert(
                    result.place,
                    ByteSequenceBinding::Representation(Arc::new(element_view)),
                )?;
            }
            SlicePlan::FlattenedElement(layout) => {
                let byte_length = count.checked_mul(layout.size).ok_or(malformed())?;
                let byte_length_usize = usize::try_from(byte_length).map_err(|_| malformed())?;
                let rep = if count == 0 || byte_length == 0 {
                    RepresentationView::empty(layout)
                } else {
                    let (allocation, offset) =
                        self.ensure_core_backing_region(base, byte_length)?;
                    RepresentationView::of_provider_bytes(
                        allocation,
                        offset,
                        byte_length_usize,
                        layout,
                    )?
                };
                self.local_structural_identities
                    .commit_cursor(identity_cursor);
                let element_view =
                    ElementView::representation(rep, descriptor_value.clone(), access, owner_place);
                self.element_view_values
                    .insert(result.place, element_view)?;
            }
            SlicePlan::StructuralElement { element, stride } => {
                let sequence =
                    self.borrow_resident_elements(base, count, element, stride, &descriptor_value)?;
                self.local_structural_identities
                    .commit_cursor(identity_cursor);
                let view = ElementView::provider_elements(
                    sequence,
                    descriptor_value.clone(),
                    access,
                    owner_place,
                );
                self.element_view_values.insert(result.place, view)?;
            }
        }
        self.structural_values
            .insert(result.place, descriptor_value)?;
        self.track_affine_result(result);
        Ok(())
    }

    // A single execution has one resident layout. Move its scratch cache
    // out while the decoder borrows the program and the backing allocation.
    fn with_resident_image<T>(
        &mut self,
        base: u64,
        length: u64,
        read: impl FnOnce(&Self, &mut DecodePlans, &[u8]) -> Result<T, TerminalInterpretError>,
    ) -> Result<T, TerminalInterpretError> {
        let (allocation, offset) = self.ensure_core_backing_region(base, length)?;
        let end = offset
            .checked_add(usize::try_from(length).map_err(|_| malformed())?)
            .ok_or(malformed())?;
        let bytes = self
            .provider_storage
            .allocations
            .get(allocation)
            .bytes()
            .ok_or(malformed())?;
        let guard = bytes
            .read()
            .map_err(TerminalInterpretError::ResidentStorage)?;
        let image = guard.get(offset..end).ok_or(malformed())?;
        let mut plans = std::mem::take(&mut self.core_residents.plans);
        let result = read(self, &mut plans, image);
        self.core_residents.plans = plans;
        result
    }

    fn borrow_resident_elements(
        &mut self,
        base: u64,
        count: u64,
        element: StructuralTypeId,
        stride: u64,
        descriptor: &TerminalStructuralValue,
    ) -> Result<PlainElementSequence, TerminalInterpretError> {
        let length = count.checked_mul(stride).ok_or(malformed())?;
        let end = base.checked_add(length).ok_or(malformed())?;
        let sequence = PlainElementSequence::new(
            base,
            stride,
            element,
            usize::try_from(count).map_err(|_| malformed())?,
            self.account.as_ref(),
        )?;
        if count == 0 {
            return Ok(sequence);
        }
        if stride == 0 {
            // All positions of a zero-width view name the same address.
            if let Some(cell) = self.core_residents.get_cell(base) {
                cell.element(element)?;
            } else {
                self.with_resident_image(base, 0, |execution, plans, image| {
                    plans.decode(
                        ImageGeometry::for_execution(execution),
                        element,
                        image,
                        StructuralRuntimePlace::from(descriptor),
                        None,
                        super::value_image::byte_order(execution, None),
                    )
                })?;
            }
            return Ok(sequence);
        }
        // Existing typed cells take precedence over stale bytes. Check all of
        // them before publishing a descriptor, including cells beyond gaps.
        let mut live = 0;
        for (&address, cell) in self.core_residents.cells.range(base..end) {
            if (address - base).is_multiple_of(stride) {
                cell.element(element)?;
                live += 1;
            }
        }
        if live != count {
            self.with_resident_image(base, length, |execution, plans, bytes| {
                let width = usize::try_from(stride).map_err(|_| malformed())?;
                let geometry = ImageGeometry::for_execution(execution);
                let order = super::value_image::byte_order(execution, None);
                let mut occupied = execution
                    .core_residents
                    .cells
                    .range(base..end)
                    .filter_map(|(&address, _)| {
                        (address - base).is_multiple_of(stride).then_some(address)
                    })
                    .peekable();
                let mut previous = None;
                for (index, image) in bytes.chunks_exact(width).enumerate() {
                    if occupied
                        .next_if_eq(&(base + index as u64 * stride))
                        .is_some()
                    {
                        continue;
                    }
                    // An equal image of the same type has the same validity.
                    // Even an unread invalid image must reject the borrow.
                    if previous != Some(image) {
                        plans.decode(
                            geometry,
                            element,
                            image,
                            StructuralRuntimePlace::from(descriptor),
                            None,
                            order,
                        )?;
                        previous = Some(image);
                    }
                }
                Ok(())
            })?;
        }
        Ok(sequence)
    }

    pub(crate) fn materialize_resident_element(
        &mut self,
        sequence: PlainElementSequence,
        position: usize,
    ) -> Result<(), TerminalInterpretError> {
        let (address, element, slot) = sequence.prepare(position, self.account.as_ref())?;
        if slot.get().is_some() {
            return Ok(());
        }
        let value = if let Some(cell) = self.core_residents.get_cell(address) {
            cell.element(element)?.clone()
        } else {
            let mut cursor = self.local_structural_identities.cursor();
            let value = self.mint_staged(&mut cursor, element)?;
            let mut storage = ConstructorStorage::new(self.account.as_ref());
            self.with_resident_image(address, sequence.stride(), |execution, plans, bytes| {
                plans.decode(
                    ImageGeometry::for_execution(execution),
                    element,
                    bytes,
                    StructuralRuntimePlace::from(&value),
                    Some(&mut storage),
                    super::value_image::byte_order(execution, None),
                )
            })?;
            storage.into_detached()?.install(self)?;
            self.local_structural_identities.commit_cursor(cursor);
            self.core_residents.insert_cell(
                address,
                CoreResidentPayload::Structural {
                    value: value.clone(),
                    structural_type: element,
                },
            )?;
            value
        };
        slot.set(value).map_err(|_| malformed())
    }

    fn core_resident_adopt_zeroed(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        let [base_id, _, _, byte_length_id] = arguments.as_slice() else {
            return Err(malformed());
        };
        let [region_arg] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let base = scalar_as_u64(self.values.get(base_id).ok_or(malformed())?)?;
        let byte_length = scalar_as_u64(self.values.get(byte_length_id).ok_or(malformed())?)?;
        if byte_length > 0 {
            let _ = self.ensure_core_backing_region(base, byte_length)?;
        }
        self.complete_zero_byte_core_resident_result(
            operation,
            structural_arguments,
            completion_receipts,
            &[region_arg],
        )
    }

    fn core_resident_zero_initialize(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        let [base_id, byte_length_id, _, _, _, _] = arguments.as_slice() else {
            return Err(malformed());
        };
        let region_argument = structural_arguments.first().ok_or(malformed())?;
        let base = scalar_as_u64(self.values.get(base_id).ok_or(malformed())?)?;
        let byte_length = scalar_as_u64(self.values.get(byte_length_id).ok_or(malformed())?)?;
        if byte_length > 0 {
            let len_usize = usize::try_from(byte_length).map_err(|_| malformed())?;
            self.core_residents
                .clear_cells_in_range(base, byte_length)?;
            let (allocation, offset) = self.ensure_core_backing_region(base, byte_length)?;
            let provider_bytes = self
                .provider_storage
                .allocations
                .get_mut(allocation)
                .bytes_mut()
                .ok_or(malformed())?;
            let mut guard = provider_bytes
                .write()
                .map_err(TerminalInterpretError::ResidentStorage)?;
            let slice = guard
                .get_mut(offset..offset.checked_add(len_usize).ok_or(malformed())?)
                .ok_or(malformed())?;
            slice.fill(0);
        }
        self.complete_zero_byte_core_resident_result(
            operation,
            structural_arguments,
            completion_receipts,
            &[region_argument],
        )
    }

    fn core_resident_retire_plain(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        let [base_id, _, _, byte_length_id] = arguments.as_slice() else {
            return Err(malformed());
        };
        let [residents_arg] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let base = scalar_as_u64(self.values.get(base_id).ok_or(malformed())?)?;
        let byte_length = scalar_as_u64(self.values.get(byte_length_id).ok_or(malformed())?)?;
        if byte_length > 0 {
            self.core_residents
                .clear_cells_in_range(base, byte_length)?;
        }
        self.complete_zero_byte_core_resident_result(
            operation,
            structural_arguments,
            completion_receipts,
            &[residents_arg],
        )
    }

    fn core_resident_relocate(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        });
        let [src_id, dst_id, byte_length_id, _, _, _, _, _] = arguments.as_slice() else {
            return Err(malformed());
        };
        let residents_argument = structural_arguments.first().ok_or(malformed())?;
        let destination_argument = structural_arguments.get(1).ok_or(malformed())?;
        let source_address = scalar_as_u64(self.values.get(src_id).ok_or(malformed())?)?;
        let destination_address = scalar_as_u64(self.values.get(dst_id).ok_or(malformed())?)?;
        let byte_length = scalar_as_u64(self.values.get(byte_length_id).ok_or(malformed())?)?;
        if byte_length > 0 {
            let source_end = source_address.checked_add(byte_length).ok_or(malformed())?;
            let destination_end = destination_address
                .checked_add(byte_length)
                .ok_or(malformed())?;
            if source_address < destination_end && destination_address < source_end {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "core resident relocate source and destination regions overlap",
                ));
            }
            if self
                .core_residents
                .occupied(destination_address, destination_end)
            {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "core resident relocate destination already contains a live Resident",
                ));
            }
            let len_usize = usize::try_from(byte_length).map_err(|_| malformed())?;
            let (source_alloc, source_offset) =
                self.ensure_core_backing_region(source_address, byte_length)?;
            let (destination_alloc, destination_offset) =
                self.ensure_core_backing_region(destination_address, byte_length)?;
            if source_alloc == destination_alloc {
                let provider_bytes = self
                    .provider_storage
                    .allocations
                    .get_mut(source_alloc)
                    .bytes_mut()
                    .ok_or(malformed())?;
                let mut guard = provider_bytes
                    .write()
                    .map_err(TerminalInterpretError::ResidentStorage)?;
                let source_range_end = source_offset.checked_add(len_usize).ok_or(malformed())?;
                let destination_range_end = destination_offset
                    .checked_add(len_usize)
                    .ok_or(malformed())?;
                if source_range_end > guard.len() || destination_range_end > guard.len() {
                    return Err(malformed());
                }
                guard.copy_within(source_offset..source_range_end, destination_offset);
            } else {
                let copied = {
                    let provider_bytes = self
                        .provider_storage
                        .allocations
                        .get(source_alloc)
                        .bytes()
                        .ok_or(malformed())?;
                    let guard = provider_bytes
                        .read()
                        .map_err(TerminalInterpretError::ResidentStorage)?;
                    let source_range_end =
                        source_offset.checked_add(len_usize).ok_or(malformed())?;
                    guard
                        .get(source_offset..source_range_end)
                        .ok_or(malformed())?
                        .to_vec()
                };
                let provider_bytes = self
                    .provider_storage
                    .allocations
                    .get_mut(destination_alloc)
                    .bytes_mut()
                    .ok_or(malformed())?;
                let mut guard = provider_bytes
                    .write()
                    .map_err(TerminalInterpretError::ResidentStorage)?;
                let destination_range_end = destination_offset
                    .checked_add(len_usize)
                    .ok_or(malformed())?;
                let target = guard
                    .get_mut(destination_offset..destination_range_end)
                    .ok_or(malformed())?;
                target.copy_from_slice(&copied);
            }
            self.core_residents
                .rebase_cells(source_address, source_end, destination_address);
        }
        self.complete_zero_byte_core_resident_result(
            operation,
            structural_arguments,
            completion_receipts,
            &[residents_argument, destination_argument],
        )
    }

    fn complete_zero_byte_core_resident_result(
        &mut self,
        operation: &Operation,
        structural_arguments: &[terminal_psi::StructuralArgument],
        completion_receipts: &[terminal_psi::CompletionReceipt],
        consumed_owned: &[&terminal_psi::StructuralArgument],
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let mut claims =
            complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        for binding in &result.claims {
            bind_result_claim(&mut claims, binding, result)?;
        }
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        for &arg in consumed_owned {
            if !self.stage_constructor_operand(arg, &mut frontier, &mut consumed)? {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut res_value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        res_value.qualifications = result.qualifications.to_vec();
        res_value.projected_qualifications = result.projected_qualifications.to_vec();
        let storage = ConstructorStorage::new(self.account.as_ref());
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &res_value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        self.structural_values.insert(result.place, res_value)?;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar(id: u64) -> CoreResidentPayload {
        CoreResidentPayload::Scalar {
            home: StructuralRuntimePlace {
                opaque_identity: id,
                path: Vec::new(),
            },
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        }
    }

    #[test]
    fn borrowed_rows_validate_before_use_and_share_storage_across_windows() {
        use crate::engine::calls::frames::tests::empty_program;
        use semantic_vocabulary::BoundedIntegerType;
        use terminal_psi::StructuralTypeDeclaration;
        let structural_type_id = StructuralTypeId::new(10).unwrap();
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let bounded = StructuralFieldType::BoundedInteger(std::sync::Arc::new(
            BoundedIntegerType::new(byte, IntegerValue::Unsigned(0), IntegerValue::Unsigned(10))
                .unwrap(),
        ));
        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: structural_type_id,
                identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(byte)),
                scalar_restriction: Some(bounded),
                requires: Vec::new(),
            });
        let mut execution =
            TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
                .unwrap();
        let descriptor = TerminalStructuralValue::minted(999, structural_type_id, Vec::new());
        let base = 0x1000;
        let count = 49_152;
        let (allocation, _) = execution.ensure_core_backing_region(base, count).unwrap();
        let set_last = |execution: &mut TerminalExecution<'_>, byte| {
            let bytes = execution
                .provider_storage
                .allocations
                .get_mut(allocation)
                .bytes_mut()
                .unwrap();
            bytes.write().unwrap()[count as usize - 1] = byte;
        };
        set_last(&mut execution, 11);
        assert!(
            execution
                .borrow_resident_elements(base, count, structural_type_id, 1, &descriptor)
                .is_err()
        );
        set_last(&mut execution, 4);
        let rows = execution
            .borrow_resident_elements(base, count, structural_type_id, 1, &descriptor)
            .unwrap();
        assert!(execution.core_residents.cells.is_empty());
        let place = PlaceId::new(1).unwrap();
        let view = ElementView::provider_elements(
            rows.clone(),
            descriptor.clone(),
            StructuralAccess::MutableBorrow,
            place,
        );
        let window = view
            .subslice(100, 120, StructuralAccess::MutableBorrow)
            .unwrap();
        let value = TerminalScalarValue::Integer {
            scalar_type: byte,
            value: IntegerValue::Unsigned(7),
        };
        execution
            .write_element_view_scalar(&window, 3, &[], value.clone())
            .unwrap();
        assert_eq!(execution.core_residents.cells.len(), 1);
        let selected = rows.element(103).unwrap();
        assert_eq!(window.captured_structural_index(selected), Some(3));
        assert_eq!(view.captured_structural_index(selected), Some(103));
        assert!(rows.element(102).is_none());
        let alias = execution
            .borrow_resident_elements(base + 102, 3, structural_type_id, 1, &descriptor)
            .unwrap();
        execution
            .materialize_resident_element(alias.clone(), 1)
            .unwrap();
        assert_eq!(
            alias.element(1).unwrap().opaque_identity,
            selected.opaque_identity
        );
        let reader = ElementView::provider_elements(
            alias,
            descriptor.clone(),
            StructuralAccess::SharedBorrow,
            place,
        );
        assert_eq!(
            execution
                .read_element_view_scalar(&reader, 1, &[], ScalarType::Integer(byte))
                .unwrap(),
            value
        );
        execution
            .materialize_resident_element(rows, count as usize - 1)
            .unwrap();
        assert_eq!(
            execution
                .read_element_view_scalar(&view, count as usize - 1, &[], ScalarType::Integer(byte))
                .unwrap(),
            TerminalScalarValue::Integer {
                scalar_type: byte,
                value: IntegerValue::Unsigned(4)
            }
        );
        assert_eq!(execution.core_residents.cells.len(), 2);
        let exposed = view
            .subslice(101, 105, StructuralAccess::SharedBorrow)
            .unwrap();
        execution
            .prepare_observable_views(None, Some(&exposed))
            .unwrap();
        assert_eq!(execution.core_residents.cells.len(), 5);
        assert_eq!(
            execution
                .read_element_view_scalar(&exposed, 2, &[], ScalarType::Integer(byte))
                .unwrap(),
            value
        );
        execution
            .core_residents
            .insert_cell(base + 23, scalar(8))
            .unwrap();
        assert!(
            execution
                .borrow_resident_elements(base, count, structural_type_id, 1, &descriptor)
                .is_err()
        );
    }

    #[test]
    fn resident_ranges_preserve_identities_and_exclusive_endpoints() {
        let mut slots = CoreResidentStorage::default();
        for i in (0..257).rev() {
            slots.insert_cell(i * 8, scalar(i)).unwrap();
        }
        assert!(slots.insert_cell(512, scalar(777)).is_err());
        slots.rebase_cells(512, 1536, 4096);
        assert!(!slots.occupied(512, 1536));
        assert!(slots.occupied(504, 513));
        assert!(slots.occupied(1536, 1537));
        assert!(
            matches!(slots.take_cell(4096), Some(CoreResidentPayload::Scalar { home, .. }) if home.opaque_identity == 64)
        );
        assert!(!slots.occupied(4096, 4104));
        slots.clear_cells_in_range(4104, 1008).unwrap();
        assert!(!slots.occupied(4096, 5112));
        assert!(slots.get_cell(5112).is_some());
        assert!(slots.clear_cells_in_range(u64::MAX, 1).is_err());
    }
}
