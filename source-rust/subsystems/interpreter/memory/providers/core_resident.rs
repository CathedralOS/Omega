// Executes compiler-owned `core/memory/resident.omg` single-cell residency,
// pinned in-place lifecycle, non-moving view, and scoped stack-backing
// primitives in the Terminal Psi interpreter in O(1) time.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
    TerminalStructuralValue,
};
use crate::engine::custody::{bind_result_claim, complete_claims, whole_path_discard};
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::primitive_storage::{
    PrimitiveLoan, PrimitiveStorage, PrimitiveStorageEndpoint,
};
use crate::storage::record::storage::ConstructorStorage;
use crate::storage::reference::ReferenceReferent;
use crate::storage::runtime_rows::RuntimeRows;
use language_core::sealed_intrinsics::CoreResidentOperation;
use semantic_vocabulary::{
    IntegerType, IntegerValue, ScalarType, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{
    BoundaryMachineDeclaration, Operation, OperationKind, StructuralAccess, StructuralFieldType,
    StructuralMultiplicity, StructuralOperationResult, StructuralPathSegment, StructuralTypeShape,
};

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

pub(crate) struct CoreResidentCell {
    pub(crate) address: u64,
    pub(crate) payload: CoreResidentPayload,
}

pub(crate) struct CoreResidentStorage {
    next_stack_base: u64,
    stack_regions: Vec<(u64, u64)>,
    cells: Vec<CoreResidentCell>,
}

impl Default for CoreResidentStorage {
    fn default() -> Self {
        Self {
            next_stack_base: STACK_REGION_BASE_START,
            stack_regions: Vec::new(),
            cells: Vec::new(),
        }
    }
}

impl CoreResidentStorage {
    fn alloc_stack_region(&mut self, byte_length: u64) -> Option<u64> {
        let base = self.next_stack_base;
        let span = byte_length.max(16);
        let aligned = span.checked_add(STACK_REGION_ALIGN - 1)? & !(STACK_REGION_ALIGN - 1);
        self.next_stack_base = base.checked_add(aligned)?;
        self.stack_regions.push((base, byte_length));
        Some(base)
    }

    fn close_stack_region(
        &mut self,
        base: u64,
        byte_length: u64,
    ) -> Result<(), TerminalInterpretError> {
        let Some(index) = self
            .stack_regions
            .iter()
            .position(|&(entry_base, entry_len)| entry_base == base && entry_len == byte_length)
        else {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "stack_backing_close received an unknown stack region",
            ));
        };
        let end = base.checked_add(byte_length).ok_or(malformed())?;
        if self
            .cells
            .iter()
            .any(|cell| cell.address >= base && cell.address < end)
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "stack_backing_close refused because a live Resident still occupies the stack buffer",
            ));
        }
        self.stack_regions.swap_remove(index);
        Ok(())
    }

    fn insert_cell(
        &mut self,
        address: u64,
        payload: CoreResidentPayload,
    ) -> Result<(), TerminalInterpretError> {
        if self.cells.iter().any(|cell| cell.address == address) {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "core resident address is already occupied",
            ));
        }
        self.cells.push(CoreResidentCell { address, payload });
        Ok(())
    }

    fn get_cell(&self, address: u64) -> Option<&CoreResidentCell> {
        self.cells.iter().find(|cell| cell.address == address)
    }

    fn take_cell(&mut self, address: u64) -> Option<CoreResidentCell> {
        let index = self.cells.iter().position(|cell| cell.address == address)?;
        Some(self.cells.swap_remove(index))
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
        TerminalScalarValue::BooleanBits(..)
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

impl TerminalExecution<'_> {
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
        }
    }

    pub(crate) fn execute_core_resident_pinned_field_mut(
        &mut self,
        operation: &Operation,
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
        let addr = self.read_pinned_mut_address(&pinned_val)?;
        let result = operation.result.structural().ok_or(malformed())?;
        let (referent_type, result_access) = self.reference_contract(result.structural_type)?;
        if result_access != StructuralAccess::MutableBorrow {
            return Err(malformed());
        }
        let cell = self.core_residents.get_cell(addr).ok_or(
            TerminalInterpretError::ContentTransformationMismatch(
                "pinned_field_mut found no live Resident at address",
            ),
        )?;
        let CoreResidentPayload::Structural {
            value: resident_value,
            structural_type: value_type,
            ..
        } = &cell.payload
        else {
            return Err(malformed());
        };
        let resident_value = resident_value.clone();
        let value_type = *value_type;
        let value_decl = self.structural_declaration(value_type)?.clone();
        let field_decl = value_decl
            .shape
            .fields()
            .find(|decl| decl.id == field && !decl.relevance.is_erased())
            .ok_or(malformed())?
            .clone();
        let referent = match &field_decl.field_type {
            StructuralFieldType::Scalar(scalar_type) => {
                let home = StructuralRuntimePlace::from(&resident_value);
                let field_ref = StructuralScalarRuntimeField::member(home, field);
                let mut ref_view = resident_value.clone();
                ref_view
                    .path
                    .push(StructuralPathSegment::Field(field_decl.identity));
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
                    .push(StructuralPathSegment::Field(field_decl.identity));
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
        let decl = self.structural_declaration(pinned.structural_type)?;
        let addr_field = decl
            .shape
            .fields()
            .find(|field| !field.relevance.is_erased())
            .ok_or(malformed())?
            .id;
        let home = StructuralRuntimePlace::from(pinned);
        let value = self
            .scalar_field_contents(&StructuralScalarRuntimeField::member(home, addr_field))?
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
        carrier
            .projected_qualifications
            .clone_from(&result.projected_qualifications);
        let mut ref_row = RuntimeRows::from_rows(
            self.account.as_ref(),
            [(StructuralRuntimePlace::from(&carrier), referent)],
        )?;
        let mut value_row =
            RuntimeRows::from_rows(self.account.as_ref(), [(result.place, carrier)])?;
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

        // Validate and stage `Value` payload.
        let (payload, value_arg_opt) = if is_scalar_value {
            let scalar_val = self.values.get(&arguments[1]).ok_or(malformed())?.clone();
            let scalar_type = scalar_val.scalar_type();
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
            (CoreResidentPayload::Scalar { home, scalar_type }, None)
        } else {
            let value_arg = structural_arguments.get(1).ok_or(malformed())?;
            let value_param = boundary.structural_parameters.get(1).ok_or(malformed())?;
            let staged = self.stage_owned_value(
                value_arg,
                value_param.structural_type,
                value_param.multiplicity,
                &mut identity_cursor,
            )?;
            let stored_value = staged.value;
            staged.storage.publish(self)?;
            (
                CoreResidentPayload::Structural {
                    value: stored_value,
                    structural_type: value_param.structural_type,
                },
                Some(value_arg),
            )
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
        res_value.qualifications = result.qualifications.clone();
        res_value.projected_qualifications = result.projected_qualifications.clone();
        let storage = ConstructorStorage::new(self.account.as_ref());
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &res_value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        self.core_residents.insert_cell(addr, payload)?;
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
        let addr = scalar_as_u64(self.values.get(addr_id).ok_or(malformed())?)?;
        let resident_arg = structural_arguments.first().ok_or(malformed())?;

        let cell = self.core_residents.take_cell(addr).ok_or(
            TerminalInterpretError::ContentTransformationMismatch(
                "move_out / destroy_in_place found no live Resident at address",
            ),
        )?;

        let result_decl = self.structural_declaration(result.structural_type)?.clone();
        let value_field = result_decl
            .shape
            .fields()
            .find(|field| !field.relevance.is_erased())
            .ok_or(malformed())?
            .clone();

        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut out_value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        out_value.qualifications = result.qualifications.clone();
        out_value.projected_qualifications = result.projected_qualifications.clone();
        let out_home = StructuralRuntimePlace::from(&out_value);

        let mut storage = ConstructorStorage::new(self.account.as_ref());
        match cell.payload {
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

        let mut claims =
            complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        for binding in &result.claims {
            bind_result_claim(&mut claims, binding, result)?;
        }
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(resident_arg, &mut frontier, &mut consumed)? {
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
            completion_receipts,
            ..
        });
        if !completion_receipts.is_empty() {
            return Err(malformed());
        }
        let [addr_id, _] = arguments.as_slice() else {
            return Err(malformed());
        };
        let addr = scalar_as_u64(self.values.get(addr_id).ok_or(malformed())?)?;
        let result = operation.result.structural().ok_or(malformed())?;
        let (referent_type, result_access) = self.reference_contract(result.structural_type)?;
        if result_access != access {
            return Err(malformed());
        }
        let referent = self.resident_referent_at(addr, access, referent_type)?;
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
        let addr = self.read_pinned_mut_address(&pinned_val)?;
        let result = operation.result.structural().ok_or(malformed())?;
        let (referent_type, result_access) = self.reference_contract(result.structural_type)?;
        if result_access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let referent =
            self.resident_referent_at(addr, StructuralAccess::SharedBorrow, referent_type)?;
        self.install_core_resident_reference(result, referent)
    }

    fn resident_referent_at(
        &self,
        addr: u64,
        access: StructuralAccess,
        referent_type: StructuralTypeId,
    ) -> Result<ReferenceReferent, TerminalInterpretError> {
        let cell = self.core_residents.get_cell(addr).ok_or(
            TerminalInterpretError::ContentTransformationMismatch(
                "core resident borrow found no live Resident at address",
            ),
        )?;
        match &cell.payload {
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
        }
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
        let addr = scalar_as_u64(self.values.get(addr_id).ok_or(malformed())?)?;
        if self.core_residents.get_cell(addr).is_none() {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "borrow_pinned_mut found no live Resident at address",
            ));
        }
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let result_decl = self.structural_declaration(result.structural_type)?.clone();
        let addr_field = result_decl
            .shape
            .fields()
            .find(|field| !field.relevance.is_erased())
            .ok_or(malformed())?
            .id;
        let mut cursor = self.local_structural_identities.cursor();
        let mut value = self.mint_staged(&mut cursor, result.structural_type)?;
        value.qualifications = result.qualifications.clone();
        value.projected_qualifications = result.projected_qualifications.clone();
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        let endpoint = PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
            StructuralRuntimePlace::from(&value),
            addr_field,
        ));
        storage.stage_scalar_endpoint(&endpoint, address_scalar(addr))?;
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
        let buffer_ty = self.live_structural_type(buffer_arg.place)?;
        let buffer_decl = self.structural_declaration(buffer_ty)?.clone();
        let words = match &buffer_decl.shape {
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
        let base = self
            .core_residents
            .alloc_stack_region(byte_length)
            .ok_or(TerminalInterpretError::StructuralIdentityExhausted)?;

        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let result_decl = self.structural_declaration(result.structural_type)?.clone();
        let base_field = result_decl
            .shape
            .fields()
            .find(|field| !field.relevance.is_erased())
            .ok_or(malformed())?
            .id;

        let mut cursor = self.local_structural_identities.cursor();
        let mut value = self.mint_staged(&mut cursor, result.structural_type)?;
        value.qualifications = result.qualifications.clone();
        value.projected_qualifications = result.projected_qualifications.clone();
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
        self.core_residents.close_stack_region(base, byte_length)?;
        retirement.commit(self)?;
        Ok(())
    }
}
