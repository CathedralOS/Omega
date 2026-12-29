// Runtime execution of indexed erased linear custody (`core/memory/each.omg`)
// in the Terminal Psi interpreter. All `Each*` carriers occupy zero runtime
// bytes, so every custody transfer and erased borrow runs in O(1) time without
// touching payload storage.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::custody::{bind_result_claim, complete_claims};
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::record::storage::ConstructorStorage;
use crate::storage::reference::ReferenceReferent;
use language_core::sealed_intrinsics::CoreEachOperation;
use terminal_psi::{BoundaryMachineDeclaration, Operation, OperationKind, StructuralAccess};

impl TerminalExecution<'_> {
    pub(crate) fn execute_core_each(
        &mut self,
        operation: &Operation,
        each_op: CoreEachOperation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        let _ = boundary;
        match each_op {
            CoreEachOperation::RetireEmptyQuantity
            | CoreEachOperation::RetireEmpty
            | CoreEachOperation::SparseRetireEmpty => self.core_each_retire_empty(operation),
            CoreEachOperation::BorrowOne | CoreEachOperation::SparseBorrowOne => {
                self.core_each_borrow(operation, StructuralAccess::SharedBorrow)
            }
            CoreEachOperation::BorrowOneMut | CoreEachOperation::SparseBorrowOneMut => {
                self.core_each_borrow(operation, StructuralAccess::MutableBorrow)
            }
            CoreEachOperation::EmptyQuantity
            | CoreEachOperation::FromOneQuantity
            | CoreEachOperation::IntoOneQuantity
            | CoreEachOperation::SplitQuantity
            | CoreEachOperation::MergeQuantity
            | CoreEachOperation::Empty
            | CoreEachOperation::FromOne
            | CoreEachOperation::IntoOne
            | CoreEachOperation::Split
            | CoreEachOperation::Merge
            | CoreEachOperation::ShiftLeft
            | CoreEachOperation::ShiftRight
            | CoreEachOperation::SparseEmpty
            | CoreEachOperation::SparseFromOne
            | CoreEachOperation::SparseFromRange
            | CoreEachOperation::SparseIntoRange
            | CoreEachOperation::SparseMerge
            | CoreEachOperation::SparseSplitOne => self.core_each_transfer_erased(operation),
        }
    }

    fn core_each_retire_empty(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            structural_arguments,
            completion_receipts,
            ..
        });
        let [each_arg] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let claims = complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(each_arg, &mut frontier, &mut consumed)? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        retirement.commit(self)?;
        Ok(())
    }

    fn core_each_borrow(
        &mut self,
        operation: &Operation,
        access: StructuralAccess,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            structural_arguments,
            completion_receipts,
            ..
        });
        if !completion_receipts.is_empty() || structural_arguments.len() != 1 {
            return Err(malformed());
        }
        let result = operation.result.structural().ok_or(malformed())?;
        let (referent_type, result_access) = self.reference_contract(result.structural_type)?;
        if result_access != access {
            return Err(malformed());
        }
        let (referent_qualifications, referent_projected_qualifications) =
            terminal_psi::StructuralPathQualification::select(
                &result.qualifications,
                &result.projected_qualifications,
                &[terminal_psi::StructuralPathSegment::Referent],
            );
        let mut cursor = self.local_structural_identities.cursor();
        let mut referent_value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            referent_type,
            Vec::new(),
        );
        referent_value.qualifications = referent_qualifications;
        referent_value.projected_qualifications = referent_projected_qualifications;
        self.local_structural_identities.commit_cursor(cursor);
        let referent = ReferenceReferent::from_view(referent_value);
        self.install_core_resident_reference(result, referent)
    }

    fn core_each_transfer_erased(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            structural_arguments,
            completion_receipts,
            ..
        });
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let mut value = self.mint_staged(&mut cursor, result.structural_type)?;
        value.qualifications = result.qualifications.to_vec();
        value.projected_qualifications = result.projected_qualifications.to_vec();
        let storage = ConstructorStorage::new(self.account.as_ref());
        let mut claims =
            complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        for binding in &result.claims {
            bind_result_claim(&mut claims, binding, result)?;
        }
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        for argument in structural_arguments {
            if argument.access == StructuralAccess::Owned
                && !self.stage_constructor_operand(argument, &mut frontier, &mut consumed)?
            {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        self.stage_result_affine_frontier(result, &mut frontier, &|region| {
            storage.case_at_projection(self, &value, &region.path)
        })?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        storage.into_detached()?.install(self)?;
        self.structural_values.insert(result.place, value)?;
        retirement.commit(self)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }
}
