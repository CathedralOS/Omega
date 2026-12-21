// Establishes borrowed external provider views (`AccessStorage::External`) by checking provider compatibility and staging the ready or rejected sum case.

use super::{AccessReference, AccessStorage};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::record::storage::ConstructorStorage;
use crate::storage::runtime_rows::RuntimeRows;
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralAffineDiscard, StructuralPathSegment,
    TerminalAccessLifecyclePlan,
};

impl TerminalExecution<'_> {
    pub(crate) fn establish_access_view(
        &mut self,
        operation: &Operation,
        plan: &TerminalAccessLifecyclePlan,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments, structural_arguments, completion_receipts, ..
        });
        let [source, profile_argument] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let result = self.require_fresh_access_result(operation)?;
        if !arguments.is_empty()
            || !matches!(source.access, terminal_psi::reading_borrow_pair_pattern!())
            || profile_argument.access != StructuralAccess::SharedBorrow
            || !completion_receipts.is_empty()
            || !result.claims.is_empty()
        {
            return Err(malformed());
        }
        let program = std::sync::Arc::clone(&self.program);
        terminal_semantics::validate_access_view_content(&program.catalogs, plan)
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
        let terminal_semantics::AccessResultContract::View {
            result: declared,
            ready,
            rejected,
            failures,
            carrier,
            access,
        } = terminal_semantics::access_result_contract(&program.catalogs, plan)
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?
        else {
            return Err(malformed());
        };
        if source.access != access {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "borrowed placement changed its declared result contract",
            ));
        }
        crate::storage_providers::validate_access_result_contract(
            result,
            declared,
            Some("borrowed placement changed its declared result contract"),
        )?;
        let backing = self
            .resolve_reference_call_arguments(std::slice::from_ref(source))?
            .pop()
            .ok_or(malformed())?;
        let profile = self.resolve_live_projection(
            profile_argument.place,
            &profile_argument.path,
            profile_argument.access,
        )?;
        let (binding, supplied) = self.lifecycle_profile(plan, 0, &backing, &profile)?;
        let assessment = self
            .provider_storage
            .prepare_view(binding, &supplied, &plan.placement)?;
        let mut identity_cursor = self.local_structural_identities.cursor();
        let value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        let root = StructuralRuntimePlace::from(&value);
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        match assessment {
            Ok(compatibility) => {
                let [field] = ready.fields.as_slice() else {
                    return Err(malformed());
                };
                storage.stage_case(root, result.structural_type, ready.id)?;
                let mut presentation = backing.clone();
                presentation.structural_type = carrier;
                presentation.qualifications.clear();
                presentation.projected_qualifications.clear();
                let captured = AccessReference {
                    storage: AccessStorage::External {
                        carrier,
                        owner: StructuralRuntimePlace::from(&backing),
                        binding,
                        compatibility,
                    },
                    presentation,
                    access,
                    selected_field: None,
                    projection: Vec::new(),
                    source: backing.clone(),
                };
                self.validate_access_backing(&captured)?;
                storage.stage_reference(
                    StructuralRuntimePlace {
                        opaque_identity: value.opaque_identity,
                        path: vec![
                            StructuralPathSegment::Case(ready.id),
                            StructuralPathSegment::Field(field.identity),
                        ],
                    },
                    crate::storage::reference::ReferenceReferent {
                        placed: Some(captured),
                        ..crate::storage::reference::ReferenceReferent::from_view(backing)
                    },
                )?;
            }
            Err(rejection) => {
                let [_, reason_field] = rejected.fields.as_slice() else {
                    return Err(malformed());
                };
                storage.stage_case(root, result.structural_type, rejected.id)?;
                crate::storage::provider_storage::initialization::stage_rejection_failure(
                    &mut storage,
                    rejection,
                    failures,
                    reason_field,
                    value.opaque_identity,
                    rejected.id,
                )?;
            }
        }
        storage.validate_projected_memberships(self, &value, &result.projected_qualifications)?;
        let mut frontier = self.live_affine_frontier.clone();
        self.stage_result_affine_frontier(
            result,
            &mut frontier,
            &|region: &StructuralAffineDiscard| {
                storage.case_at_projection(self, &value, &region.path)
            },
        )?;
        let storage = storage.into_detached()?;
        let mut value_row = RuntimeRows::from_rows(self.account.as_ref(), [(result.place, value)])?;
        self.structural_values.validate_append(&value_row)?;
        storage.install(self)?;
        self.structural_values.append(&mut value_row)?;
        self.live_affine_frontier = frontier;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }
}
