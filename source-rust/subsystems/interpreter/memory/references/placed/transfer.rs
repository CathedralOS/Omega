// Executes structural `Read`, `Take`, `Write`, and `Swap` ownership transfers on frame-backed placed RAM fields.

use super::{AccessRamHome, AccessReference, AccessStorage};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::custody::{bind_result_claim, complete_claims, project_structural_value};
use crate::engine::execution::TerminalExecution;
use crate::storage::record::storage::{ConstructorStorage, ConstructorValue};
use access_vocabulary::ObservationModel;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    AccessRamFieldCorrespondence, Operation, OperationKind, StructuralAccess,
    StructuralPathQualification, StructuralPathSegment, TerminalAccessFieldPlan,
    TerminalAccessViewPlan, TerminalAccessorKind,
};

impl TerminalExecution<'_> {
    pub(super) fn transfer_placed_value(
        &mut self,
        operation: &Operation,
        plan: &TerminalAccessViewPlan,
        field: &TerminalAccessFieldPlan,
        kind: TerminalAccessorKind,
        ram: &AccessReference,
        source: &AccessRamFieldCorrespondence,
        value_type: StructuralTypeId,
    ) -> Result<(), TerminalInterpretError> {
        let AccessStorage::Ram {
            correspondence,
            home:
                AccessRamHome::Frame {
                    depth,
                    place,
                    allocation,
                    ..
                },
            ..
        } = &ram.storage
        else {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placed structural transfer requires an owned RAM allocation",
            ));
        };
        let mut path = vec![StructuralPathSegment::Field(field.schema_field)];
        path.extend_from_slice(&ram.projection);
        let types = self.structural_types();
        let selected = project_structural_value(&types, &ram.source, &path)?;
        let region =
            terminal_semantics::reference_storage_region(types, ram.source.structural_type, &path)
                .ok_or(malformed())?;
        let (size, _) =
            terminal_semantics::reference_storage_layout(types, value_type).ok_or(malformed())?;
        let end = region.byte_offset.checked_add(size).ok_or(malformed())?;
        if selected.structural_type != value_type
            || region.scalar.is_some()
            || size == 0
            || region.byte_length != size
            || end > correspondence.source_byte_length
        {
            return Err(malformed());
        }

        let access = plan.placement.access();
        let key = access
            .plan()
            .entries()
            .get(field.access_slot as usize)
            .ok_or(malformed())?
            .key();
        // The region grants one policy across its complete range. The machine may
        // transfer a multiword record in several equally aligned units.
        let supplied = access.field_region(key).ok_or(malformed())?;
        let unit = u64::from(source.transfer_width_bits / 8);
        if supplied.observation() != ObservationModel::Stable
            || unit == 0
            || !source.transfer_width_bits.is_multiple_of(8)
            || !size.is_multiple_of(unit)
            || region.byte_offset < supplied.byte_offset()
            || end
                > supplied
                    .byte_offset()
                    .checked_add(supplied.byte_length())
                    .ok_or(malformed())?
        {
            return Err(malformed());
        }
        ram.authorize_ram_transfer(
            plan,
            field,
            kind,
            region.byte_offset,
            source.transfer_width_bits,
        )?;

        let OperationKind::BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        if !arguments.is_empty() {
            return Err(malformed());
        }
        let resident = self.structural_declaration(value_type)?;
        let copyable = resident.is_copyable();
        let result = operation.result.structural();
        if !matches!(
            (&operation.result, kind),
            (
                terminal_psi::OperationResult::Unit,
                TerminalAccessorKind::Write
            ) | (
                terminal_psi::OperationResult::Structural(_),
                TerminalAccessorKind::Read
                    | TerminalAccessorKind::Take
                    | TerminalAccessorKind::Swap
            )
        ) || (kind == TerminalAccessorKind::Read && !copyable)
            || result.is_some_and(|result| {
                result.structural_type != value_type
                    || result.multiplicity != resident.multiplicity
                    || self.result_place_in_use(result.place)
                    || !result.qualification_establishments.is_empty()
                    || !result
                        .qualifications
                        .iter()
                        .all(|domain| selected.qualifications.contains(domain))
                    || !result
                        .projected_qualifications
                        .iter()
                        .all(|row| selected.projected_qualifications.contains(row))
            })
        {
            return Err(malformed());
        }
        let incoming = match (kind, structural_arguments.as_slice()) {
            (TerminalAccessorKind::Write | TerminalAccessorKind::Swap, [_, value])
                if value.access == StructuralAccess::Owned =>
            {
                Some(value)
            }
            (TerminalAccessorKind::Take | TerminalAccessorKind::Read, [_]) => None,
            _ => return Err(malformed()),
        };
        let hole = StructuralRuntimePlace::from(&selected);
        // A host-backed cell is tied to the original address. Returning its binding
        // would let a displaced record observe later writes to its old home.
        if matches!(
            kind,
            TerminalAccessorKind::Take | TerminalAccessorKind::Swap
        ) && self.contains_resident_cells(&hole)
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placed ownership transfer requires guest-owned structural cells",
            ));
        }
        let local_owner = (*depth == self.call_stack.current()).then_some(*place);
        let local_path = hole
            .path
            .strip_prefix(allocation.path.as_slice())
            .ok_or(malformed())?;
        let mut claims = self.live_claims.clone();
        let mut frontier = self.live_affine_frontier.clone();
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        // A runtime-indexed transfer names no element's claim. Its completion
        // retires every claim of the local array field it selects from; the
        // displaced value takes the published fresh names, and the completion
        // applied after the transfer re-issues the field's claims.
        let completions = self.loan_completions_for_operation(operation.id)?;
        let reissued = local_owner.is_some_and(|owner| {
            completions.iter().any(|completion| {
                completion.place == owner && local_path.starts_with(&completion.path)
            })
        });
        if reissued {
            claims.retain(|_, claim| {
                !completions.iter().any(|completion| {
                    claim.place == Some(completion.place)
                        && claim.path.starts_with(&completion.path)
                })
            });
        }
        let mut consumed = Vec::new();

        // Stage the displaced value and its replacement against the same
        // live backing. Swap can then retire both sources before publishing.
        let mut identity_cursor = self.local_structural_identities.cursor();
        let returned = if let Some(result) = result {
            let mut returned = selected.clone();
            returned.opaque_identity = self
                .local_structural_identities
                .allocate_staged(&mut identity_cursor)?;
            returned.path.clear();
            storage.stage_subtree(
                self,
                &hole,
                &StructuralRuntimePlace::from(&returned),
                kind != TerminalAccessorKind::Read,
            )?;
            if let Some(place) = local_owner
                && kind != TerminalAccessorKind::Read
                && !reissued
            {
                claims = self.stage_window_move_custody(
                    place,
                    local_path,
                    &hole,
                    result,
                    &mut frontier,
                )?;
            } else {
                for binding in self.active_claims_in_value(&selected, &result.claims)? {
                    bind_result_claim(&mut claims, &binding, result)?;
                }
                self.stage_result_affine_frontier(result, &mut frontier, &|row| {
                    self.stored_case_at_value(&selected, &row.path)
                })?;
            }
            Some((result.place, returned))
        } else {
            None
        };
        claims = complete_claims(&claims, structural_arguments, completion_receipts)?;
        if let Some(argument) = incoming {
            let child = ConstructorValue::resolve(self, argument)?;
            let (required, projected_required) = StructuralPathQualification::select_restorable(
                &ram.source.qualifications,
                &ram.source.projected_qualifications,
                &path,
            )
            .ok_or(malformed())?;
            let (whole, projected) = child.memberships();
            if child.structural_type() != value_type
                || !required.iter().all(|domain| whole.contains(domain))
                || !projected_required.iter().all(|row| projected.contains(row))
            {
                return Err(malformed());
            }
            if let ConstructorValue::Access(value) = &child
                && value.opaque_identity == selected.opaque_identity
                && terminal_semantics::structural_paths_may_overlap(&value.path, &selected.path)
            {
                return Err(malformed());
            }
            storage.stage(self, argument, &child, &hole, !copyable)?;
            if !copyable
                && !self.stage_constructor_operand(argument, &mut frontier, &mut consumed)?
            {
                return Err(malformed());
            }
        }
        if let (Some(argument), Some(place)) = (incoming, local_owner) {
            self.restore_store_frontier(&mut frontier, place, local_path, &hole, value_type)?;
            self.require_owned_value_claims(argument)?;
            self.stage_window_store_claims(
                &mut claims,
                place,
                allocation,
                local_path,
                &hole,
                argument,
                &mut frontier,
            )?;
        }
        let operands = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        if incoming.is_some() {
            storage.preserve_replaced_residents(self, &hole)?;
        }
        let retirement = (kind != TerminalAccessorKind::Read)
            .then(|| self.prepare_subtree_retirement(&hole))
            .transpose()?;
        operands.commit(self)?;
        if let Some(retirement) = retirement {
            self.prune_subtree(retirement)?;
        }
        storage.publish(self)?;
        if let Some((place, value)) = returned {
            self.structural_values.insert(place, value)?;
        }
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        self.complete_loan_custody(&completions)?;
        Ok(())
    }
}
