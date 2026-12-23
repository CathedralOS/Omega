// Narrowed borrowed byte-view derivation (`ByteSequenceSubslice`) across contiguous, array, owner, and representation bindings.

use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use semantic_vocabulary::{IntegerSign, IntegerType, ValueId};
use terminal_psi::{Operation, OperationKind, StructuralAccess};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::execution::{TerminalExecution, operation_kind};

impl TerminalExecution<'_> {
    pub(crate) fn execute_byte_sequence_subslice(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => ByteSequenceSubslice { source, start, end, length, .. });
        let result = operation.result.structural().ok_or(malformed())?;
        let count_type = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| malformed())?;
        let count = |operand: &ValueId| -> Result<usize, TerminalInterpretError> {
            usize::try_from(self.unsigned_integer_value(*operand, count_type)?)
                .map_err(|_| malformed())
        };
        let start = count(start)?;
        let end = count(end)?;
        let length = count(length)?;
        let access = terminal_semantics::descriptor_results::descriptor_value_access_in(
            self.structural_types(),
            result.structural_type,
            result.multiplicity,
        )
        .ok_or(malformed())?;
        let mutable = access == StructuralAccess::MutableBorrow;
        self.validate_descriptor_borrow(source, access)?;
        let source_value = self.resolve_live_projection(source.place, &source.path, access)?;
        let binding = self.byte_descriptor_binding(source, &source_value)?;
        let source_length = self.byte_descriptor_length(&binding, &source_value)?;
        let machine = self.program.verified_machine(self.current_machine)?;
        if !machine.structural_place(result.place).is_some_and(|place| {
            place.kind.as_operation_result() == Some((operation.id, result.structural_type))
        }) || !matches!(
            self.structural_types().get(&result.structural_type),
            Some(declaration)
                if declaration.shape.is_borrowed_byte_view()
        ) || u64::try_from(length).ok() != Some(source_length)
            || start > end
            || end > length
            || !terminal_semantics::descriptor_reborrow_matches(
                self.structural_types(),
                source_value.structural_type,
                source.access,
                Some(binding.access()),
                result.structural_type,
                access,
            )
            || (mutable && !source_value.qualifications.is_empty())
            || !matches!(
                result.multiplicity,
                terminal_psi::nonlinear_multiplicity_pair_pattern!()
            )
            || !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || !result.claims.is_empty()
            || crate::engine::custody::place_is_claimed(&self.live_claims, source.place)
            || crate::engine::custody::place_is_claimed(&self.live_claims, result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        // Overwriting an existing destination place is only valid when the previous value was an
        // unqualified minted descriptor whose home matches the stored binding.
        let replacing = match (
            self.structural_values.get(&result.place),
            self.byte_sequence_values.get(&result.place),
        ) {
            (None, None) => false,
            (Some(previous), Some(ByteSequenceBinding::Immutable(bytes)))
                if *previous
                    == TerminalStructuralValue::minted(
                        previous.opaque_identity,
                        result.structural_type,
                        Vec::new(),
                    )
                    && bytes.matches_bound_descriptor_home(previous, previous) =>
            {
                true
            }
            (Some(previous), Some(binding @ ByteSequenceBinding::Representation(_)))
                if *previous
                    == TerminalStructuralValue::minted(
                        previous.opaque_identity,
                        result.structural_type,
                        Vec::new(),
                    )
                    && binding.matches_shared_home(previous) =>
            {
                true
            }
            _ => return Err(malformed()),
        };
        // Stage identity minting on a cursor so a failing narrow never consumes a structural identity.
        let mut identity_cursor = self.local_structural_identities.cursor();
        let destination = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        let (destination, view) = self.narrow_byte_sequence_binding(
            &binding,
            &source_value,
            start..end,
            if mutable {
                StructuralAccess::MutableBorrow
            } else {
                StructuralAccess::SharedBorrow
            },
            destination,
        )?;
        if replacing {
            self.byte_sequence_values.insert(result.place, view)?;
            self.structural_values.insert(result.place, destination)?;
        } else {
            let mut staged_bytes = crate::storage::runtime_rows::DensePlaceRows::from_rows(
                self.account.as_ref(),
                [(result.place, view)],
            )?;
            let mut staged_value = crate::storage::runtime_rows::DensePlaceRows::from_rows(
                self.account.as_ref(),
                [(result.place, destination)],
            )?;
            self.byte_sequence_values.validate_append(&staged_bytes)?;
            self.structural_values.validate_append(&staged_value)?;
            self.byte_sequence_values.append(&mut staged_bytes)?;
            self.structural_values.append(&mut staged_value)?;
        }
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        self.track_affine_result(result);
        Ok(())
    }
    pub(crate) fn narrow_byte_sequence_binding(
        &self,
        binding: &ByteSequenceBinding,
        source: &TerminalStructuralValue,
        window: std::ops::Range<usize>,
        access: StructuralAccess,
        destination: TerminalStructuralValue,
    ) -> Result<(TerminalStructuralValue, ByteSequenceBinding), TerminalInterpretError> {
        if window.start > window.end
            || !matches!(access, terminal_psi::reading_borrow_pair_pattern!())
            || !terminal_semantics::descriptor_reborrow_matches(
                self.structural_types(),
                source.structural_type,
                access,
                Some(binding.access()),
                destination.structural_type,
                access,
            )
            || (access != StructuralAccess::SharedBorrow && !source.qualifications.is_empty())
            || !destination.qualifications.is_empty()
            || !self
                .structural_types()
                .get(&destination.structural_type)
                .is_some_and(|row| row.shape.is_borrowed_byte_view())
        {
            return Err(malformed());
        }
        let shared;
        let binding = if access == StructuralAccess::SharedBorrow {
            shared = self.reborrow_byte_sequence_binding(binding, source, access)?;
            &shared
        } else {
            binding
        };
        let narrowed = match binding {
            ByteSequenceBinding::Representation(view)
                if crate::storage::reference::access_covers(view.access(), access) =>
            {
                if !view.matches_descriptor_home(source) {
                    return Err(malformed());
                }
                let narrowed = view
                    .subslice(window.start, window.end, access)
                    .ok_or(malformed())?;
                ByteSequenceBinding::Representation(std::sync::Arc::new(
                    narrowed.with_descriptor_home(destination.clone()),
                ))
            }
            ByteSequenceBinding::Immutable(bytes) if access == StructuralAccess::SharedBorrow => {
                if !bytes.matches_descriptor_home(source) {
                    return Err(malformed());
                }
                ByteSequenceBinding::Immutable(
                    bytes
                        .subslice(window.start, window.end)
                        .ok_or(malformed())?,
                )
            }
            ByteSequenceBinding::MutableArray {
                array,
                array_type,
                offset,
                length,
                referent,
                ..
            } => {
                binding.validate_mutable_referent(self, source)?;
                let start = u64::try_from(window.start).map_err(|_| malformed())?;
                let end = u64::try_from(window.end).map_err(|_| malformed())?;
                if end > *length {
                    return Err(malformed());
                }
                let start = offset.checked_add(start).ok_or(malformed())?;
                let end = offset.checked_add(end).ok_or(malformed())?;
                if usize::try_from(end).map_err(|_| malformed())?
                    > self.stored_byte_array_length(array)?
                {
                    return Err(malformed());
                }
                if access == StructuralAccess::MutableBorrow {
                    let mut path = Vec::with_capacity(array.referent.path.len() + 1);
                    path.extend_from_slice(&array.referent.path);
                    path.push(terminal_psi::StructuralPathSegment::FixedRange { start, end });
                    let referent = TerminalStructuralValue {
                        opaque_identity: referent.opaque_identity,
                        structural_type: referent.structural_type,
                        qualifications: referent.qualifications.clone(),
                        projected_qualifications: referent.projected_qualifications.clone(),
                        path,
                    };
                    let narrowed = ByteSequenceBinding::MutableArray {
                        array: array.clone(),
                        array_type: *array_type,
                        offset: start,
                        length: end - start,
                        referent,
                        descriptor_home: Some(destination.clone()),
                    };
                    narrowed.validate_mutable_referent(self, &destination)?;
                    narrowed
                } else {
                    ByteSequenceBinding::Immutable(self.stored_byte_array_snapshot(
                        array,
                        usize::try_from(start).map_err(|_| malformed())?,
                        usize::try_from(end).map_err(|_| malformed())?,
                    )?)
                }
            }
            // A bounded owned buffer can only be reborrowed as a full-length mutable owner window;
            // narrowing it to a strict subrange would break its capacity and ownership invariants.
            ByteSequenceBinding::MutableOwner { .. }
                if window.start == 0
                    && u64::try_from(window.end).ok()
                        == Some(self.byte_descriptor_length(binding, source)?) =>
            {
                binding.validate_mutable_referent(self, source)?;
                binding.clone().with_descriptor_home(destination.clone())
            }
            ByteSequenceBinding::Immutable(_)
            | ByteSequenceBinding::Representation(_)
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => {
                return Err(malformed());
            }
        };
        let narrowed = match narrowed {
            ByteSequenceBinding::Immutable(bytes) => {
                ByteSequenceBinding::Immutable(bytes.with_descriptor_home(destination.clone()))
            }
            binding @ ByteSequenceBinding::Representation(_)
            | binding @ ByteSequenceBinding::MutableArray { .. }
            | binding @ ByteSequenceBinding::MutableField { .. }
            | binding @ ByteSequenceBinding::MutableOwner { .. } => binding,
        };
        Ok((destination, narrowed))
    }
}
