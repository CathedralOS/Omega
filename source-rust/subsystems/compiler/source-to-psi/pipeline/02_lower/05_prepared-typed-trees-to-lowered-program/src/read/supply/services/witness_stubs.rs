//! Witness body retention and stub callee construction for boundary/requirement verification.

use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::TerminalCallableTermination;

use super::invocations;
use super::policies::Policy;
use crate::body::{StorageShape, ValueType};
use crate::callables::static_contracts::SourceImplementation;
use crate::publication::identity as foreign;
use crate::publication::reach::SourceInvocation as Invocation;
use crate::read::Program;

impl Program<'_> {
    /// Whether a witness must read row `id`'s body even when its callee
    /// summary is known. Publication needs the body of a requirement, a
    /// provider selection and a selected calling policy, whose plan it
    /// evaluates as the boundary's ABI promise.
    pub(crate) fn keeps_witness_body(&self, id: MachineId) -> bool {
        self.requirements.contains(&id)
            || !self.row_is_read(id)
            || self
                .selections
                .iter()
                .any(|selected| selected.implementation == id)
            || self
                .callables
                .descriptors
                .iter()
                .any(|(_, selection)| selection.machine == id)
            || self.calling_policy_bodies.contains(&id)
            || self.prepared_activation_bodies.contains(&id)
            || self.static_contracts.conformances.iter().any(|question| {
                matches!(question.implementation, SourceImplementation::Machine(body) if body == id)
            })
            || (!self.callback_witnesses.is_empty()
                && self.symbols.get(id).is_some_and(|symbol| {
                    self.typed
                        .executable_application_template(*symbol)
                        .ok()
                        .flatten()
                        .is_some()
                }))
    }

    /// Replace a witness's closed transitive callee with a bodyless requirement
    /// seeded from its already-checked compilation summary (`CalleeSummary`).
    /// Returns `false` when the callee must still read its body
    /// (`keeps_witness_body`).
    pub(crate) fn stub_witness_callee(
        &mut self,
        id: MachineId,
        summaries: &crate::CalleeSummaries,
    ) -> Checked<bool> {
        use crate::body::{CrashCeiling, Termination};

        if self.keeps_witness_body(id) {
            return Ok(false);
        }
        let symbol = *terminal_check_tables::row(&self.symbols, id, id, Construct::Machine)?;
        let Some(summary) = summaries.get(symbol) else {
            return Ok(false);
        };
        let Some(machine) = self.typed.machine_by_symbol(symbol) else {
            return Ok(false);
        };
        if self.is_family_theorem(machine) {
            return Ok(false);
        }
        let (reaches_inferred, invokes_inferred, root_witness_signature) = {
            let signature =
                terminal_check_tables::row(&self.signatures, id, id, Construct::Machine)?;
            let takes_borrow = !signature.borrowed.is_empty()
                || signature
                    .parameters
                    .iter()
                    .any(|parameter| self.value_has_borrowed_leaf(*parameter));
            if signature.result.is_some_and(|result| {
                self.value_has_borrowed_leaf(result)
                    && !summary.all_result_lifetimes_derived_from_inputs
                    && (takes_borrow || !self.value_borrowed_leaves_are_shared_byte_views(result))
            }) {
                return Ok(false);
            }
            // A bodyless requirement invalidates all mutable arguments. The root
            // must check this callee under its declared inputs. Keep any narrower
            // write frame on the root body. A witness needing its field precision
            // can still be judged with the concrete callee.
            let mutable = signature
                .borrowed
                .iter()
                .any(|borrowed| borrowed.access == language_core::ReferenceAccess::Mutable);
            if mutable
                && (summaries.mutable_stubs.is_none()
                    || summary.fixed_root_body.is_none()
                    || self.rigid
                    || crate::is_generic_template(self.typed, machine)
                    || signature.borrowed.iter().any(|formal| {
                        formal.access != language_core::ReferenceAccess::Shared
                            && !signature
                                .parameters
                                .get(formal.position)
                                .is_some_and(|value| {
                                    self.writable_referent_is_loan_free(*value, formal.referent)
                                })
                    }))
            {
                return Ok(false);
            }
            if matches!(signature.crashes, CrashCeiling::Inferred)
                && !summary.crash_routes.iter().all(|bucket| {
                    bucket
                        .alternatives
                        .iter()
                        .all(|guard| matches!(guard, terminal_psi::CrashRouteGuard::Truth))
                })
            {
                return Ok(false);
            }
            if matches!(signature.termination, Termination::Silent)
                && matches!(
                    &summary.envelope.termination,
                    TerminalCallableTermination::Terminates { premises } if !premises.is_empty()
                )
            {
                return Ok(false);
            }
            let root_witness_signature = if mutable && let Some(used) = &summaries.mutable_stubs {
                used.store(true, std::sync::atomic::Ordering::Relaxed);
                if !summary.fixed_inputs_and_full_write_ceiling
                    && let Some(body) = summary.fixed_root_body
                {
                    Some((body, signature.clone()))
                } else {
                    None
                }
            } else {
                None
            };
            (
                matches!(signature.reaches, crate::Ceiling::Inferred),
                matches!(signature.invokes, crate::Ceiling::Inferred),
                root_witness_signature,
            )
        };
        if let Some((body, signature)) = root_witness_signature {
            self.root_witness_callees.push((
                id,
                body,
                signature,
                summary.fixed_root_write_frame.clone().flatten(),
            ));
        }
        let summary_reaches = if reaches_inferred {
            let mut reaches = if summary.envelope.service_reach.is_empty() {
                Vec::new()
            } else {
                summary
                    .envelope
                    .service_reach
                    .iter()
                    .map(|source| self.applied_source_service(id, *source))
                    .collect::<Checked<Vec<_>>>()?
            };
            if reaches.len() > 1 {
                reaches.sort_unstable();
                reaches.dedup();
            }
            Some(reaches)
        } else {
            None
        };
        let summary_invokes = if invokes_inferred {
            let mut entries = if summary.envelope.invocations.is_empty() {
                Vec::new()
            } else {
                summary
                    .envelope
                    .invocations
                    .iter()
                    .filter_map(|entry| match entry {
                        Invocation::Service(service) => Some(*service),
                        Invocation::Parameter(_) | Invocation::ProjectedParameter { .. } => None,
                    })
                    .map(|source| self.applied_source_service(id, source))
                    .collect::<Checked<Vec<_>>>()?
            };
            if entries.len() > 1 {
                entries.sort_unstable();
                entries.dedup();
            }
            Some(entries)
        } else {
            None
        };

        let existing_policy = (summary_reaches.is_none() || summary_invokes.is_none())
            .then(|| {
                self.declared_envelope_policies
                    .get(id)
                    .and_then(Option::as_ref)
                    .cloned()
            })
            .flatten();
        let policy_reach = if summary_reaches.is_some() {
            Some(summary.envelope.service_reach.clone())
        } else if let Some(policy) = &existing_policy {
            policy.reach.clone()
        } else {
            crate::publication::reach::written_ceiling(self.typed, id, symbol)?
        };
        let policy_invokes = if summary_invokes.is_some() {
            summary.envelope.invocations.clone()
        } else if let Some(policy) = &existing_policy {
            policy.invokes.clone().unwrap_or_default()
        } else {
            let authored = self
                .typed
                .signature_invokes
                .span(machine.invokes)
                .ok_or_else(|| foreign(id, "named invocation permission span is stale"))?;
            if authored.is_empty() {
                Vec::new()
            } else {
                let states = self
                    .typed
                    .machine_states
                    .span(machine.states)
                    .ok_or_else(|| foreign(id, "named callable has a stale state span"))?;
                let Some([state]) = states.as_array() else {
                    return Err(foreign(id, "named callable needs one exact entry state"));
                };
                let parameters = self
                    .typed
                    .state_parameters
                    .span(state.parameters)
                    .ok_or_else(|| foreign(id, "named callable has a stale parameter span"))?;
                invocations(self.typed, id, authored, parameters)?
            }
        };

        let signature_mut = self
            .signatures
            .get_mut(id)
            .ok_or_else(|| foreign(id, "stubbed callee has no retained signature"))?;
        if let Some(reaches) = summary_reaches {
            signature_mut.reaches = crate::Ceiling::Authored(reaches);
        }
        if let Some(invokes) = summary_invokes {
            signature_mut.invokes = crate::Ceiling::Authored(invokes);
        }
        if matches!(signature_mut.crashes, CrashCeiling::Inferred) {
            signature_mut.crashes = CrashCeiling::Authored(summary.crash_routes.clone());
        }
        if signature_mut.operational.suspension.is_none() {
            signature_mut.operational.suspension = Some(summary.envelope.suspends);
        }
        if signature_mut.operational.blocking.is_none() {
            signature_mut.operational.blocking = Some(summary.envelope.blocks);
        }
        if matches!(signature_mut.termination, Termination::Silent)
            && matches!(
                summary.envelope.termination,
                TerminalCallableTermination::Terminates { .. }
            )
        {
            signature_mut.termination = Termination::Promised;
        }
        let policy_termination = match signature_mut.termination {
            Termination::Promised => TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
            Termination::Silent => TerminalCallableTermination::NotGuaranteed,
        };
        let policy = Policy {
            reach: policy_reach,
            invokes: Some(policy_invokes),
            suspends: signature_mut.operational.suspension,
            blocks: signature_mut.operational.blocking,
            termination: policy_termination,
        };
        while self.declared_envelope_policies.len() < id.get() as usize {
            self.declared_envelope_policies.push(None);
        }
        *self
            .declared_envelope_policies
            .get_mut(id)
            .ok_or_else(|| foreign(id, "stubbed callee lost its source policy coordinate"))? =
            Some(policy);
        if !summary.completes_normally && !self.non_returning_requirements.contains(&id) {
            self.non_returning_requirements.push(id);
        }
        if !self.requirements.contains(&id) {
            self.requirements.push(id);
        }
        Ok(true)
    }

    /// A bodyless mutable call must not hide a loan stored into its caller.
    /// A slice loan allows writes to the elements rather than the descriptor.
    fn writable_referent_is_loan_free(
        &self,
        value: ValueType,
        referent: crate::body::BorrowedReferent,
    ) -> bool {
        if referent == crate::body::BorrowedReferent::Slice {
            let ValueType::Record(record, ..) = value else {
                return false;
            };
            return self
                .records
                .get(record)
                .is_some_and(|row| match &row.shape {
                    StorageShape::ByteSequence(_) => true,
                    StorageShape::ElementView { element, .. } => {
                        !self.record_has_borrowed_leaf(*element)
                    }
                    _ => false,
                });
        }
        !self.value_has_borrowed_leaf(value)
    }

    fn value_has_borrowed_leaf(&self, value: ValueType) -> bool {
        match value {
            ValueType::Scalar(..) => false,
            ValueType::Rigid(_) => true,
            ValueType::Record(record, ..) => self.record_has_borrowed_leaf(record),
        }
    }

    fn record_has_borrowed_leaf(&self, record: semantic_vocabulary::StructuralTypeId) -> bool {
        let Some(row) = self.records.get(record) else {
            return true;
        };
        match &row.shape {
            StorageShape::Opaque
            | StorageShape::TypeParameter(_)
            | StorageShape::Reference { .. }
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::ElementView { .. } => true,
            StorageShape::ByteSequence(carrier) => matches!(
                carrier,
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
            ),
            StorageShape::FixedArray { element, .. } => self.record_has_borrowed_leaf(*element),
            StorageShape::Record(fields) => fields
                .iter()
                .any(|field| self.value_has_borrowed_leaf(field.value_type)),
            StorageShape::Sum(cases) => cases.iter().any(|case| {
                case.fields
                    .iter()
                    .any(|field| self.value_has_borrowed_leaf(field.value_type))
            }),
            StorageShape::AtomicCell(..) | StorageShape::PrimitiveScalar { .. } => false,
        }
    }

    fn value_borrowed_leaves_are_shared_byte_views(&self, value: ValueType) -> bool {
        match value {
            ValueType::Scalar(..) => true,
            ValueType::Rigid(_) => false,
            ValueType::Record(record, ..) => {
                self.record_borrowed_leaves_are_shared_byte_views(record)
            }
        }
    }

    fn record_borrowed_leaves_are_shared_byte_views(
        &self,
        record: semantic_vocabulary::StructuralTypeId,
    ) -> bool {
        let Some(row) = self.records.get(record) else {
            return false;
        };
        match &row.shape {
            StorageShape::Opaque
            | StorageShape::TypeParameter(_)
            | StorageShape::Reference { .. }
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::ElementView { .. } => false,
            StorageShape::ByteSequence(carrier) => matches!(
                carrier,
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                    | terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    }
            ),
            StorageShape::FixedArray { element, .. } => {
                self.record_borrowed_leaves_are_shared_byte_views(*element)
            }
            StorageShape::Record(fields) => fields
                .iter()
                .all(|field| self.value_borrowed_leaves_are_shared_byte_views(field.value_type)),
            StorageShape::Sum(cases) => cases.iter().all(|case| {
                case.fields
                    .iter()
                    .all(|field| self.value_borrowed_leaves_are_shared_byte_views(field.value_type))
            }),
            StorageShape::AtomicCell(..) | StorageShape::PrimitiveScalar { .. } => true,
        }
    }
}
