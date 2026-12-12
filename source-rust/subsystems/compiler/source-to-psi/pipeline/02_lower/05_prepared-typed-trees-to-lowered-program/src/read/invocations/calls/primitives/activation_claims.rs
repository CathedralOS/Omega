//! Bounded activation-local storage (resources/activation_storage.md). The
//! exact sealed core declarations in `activation.omg` are not calls: a claim
//! is established, lent and released by its own Terminal operation, so the
//! claim never leaves the activation that pays its bound.
use super::*;
use crate::StorageShape;
use language_core::ReferenceAccess;
use language_core::sealed_intrinsics::{ActivationClaimOperation, SealedIntrinsic};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarTerm, ScalarType};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

impl Program<'_> {
    pub(super) fn activation_claim(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let typed = self.typed;
        let Some(declaration) = self
            .entered_machine(call.target)
            .and_then(|symbol| typed.machine_by_symbol(symbol))
        else {
            return Ok(None);
        };
        let Some(SealedIntrinsic::ActivationClaim(operation)) =
            typed.sealed_callable(declaration.symbol)
        else {
            return Ok(None);
        };
        let foreign = |reason| identity(id, reason);
        if call.has_evidence_arguments {
            return Err(crate::reject(
                id,
                source,
                "activation claim operation does not accept evidence arguments",
            ));
        }
        if call.conflicting_metadata {
            return Err(foreign(
                "activation claim operation carries conflicting call metadata",
            ));
        }
        // `Activation::try_claim` and `ActivationClaim::bytes` name their
        // owning core data as a static qualifier, never as a runtime value.
        if call.runtime_receiver
            && (!declaration.attached_data_symbol.is_valid()
                || call.receiver != Some(declaration.attached_data_symbol))
        {
            return Err(crate::reject(
                id,
                source,
                "activation claim operation has a runtime receiver",
            ));
        }
        self.visible_to(id, declaration.symbol)?;
        self.direct_selection(id, call.target, call.selection, call.binding)?;
        let header = typed
            .bodyless_callable_signature(call.application, call.target)
            .map_err(foreign)?
            .ok_or_else(|| {
                foreign("activation claim operation lacks its checked applied declaration")
            })?;
        if !self.owns_call_arguments(
            id,
            call.application,
            declaration.symbol,
            call.authored_arguments,
        ) {
            return Err(foreign(
                "activation claim operands belong to another application",
            ));
        }
        let [argument] = call.arguments else {
            return Err(crate::reject(
                id,
                source,
                "activation claim operation needs one argument",
            ));
        };
        let mut formals = typed.state_signature_parameters(header).iter();
        let (Some(formal_param), None) = (formals.next(), formals.next()) else {
            return Err(foreign("activation claim operation lost its formal"));
        };
        let formal = formal_param.type_reference;
        let declared = self.result_type(id, header.return_type)?;
        let u64_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"));
        let kind = match operation {
            ActivationClaimOperation::TryClaim => {
                let bound = self.activation_claim_bound(id, declaration.symbol, call, source)?;
                let committed =
                    self.expression(id, slots, *argument, Some(ValueType::plain(u64_scalar)))?;
                if committed.result != Some(ValueType::plain(u64_scalar)) {
                    return Err(crate::reject(
                        id,
                        source,
                        "an activation claim's committed extent must be a plain u64",
                    ));
                }
                if declared.is_none() {
                    return Err(foreign("activation claim lost its attempt result"));
                }
                let backing = self.activation_backing_record(bound);
                ExpressionKind::EstablishActivationClaim {
                    bound,
                    committed: Box::new(committed),
                    backing,
                }
            }
            ActivationClaimOperation::Release => {
                let formal_type = self.local_type(id, formal)?;
                let claim = self.expression(id, slots, *argument, Some(formal_type))?;
                if !self.same_type(claim.result, formal_type) || declared.is_some() {
                    return Err(crate::reject(
                        id,
                        source,
                        "activation release takes exactly one owned claim",
                    ));
                }
                return Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::ReleaseActivationClaim {
                        claim: Box::new(claim),
                    },
                    result: None,
                    source,
                }));
            }
            ActivationClaimOperation::Bytes => {
                return self
                    .activation_claim_bytes(id, slots, *argument, formal, declared, source)
                    .map(Some);
            }
        };
        Ok(Some(Expression {
            call_context: None,
            kind,
            result: declared,
            source,
        }))
    }

    /// The closed `Bound` the caller supplies. Only a closed static byte
    /// extent can enter the activation's stack demand before storage exists.
    fn activation_claim_bound(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
        call: &StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<u64> {
        let caller = self.machine_symbol(id)?;
        let application = self.application_arguments(
            id,
            caller,
            target,
            call.application,
            call.authored_arguments,
        )?;
        if !application.types.is_empty()
            || !application.callables.is_empty()
            || !application.proofs.is_empty()
        {
            return Err(crate::reject(
                id,
                source,
                "an activation claim takes only its static bound",
            ));
        }
        let [crate::read::applications::ValueArgument::Scalar(term)] =
            application.values.as_slice()
        else {
            return Err(crate::reject(
                id,
                source,
                "an activation claim needs exactly one scalar static bound",
            ));
        };
        match term {
            ScalarTerm::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } => u64::try_from(*value)
                .map_err(|_| crate::reject(id, source, "an activation claim bound exceeds u64")),
            _ => Err(crate::reject(
                id,
                source,
                "an activation claim bound must be a closed static byte extent",
            )),
        }
    }

    /// The owned byte row that reserves a claim's whole bound.
    fn activation_backing_record(&mut self, bound: u64) -> semantic_vocabulary::StructuralTypeId {
        let insert_at = match self
            .activation_backings
            .binary_search_by_key(&bound, |&(known, _)| known)
        {
            Ok(index) => return self.activation_backings[index].1,
            Err(index) => index,
        };
        let carrier = ByteSequenceCarrier::BoundedOwned { capacity: bound };
        let record_type = crate::body::RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            cleanup: None,
            identity: format!("activation storage backing of {bound} bytes"),
            shape: StorageShape::ByteSequence(carrier),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let source = crate::read::places::RecordSource {
            constant_input_owner: None,
            declaration: SymbolHandle::invalid(),
            cleanup: None,
            application: None,
            region_owner: SymbolHandle::invalid(),
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        let row = self.push_record_row(record_type, source);
        self.activation_backings.insert(insert_at, (bound, row));
        row
    }

    /// `ActivationClaim::bytes(@mutable claim)` reborrows the claim's whole
    /// committed window. The view's loan is the borrow of the claim, so the
    /// claim cannot release or move while the view is live.
    fn activation_claim_bytes(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        argument: ExpressionHandle,
        formal: TypeReferenceHandle,
        declared: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let foreign = |reason| identity(id, reason);
        let Some(ValueType::Record(result_row, _, _)) = declared else {
            return Err(foreign("activation bytes lost its view result type"));
        };
        if !matches!(
            self.data_type(id, result_row)?.shape,
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            })
        ) {
            return Err(foreign("activation bytes must return a mutable byte view"));
        }
        let formal_type = self.local_type(id, formal)?;
        let Some((claim_type, StructuralAccess::MutableBorrow)) =
            self.reference_referent(id, formal_type)?
        else {
            return Err(foreign("activation bytes must borrow its claim mutably"));
        };
        let borrowed = crate::Borrowed {
            proof_fields: Vec::new(),
            position: 0,
            access: ReferenceAccess::Mutable,
            referent: crate::body::BorrowedReferent::Value,
            regions: formal_type.regions(),
            home: None,
        };
        let (lent, _) = self.lent(id, slots, argument, &borrowed, claim_type)?;
        if !matches!(lent.kind, ExpressionKind::Borrow { .. }) {
            return Err(foreign("activation bytes did not borrow its claim"));
        }
        self.check_lent_actuals(id, slots, std::slice::from_ref(&lent))?;
        let ExpressionKind::Borrow { place, .. } = lent.kind else {
            return Err(foreign("activation bytes did not borrow its claim"));
        };
        let element = {
            let reference = self.byte_view_element_type(id, result_row)?;
            let value = self.value_type(id, reference)?;
            self.storage_type(id, reference, value)?
        };
        let regions = self.formed_loan_regions(id, slots, &place)?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::CollectionView {
                base: place,
                access: ReferenceAccess::Mutable,
                element,
                contract: None,
            },
            result: Some(ValueType::Record(
                result_row,
                crate::body::Qualification::NONE,
                regions,
            )),
            source,
        })
    }
}
