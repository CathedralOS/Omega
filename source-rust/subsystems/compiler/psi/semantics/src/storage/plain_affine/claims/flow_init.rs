// Claim flow initialization, fresh-result tracking, relocation, and frontier snapshots.

use super::*;

impl<'shared, 'types> Flow<'shared, 'types> {
    /// Whether this walk checks claim rows the machine already publishes.
    pub(in crate::storage::plain_affine) fn verifies(&self) -> bool {
        self.mode == Mode::Verify
    }

    /// Whether this machine has zero declared, fresh, indexed, or completed
    /// logical claims, so an empty `ClaimsState` stays empty on every reachable
    /// block when `stops_without_claims` is true.
    pub(in crate::storage::plain_affine) fn is_claim_free(&self) -> bool {
        self.fresh_results.is_empty()
            && self.indexed_reserved.is_empty()
            && self.indexed_published.is_empty()
            && self.plan.entry_claims.is_empty()
            && self.plan.block_entry_claims.is_empty()
            && self.plan.loan_completions.is_empty()
    }

    #[cfg(test)]
    pub fn new(
        machine: &TerminalMachine,
        types: &'types [StructuralTypeDeclaration],
        mode: Mode,
        stable_field: impl Fn(&Op) -> Option<(Kind, Option<StructuralTypeId>)>,
    ) -> Result<(Self, ClaimsState), Error> {
        let index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
        Self::new_indexed_with_shared(machine, &index, None, mode, stable_field)
    }

    #[cfg(test)]
    pub(crate) fn new_indexed_with_shared(
        machine: &TerminalMachine,
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'types>,
        shared_catalogue: Option<&'shared SharedClaimCatalogue>,
        mode: Mode,
        stable_field: impl Fn(&Op) -> Option<(Kind, Option<StructuralTypeId>)>,
    ) -> Result<(Self, ClaimsState), Error> {
        Self::new_indexed_with_shared_body(
            machine,
            super::super::body_view::BodyView::Blocks(&machine.blocks),
            types,
            shared_catalogue,
            mode,
            stable_field,
        )
    }

    pub(in crate::storage::plain_affine) fn new_indexed_with_shared_body(
        machine: &TerminalMachine,
        body: super::super::body_view::BodyView<'_>,
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'types>,
        shared_catalogue: Option<&'shared SharedClaimCatalogue>,
        mode: Mode,
        stable_field: impl Fn(&Op) -> Option<(Kind, Option<StructuralTypeId>)>,
    ) -> Result<(Self, ClaimsState), Error> {
        use super::super::body_view::{
            op_tag_declares_fresh_verified_claims, op_tag_is_call,
            op_tag_is_structural_call_result, return_structural_edge,
        };
        let mut catalogue = match shared_catalogue {
            Some(shared) => CatalogueLedger::Shared {
                shared,
                declarations: types.types(),
            },
            None => CatalogueLedger::Owned {
                catalogues: Catalogues::new(types.types())?,
                declarations: types.types(),
            },
        };
        let entry_claims = if mode == Mode::Publish {
            publish_entry_claims(&machine.contract.structural_parameters, &mut catalogue)?
        } else {
            machine.contract.entry_claims.clone()
        };
        let mut assigned = SeenClaimIds::default();
        let mut next = 1;
        let mut check_id = |id: ClaimId| -> Result<(), Error> {
            if !assigned.insert(id) {
                return Err(Error::malformed("claim declaration repeats an identity"));
            }
            next = next.max(
                id.get()
                    .checked_add(1)
                    .ok_or_else(|| Error::malformed("claim identity overflows"))?,
            );
            Ok(())
        };
        let entry_by_place: Option<arena::FlatFnvMap<u64, Vec<usize>>> = if entry_claims.len() > 8 {
            let mut map: arena::FlatFnvMap<u64, Vec<usize>> =
                arena::FlatFnvMap::with_capacity(entry_claims.len());
            for (row_index, row) in entry_claims.iter().enumerate() {
                if let Some(bucket) = map.get_mut(row.input.get()) {
                    bucket.push(row_index);
                } else {
                    map.insert(row.input.get(), vec![row_index]);
                }
            }
            Some(map)
        } else {
            None
        };
        let mut entry_locations = Vec::new();
        for formal in &machine.contract.structural_parameters {
            let rows: Vec<Binding> = match &entry_by_place {
                Some(map) => map
                    .get(formal.place.get())
                    .map(|indices| {
                        indices
                            .iter()
                            .map(|&row_index| {
                                let row = &entry_claims[row_index];
                                Binding {
                                    claim: row.claim,
                                    path: Arc::from(row.path.as_slice()),
                                }
                            })
                            .collect()
                    })
                    .unwrap_or_default(),
                None => entry_claims
                    .iter()
                    .filter(|row| row.input == formal.place)
                    .map(|row| Binding {
                        claim: row.claim,
                        path: Arc::from(row.path.as_slice()),
                    })
                    .collect(),
            };
            let expected = if formal.access == StructuralAccess::Owned {
                catalogue.paths(formal.structural_type)?
            } else {
                &[]
            };
            validate_bindings(expected, &rows)?;
            for row in rows {
                check_id(row.claim)?;
                entry_locations.push(ClaimLocation {
                    identity: row.claim,
                    place: formal.place,
                    path: row.path.to_vec(),
                });
            }
        }
        if entry_claims.len() != entry_locations.len() {
            return Err(Error::malformed("entry claim names an absent formal"));
        }
        let block_by_place: Option<arena::FlatFnvMap<u64, Vec<usize>>> =
            if mode != Mode::Publish && machine.block_entry_claims.len() > 8 {
                let mut map: arena::FlatFnvMap<u64, Vec<usize>> =
                    arena::FlatFnvMap::with_capacity(machine.block_entry_claims.len());
                for (row_index, row) in machine.block_entry_claims.iter().enumerate() {
                    if let Some(bucket) = map.get_mut(row.input.get()) {
                        bucket.push(row_index);
                    } else {
                        map.insert(row.input.get(), vec![row_index]);
                    }
                }
                Some(map)
            } else {
                None
            };
        let mut block_claims = Vec::new();
        for block_slot in 0..body.block_count() {
            for formal in body.block_structural_parameters(block_slot) {
                let expected = if formal.access == StructuralAccess::Owned {
                    catalogue.paths(formal.structural_type)?
                } else {
                    &[]
                };
                let rows = if mode == Mode::Publish {
                    expected
                        .iter()
                        .map(|path| {
                            Ok(Binding {
                                claim: fresh(&mut next)?,
                                path: path.clone(),
                            })
                        })
                        .collect::<Result<Vec<_>, Error>>()?
                } else {
                    match &block_by_place {
                        Some(map) => map
                            .get(formal.place.get())
                            .map(|indices| {
                                indices
                                    .iter()
                                    .map(|&row_index| {
                                        let row = &machine.block_entry_claims[row_index];
                                        Binding {
                                            claim: row.claim,
                                            path: Arc::from(row.path.as_slice()),
                                        }
                                    })
                                    .collect()
                            })
                            .unwrap_or_default(),
                        None => machine
                            .block_entry_claims
                            .iter()
                            .filter(|row| row.input == formal.place)
                            .map(|row| Binding {
                                claim: row.claim,
                                path: Arc::from(row.path.as_slice()),
                            })
                            .collect(),
                    }
                };
                validate_bindings(expected, &rows)?;
                for row in rows {
                    if !assigned.insert(row.claim) {
                        return Err(Error::malformed("block claim repeats an identity"));
                    }
                    block_claims.push(EntryClaim {
                        claim: row.claim,
                        input: formal.place,
                        path: row.path.as_ref().into(),
                    });
                }
            }
        }
        if mode == Mode::Verify && block_claims.len() != machine.block_entry_claims.len() {
            return Err(Error::malformed("block claim names an absent formal"));
        }
        let mut fresh_results = BindingTable::default();
        let mut guarded_result_claims: Vec<(ClaimId, OperationId)> = Vec::new();
        let mut last_structural_op: Option<OperationId> = None;
        let mut needs_op_dup_check = false;
        for block_slot in 0..body.block_count() {
            for op_index in 0..body.block_op_count(block_slot) {
                let Some(result) = body.op_structural_result_at(block_slot, op_index) else {
                    continue;
                };
                let op_id = body.op_id_at(block_slot, op_index);
                if let Some(previous) = last_structural_op
                    && op_id <= previous
                {
                    needs_op_dup_check = true;
                }
                last_structural_op = Some(op_id);
                let expected = catalogue.paths(result.structural_type)?;
                let has_case_claim = expected
                    .iter()
                    .any(|path| path.iter().any(|segment| matches!(segment, Path::Case(_))));
                let (is_call_result, is_lent_move) = match body.slab_op_row(block_slot, op_index) {
                    Some((_, row)) => {
                        let Some(tag) = row.op_tag() else {
                            return Err(Error::malformed("corrupt wave slab operation tag"));
                        };
                        let call_result = op_tag_is_structural_call_result(tag);
                        let lent_move = !call_result
                            && has_case_claim
                            && tag == terminal_psi::machines::body_slab::OpTag::MoveStructuralField
                            && {
                                let operation = body.op_ref_at(block_slot, op_index)?;
                                matches!(
                                    &operation.kind,
                                    Op::MoveStructuralField { source, path, .. }
                                        if path.contains(&Path::Referent)
                                            || machine.signature_structural_parameter(*source).is_some_and(
                                                |parameter| parameter.access == StructuralAccess::MutableBorrow,
                                            )
                                )
                            };
                        (call_result, lent_move)
                    }
                    None => {
                        let operation = body.op_ref_at(block_slot, op_index)?;
                        let call_result = matches!(
                            operation.kind,
                            Op::CallStructural { .. }
                                | Op::CallStructuralWithScalarArguments { .. }
                                | Op::CallMachine { .. }
                                | Op::BoundaryCall { .. }
                        );
                        let lent_move = !call_result
                            && has_case_claim
                            && matches!(
                                &operation.kind,
                                Op::MoveStructuralField { source, path, .. }
                                    if path.contains(&Path::Referent)
                                        || machine.signature_structural_parameter(*source).is_some_and(
                                            |parameter| parameter.access == StructuralAccess::MutableBorrow,
                                        )
                            );
                        (call_result, lent_move)
                    }
                };
                if mode == Mode::Publish {
                    if !expected.is_empty() {
                        let rows = expected
                            .iter()
                            .map(|path| {
                                Ok(Binding {
                                    claim: fresh(&mut next)?,
                                    path: path.clone(),
                                })
                            })
                            .collect::<Result<Vec<_>, Error>>()?;
                        if is_call_result {
                            let operation = body.op_ref_at(block_slot, op_index)?;
                            let transports_result = stable_field(&operation.kind)
                                .is_some_and(|(kind, _)| matches!(kind, Kind::Take | Kind::Swap));
                            validate_binding_paths(expected, &rows, !transports_result)?;
                        }
                        if has_case_claim && (is_call_result || is_lent_move) {
                            guarded_result_claims.extend(rows.iter().map(|row| (row.claim, op_id)));
                        }
                        fresh_results.push(op_id, &rows);
                    }
                } else {
                    let mut transports_result = false;
                    if is_call_result {
                        let operation = body.op_ref_at(block_slot, op_index)?;
                        transports_result = stable_field(&operation.kind)
                            .is_some_and(|(kind, _)| matches!(kind, Kind::Take | Kind::Swap));
                        validate_binding_paths(expected, &result.claims, !transports_result)?;
                    }
                    if !result.claims.is_empty() {
                        if has_case_claim
                            && ((is_call_result && !transports_result) || is_lent_move)
                        {
                            guarded_result_claims
                                .extend(result.claims.iter().map(|row| (row.claim, op_id)));
                        }
                        fresh_results.push(op_id, &result.claims);
                    }
                }
            }
        }
        if needs_op_dup_check {
            let mut structural_op_ids: Vec<OperationId> = Vec::new();
            for block_slot in 0..body.block_count() {
                for op_index in 0..body.block_op_count(block_slot) {
                    if body.op_structural_result_at(block_slot, op_index).is_some() {
                        structural_op_ids.push(body.op_id_at(block_slot, op_index));
                    }
                }
            }
            structural_op_ids.sort_unstable();
            if structural_op_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(Error::malformed("claim results repeat an operation"));
            }
        }
        fresh_results.sort_unique("claim results repeat an operation")?;
        guarded_result_claims.sort_unstable_by_key(|&(claim, _)| claim);
        guarded_result_claims.dedup_by_key(|(claim, _)| *claim);
        // A runtime-indexed stable write or swap re-issues its whole array
        // field's claims. Publication reserves those names for every such
        // accessor; verification reads the rows the walk must reproduce.
        let mut indexed_reserved = BindingTable::default();
        let (indexed_published, call_published): (Vec<_>, Vec<_>) =
            if machine.loan_completions.is_empty() {
                (Vec::new(), Vec::new())
            } else {
                let mut stable_ops: arena::FlatFnvMap<u64, ()> = arena::FlatFnvMap::default();
                for block_slot in 0..body.block_count() {
                    for op_index in 0..body.block_op_count(block_slot) {
                        if let Some((_, row)) = body.slab_op_row(block_slot, op_index) {
                            let Some(tag) = row.op_tag() else {
                                return Err(Error::malformed("corrupt wave slab operation tag"));
                            };
                            if !op_tag_is_call(tag) {
                                continue;
                            }
                        }
                        let operation = body.op_ref_at(block_slot, op_index)?;
                        if stable_field(&operation.kind).is_some() {
                            stable_ops.insert(operation.id.get(), ());
                        }
                    }
                }
                machine
                    .loan_completions
                    .iter()
                    .partition(|row| stable_ops.contains_key(row.operation.get()))
            };
        if mode == Mode::Publish {
            for block_slot in 0..body.block_count() {
                for op_index in 0..body.block_op_count(block_slot) {
                    if let Some((_, row)) = body.slab_op_row(block_slot, op_index) {
                        let Some(tag) = row.op_tag() else {
                            return Err(Error::malformed("corrupt wave slab operation tag"));
                        };
                        if !op_tag_is_call(tag) {
                            continue;
                        }
                    }
                    let operation = body.op_ref_at(block_slot, op_index)?;
                    let Some((Kind::Write | Kind::Swap, Some(field))) =
                        stable_field(&operation.kind)
                    else {
                        continue;
                    };
                    let rows = catalogue
                        .paths(field)?
                        .iter()
                        .map(|path| {
                            Ok(Binding {
                                claim: fresh(&mut next)?,
                                path: path.clone(),
                            })
                        })
                        .collect::<Result<Vec<_>, Error>>()?;
                    if !rows.is_empty() {
                        indexed_reserved.push(operation.id, &rows);
                    }
                }
            }
            indexed_reserved.sort_unique("indexed claim reservations repeat an operation")?;
        }
        let indexed_published = indexed_published.into_iter().cloned().collect::<Vec<_>>();
        for claim in indexed_published.iter().flat_map(|row| &row.claims) {
            if !assigned.insert(claim.claim) {
                return Err(Error::malformed(
                    "an indexed completion repeats a claim identity",
                ));
            }
        }
        let loan_completions = prepare_loan_completions_body(
            machine,
            body,
            types,
            &mut catalogue,
            mode,
            &mut next,
            &call_published,
        )?;
        if mode == Mode::Verify && !loan_completions.is_empty() {
            // A handback creates caller-local names, even when the callee
            // restores the same tag. Transport operations reuse names and
            // therefore do not declare new identities here.
            for block_slot in 0..body.block_count() {
                for op_index in 0..body.block_op_count(block_slot) {
                    if let Some((_, row)) = body.slab_op_row(block_slot, op_index) {
                        if row.result_kind != 2 {
                            continue;
                        }
                        let Some(tag) = row.op_tag() else {
                            return Err(Error::malformed("corrupt wave slab operation tag"));
                        };
                        if !op_tag_declares_fresh_verified_claims(tag) {
                            continue;
                        }
                    }
                    let operation = body.op_ref_at(block_slot, op_index)?;
                    let Some(result) = operation.result.as_structural() else {
                        continue;
                    };
                    match &operation.kind {
                        Op::CallStructural { .. }
                        | Op::CallStructuralWithScalarArguments { .. }
                        | Op::CallMachine { .. }
                        | Op::BoundaryCall { .. } => {
                            assigned.extend(result.claims.iter().map(|binding| binding.claim));
                        }
                        Op::MoveStructuralField { source, path, .. }
                            if path.contains(&Path::Referent)
                                || machine.signature_structural_parameter(*source).is_some_and(
                                    |parameter| parameter.access == StructuralAccess::MutableBorrow,
                                ) =>
                        {
                            assigned.extend(result.claims.iter().map(|binding| binding.claim));
                        }
                        Op::EstablishRecord { .. } | Op::EstablishStructuralCase { .. } => {
                            assigned.extend(
                                result
                                    .claims
                                    .iter()
                                    .filter(|binding| binding.path.is_empty())
                                    .map(|binding| binding.claim),
                            );
                        }
                        Op::CpuSupports { .. }
                        | Op::ActivateTaskRegister { .. }
                        | Op::PackedIntegerUnary { .. }
                        | Op::PackedIntegerBinary { .. }
                        | Op::PackedIntegerTernary { .. }
                        | Op::PackedFloatUnary { .. }
                        | Op::PackedFloatBinary { .. }
                        | Op::PackedFloatTernary { .. }
                        | Op::ReadTaskRegister { .. }
                        | Op::ReloadSegmentDescriptors { .. }
                        | Op::ReadSegmentSelector { .. }
                        | Op::ReadScalarApplication { .. }
                        | Op::EstablishNativeCodeLayout { .. }
                        | Op::MachineAddress { .. }
                        | Op::BorrowAt { .. }
                        | Op::UpgradeMutability { .. }
                        | Op::StorageAddress { .. }
                        | Op::StorageAlignment { .. }
                        | Op::FixedArrayLength { .. }
                        | Op::GlobalDescriptorTable { .. }
                        | Op::FxState { .. }
                        | Op::EstablishAccessReference { .. }
                        | Op::EstablishReference { .. }
                        | Op::ReleaseReference { .. }
                        | Op::EstablishScalarArray { .. }
                        | Op::EstablishActivationClaim { .. }
                        | Op::ReleaseActivationClaim { .. }
                        | Op::SplitActivationClaim { .. }
                        | Op::MergeActivationClaim { .. }
                        | Op::EstablishStructuralArray { .. }
                        | Op::EstablishZeroedStructural { .. }
                        | Op::EstablishStructuralLocal { .. }
                        | Op::EstablishPrimitiveLocal { .. }
                        | Op::PrimitiveScalarRead { .. }
                        | Op::StructuralByteSequenceFieldLength { .. }
                        | Op::StructuralByteSequenceFieldByteStore { .. }
                        | Op::WriteOnlyPrimitiveStore { .. }
                        | Op::ByteSequenceStore { .. }
                        | Op::StructuralByteSequenceFieldStore { .. }
                        | Op::StructuralByteViewFieldStore { .. }
                        | Op::StructuralByteSequenceFieldRead { .. }
                        | Op::StructuralScalarFieldStore { .. }
                        | Op::MoveStructuralField { .. }
                        | Op::StoreStructuralField { .. }
                        | Op::EstablishScalarCase { .. }
                        | Op::StructuralCaseMembership { .. }
                        | Op::MoveStructuralValue { .. }
                        | Op::DecomposeStructuralValue { .. }
                        | Op::TransformContent { .. }
                        | Op::StructuralLeafCopy { .. }
                        | Op::StructuralCaseLeafCopy { .. }
                        | Op::EstablishByteSequenceConcatenation { .. }
                        | Op::EstablishByteSequenceLiteral { .. }
                        | Op::ByteSequenceLength { .. }
                        | Op::ByteSequenceRead { .. }
                        | Op::ByteSequenceWrite { .. }
                        | Op::ByteSequenceSubslice { .. }
                        | Op::ByteSequencePredicate { .. }
                        | Op::ByteSequenceEqual { .. }
                        | Op::EstablishElementView { .. }
                        | Op::EstablishMutableElementView { .. }
                        | Op::ElementViewLength { .. }
                        | Op::ElementViewRead { .. }
                        | Op::ElementViewSubslice { .. }
                        | Op::ElementViewFixedArray { .. }
                        | Op::ElementViewWrite { .. }
                        | Op::EstablishTrivialAffineLocal { .. }
                        | Op::SelectMachine { .. }
                        | Op::Call { .. }
                        | Op::CallUnit { .. }
                        | Op::CallStructuralScalar { .. }
                        | Op::PortWrite { .. }
                        | Op::RegisterAccess { .. }
                        | Op::IntegerConstant { .. }
                        | Op::BooleanConstant { .. }
                        | Op::IeeeFloatConstant { .. }
                        | Op::FloatResultPolicy { .. }
                        | Op::IeeeFloatCompare { .. }
                        | Op::ScalarRepresentationView { .. }
                        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | Op::ScalarStructuralField { .. }
                        | Op::BooleanNot { .. }
                        | Op::BooleanEqual { .. }
                        | Op::IntegerEqual { .. }
                        | Op::IntegerLessThan { .. }
                        | Op::IntegerLessOrEqual { .. }
                        | Op::IntegerBitwiseNot { .. }
                        | Op::IntegerBitOp { .. }
                        | Op::IntegerWiden { .. }
                        | Op::IntegerExactCast { .. }
                        | Op::IntegerBitwiseAnd { .. }
                        | Op::IntegerBitwiseOr { .. }
                        | Op::IntegerBitwiseXor { .. }
                        | Op::WrappingIntegerShiftLeft { .. }
                        | Op::WrappingIntegerShiftRight { .. }
                        | Op::ExactIntegerShiftLeft { .. }
                        | Op::ExactIntegerShiftRight { .. }
                        | Op::ExactIntegerAdd { .. }
                        | Op::ExactIntegerSubtract { .. }
                        | Op::ExactIntegerMultiply { .. }
                        | Op::ExactIntegerDivide { .. }
                        | Op::ExactIntegerRemainder { .. }
                        | Op::WrappingIntegerDivide { .. }
                        | Op::WrappingIntegerRemainder { .. }
                        | Op::SaturatingIntegerDivide { .. }
                        | Op::SaturatingIntegerRemainder { .. }
                        | Op::WrappingIntegerAdd { .. }
                        | Op::SaturatingIntegerAdd { .. }
                        | Op::WrappingIntegerSubtract { .. }
                        | Op::SaturatingIntegerSubtract { .. }
                        | Op::WrappingIntegerMultiply { .. }
                        | Op::SaturatingIntegerMultiply { .. }
                        | Op::TrappingInteger { .. }
                        | Op::AtomicAccess { .. }
                        | Op::AtomicFence { .. }
                        | Op::ScalarSelect { .. }
                        | Op::ScalarClassify { .. }
                        | Op::ScalarDeclassify { .. }
                        | Op::ReclassifyStorage { .. } => {}
                    }
                }
            }
            if loan_completions
                .iter()
                .flat_map(|row| &row.claims)
                .any(|binding| !assigned.insert(binding.claim))
            {
                return Err(Error::malformed(
                    "loan completion reuses a declared claim identity",
                ));
            }
        }
        let claim_ids: Vec<ClaimId> = entry_claims
            .iter()
            .chain(&block_claims)
            .map(|row| row.claim)
            .chain(
                fresh_results
                    .all_bindings()
                    .iter()
                    .map(|binding| binding.claim),
            )
            .chain(
                loan_completions
                    .iter()
                    .chain(&indexed_published)
                    .flat_map(|row| row.claims.iter().map(|binding| binding.claim)),
            )
            .chain(
                indexed_reserved
                    .all_bindings()
                    .iter()
                    .map(|binding| binding.claim),
            )
            .collect();
        let mut state = ClaimsState::new(machine, claim_ids)?;
        state.put_batch(entry_locations)?;
        let operation_results = BindingTable::default();
        let mut return_edges = Vec::new();
        for block_slot in 0..body.block_count() {
            if let Some(edge) = return_structural_edge(body, block_slot)? {
                return_edges.push(edge);
            }
        }
        let mut returned_claims = BindingTable::from_keys(return_edges);
        returned_claims.sort_unique("claim returns repeat an edge")?;
        let mut disposable_type_parameters = Vec::new();
        let is_disposable_param =
            |ty: StructuralTypeId| types.find(ty).is_some_and(is_disposable_type_parameter);
        for formal in &machine.contract.structural_parameters {
            if formal.access == StructuralAccess::Owned
                && is_disposable_param(formal.structural_type)
            {
                disposable_type_parameters.push(formal.place);
            }
        }
        for block_slot in 0..body.block_count() {
            for formal in body.block_structural_parameters(block_slot) {
                if formal.access == StructuralAccess::Owned
                    && is_disposable_param(formal.structural_type)
                {
                    disposable_type_parameters.push(formal.place);
                }
            }
        }
        for block_slot in 0..body.block_count() {
            for op_index in 0..body.block_op_count(block_slot) {
                if let Some(result) = body.op_structural_result_at(block_slot, op_index)
                    && is_disposable_param(result.structural_type)
                {
                    disposable_type_parameters.push(result.place);
                }
            }
        }
        sort_dedup_if_needed(&mut disposable_type_parameters);
        Ok((
            Self {
                resident_claim_words: Arc::default(),
                mode,
                catalogues: catalogue,
                fresh_results,
                guarded_result_claims: guarded_result_claims.into_boxed_slice(),
                indexed_reserved,
                indexed_published,
                disposable_type_parameters,
                plan: ClaimsPlan {
                    loan_completions,
                    entry_claims,
                    block_entry_claims: block_claims,
                    operation_results,
                    returned_claims,
                    ..ClaimsPlan::default()
                },
            },
            state,
        ))
    }
    pub(super) fn fresh_result(&self, operation: OperationId) -> Option<&[Binding]> {
        self.fresh_results.get(operation)
    }
    pub(super) fn record_result(
        &mut self,
        operation: &Operation,
        state: &ClaimsState,
    ) -> Result<(), Error> {
        if let Some(result) = operation.result.as_structural() {
            if !state.has_claims_at(result.place) {
                if self.mode == Mode::Verify && !result.claims.is_empty() {
                    return Err(Error::malformed(
                        "operation result claims do not match transported custody",
                    ));
                }
                return Ok(());
            }
            if self.mode == Mode::Verify {
                if !state.matches_bindings(result.place, &result.claims) {
                    return Err(Error::malformed(
                        "operation result claims do not match transported custody",
                    ));
                }
                self.plan
                    .operation_results
                    .set_or_insert(operation.id, &result.claims);
            } else {
                let catalogue = self.catalogues.paths(result.structural_type)?;
                let bindings = state.under_interned(result.place, catalogue);
                self.plan
                    .operation_results
                    .set_or_insert(operation.id, &bindings);
            }
        }
        Ok(())
    }
    pub(super) fn relocate(
        state: &mut ClaimsState,
        argument: &StructuralArgument,
        destination: PlaceId,
        prefix: &[Path],
    ) -> Result<(), Error> {
        state.relocate_from(argument, destination, prefix)
    }
    pub(super) fn snapshot(&mut self, site: InvocationSite, state: &ClaimsState, settled: bool) {
        if settled {
            self.plan.record_frontier(site, state);
        }
    }
}
