// ClaimsPlan installation, shared claim catalogues, and contract/callable claim publication.

use super::*;

impl ClaimsPlan {
    pub fn call_transfers_at(&self, site: InvocationSite) -> Option<&[ClaimTransfer]> {
        self.call_transfers.get(site).map(Vec::as_slice)
    }
    pub fn record_call_transfers(&mut self, site: InvocationSite, transfers: Vec<ClaimTransfer>) {
        self.call_transfers.insert(site, transfers);
    }
    pub fn completion_receipts_at(&self, site: InvocationSite) -> Option<&[CompletionReceipt]> {
        self.completion_receipts.get(site).map(Vec::as_slice)
    }
    pub fn record_completion_receipts(
        &mut self,
        site: InvocationSite,
        receipts: Vec<CompletionReceipt>,
    ) {
        self.completion_receipts.insert(site, receipts);
    }
    pub fn has_operation_result_claims(&self) -> bool {
        !self.operation_results.all_bindings().is_empty()
    }
    pub fn has_completion_receipts(&self) -> bool {
        !self.completion_receipts.is_empty()
    }
    pub fn call_frontier(&self, site: InvocationSite) -> Option<&[Arc<ClaimLocation>]> {
        let &(start, len) = self.frontiers.get(site)?;
        let start = start as usize;
        Some(&self.frontier_locations[start..start + len as usize])
    }
    pub fn call_is_unreachable(&self, site: InvocationSite) -> bool {
        self.unreachable.contains(site)
    }
    pub(super) fn record_frontier(&mut self, site: InvocationSite, state: &ClaimsState) {
        let offset = self.frontier_locations.len();
        self.frontier_locations.extend(state.live().cloned());
        let added = &mut self.frontier_locations[offset..];
        if added.len() > 1 && !added.is_sorted_by_key(|location| location.identity) {
            added.sort_unstable_by_key(|location| location.identity);
        }
        let start = u32::try_from(offset).expect("claim frontier location pool exceeds u32");
        let frontier_location_count = u32::try_from(self.frontier_locations.len() - offset)
            .expect("claim frontier slice exceeds u32");
        self.frontiers
            .insert(site, (start, frontier_location_count));
    }
    pub(super) fn mark_unreachable(&mut self, site: InvocationSite) {
        self.unreachable.insert(site, ());
    }
    pub fn released_claim_at(&self, site: InvocationSite) -> Option<ClaimId> {
        self.released_claims.get(site).copied()
    }
    pub(super) fn record_released_claim(&mut self, site: InvocationSite, claim: ClaimId) {
        self.released_claims.insert(site, claim);
    }
    /// Writes the planned claim rows into `machine`. Returns whether a boundary
    /// call's completion receipts changed: of all these rows, only receipts are
    /// read by the borrowed-storage descriptor rows, so a machine that returns
    /// `true` must be passed to `ModuleAnalyses::from_reusable` as mutated.
    pub fn install(&self, machine: &mut TerminalMachine) -> Result<bool, Error> {
        let mut receipts_changed = false;
        if machine.contract.entry_claims != self.entry_claims {
            machine.contract.entry_claims.clone_from(&self.entry_claims);
        }
        if machine.loan_completions.as_ref() != self.loan_completions.as_slice() {
            machine.loan_completions = self.loan_completions.clone().into();
        }
        if machine.block_entry_claims.as_ref() != self.block_entry_claims.as_slice() {
            machine.block_entry_claims = self.block_entry_claims.clone().into();
        }
        let has_op_results = !self.operation_results.all_bindings().is_empty();
        let has_call_transfers = !self.call_transfers.is_empty();
        let has_receipts = !self.completion_receipts.is_empty();
        let has_released = !self.released_claims.is_empty();
        let has_returned = !self.returned_claims.all_bindings().is_empty();
        for block in &mut machine.blocks {
            for operation in &mut block.operations {
                if let Some(existing) = operation.result.as_structural() {
                    let planned = if has_op_results {
                        self.operation_results.get(operation.id).unwrap_or(&[])
                    } else {
                        &[]
                    };
                    if existing.claims.as_slice() != planned
                        && let Some(result) = operation.result.structural_mut()
                    {
                        result.claims.clear();
                        result.claims.extend_from_slice(planned);
                    }
                }
                match &mut operation.kind {
                    Op::CallUnit {
                        claim_transfers, ..
                    }
                    | Op::CallStructuralScalar {
                        claim_transfers, ..
                    }
                    | Op::CallStructural {
                        claim_transfers, ..
                    }
                    | Op::CallStructuralWithScalarArguments {
                        claim_transfers, ..
                    }
                    | Op::CallMachine {
                        claim_transfers, ..
                    } => {
                        let planned = if has_call_transfers {
                            self.call_transfers_at(InvocationSite::Operation(operation.id))
                                .unwrap_or(&[])
                        } else {
                            &[]
                        };
                        if claim_transfers.as_slice() != planned {
                            claim_transfers.clear();
                            claim_transfers.extend_from_slice(planned);
                        }
                    }
                    Op::ReleaseActivationClaim { claim, .. } => {
                        if has_released
                            && let Some(released) =
                                self.released_claim_at(InvocationSite::Operation(operation.id))
                        {
                            *claim = released;
                        }
                    }
                    Op::BoundaryCall {
                        completion_receipts,
                        ..
                    } => {
                        let planned = if has_receipts {
                            self.completion_receipts_at(InvocationSite::Operation(operation.id))
                                .unwrap_or(&[])
                        } else {
                            &[]
                        };
                        if completion_receipts.as_slice() != planned {
                            completion_receipts.clear();
                            completion_receipts.extend_from_slice(planned);
                            receipts_changed = true;
                        }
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
                    | Op::EstablishStructuralCase { .. }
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
                    | Op::EstablishRecord { .. }
                    | Op::SelectMachine { .. }
                    | Op::Call { .. }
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
            for (edge, actions) in block.terminator.cleanup_rosters_mut() {
                for (ordinal, action) in actions.iter_mut().enumerate() {
                    if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                        let site = InvocationSite::Cleanup {
                            edge,
                            action_ordinal: u32::try_from(ordinal)
                                .map_err(|_| Error::malformed("cleanup claim ordinal overflows"))?,
                        };
                        let planned = if has_call_transfers {
                            self.call_transfers_at(site).unwrap_or(&[])
                        } else {
                            &[]
                        };
                        if cleanup.claim_transfers.as_slice() != planned {
                            cleanup.claim_transfers.clear();
                            cleanup.claim_transfers.extend_from_slice(planned);
                        }
                    }
                }
            }
            if let Terminator::InvokeNoNormal {
                edge,
                claim_transfers,
                ..
            } = &mut block.terminator
            {
                let planned = if has_call_transfers {
                    self.call_transfers_at(InvocationSite::InvokeNoNormal(*edge))
                        .unwrap_or(&[])
                } else {
                    &[]
                };
                if claim_transfers.as_slice() != planned {
                    claim_transfers.clear();
                    claim_transfers.extend_from_slice(planned);
                }
            }
            if let Terminator::ReturnStructural {
                edge,
                returned_claims,
                ..
            } = &mut block.terminator
            {
                let planned = if has_returned {
                    self.returned_claims.get(*edge).unwrap_or(&[])
                } else {
                    &[]
                };
                if returned_claims.as_slice() != planned {
                    returned_claims.clear();
                    returned_claims.extend_from_slice(planned);
                }
            }
        }
        Ok(receipts_changed)
    }
}

impl SharedClaimCatalogue {
    pub(crate) fn new(types: &[StructuralTypeDeclaration]) -> Result<Self, Error> {
        let mut sorted_entries: Vec<(StructuralTypeId, usize)> = types
            .iter()
            .enumerate()
            .map(|(index, row)| (row.id, index))
            .collect();
        if sorted_entries.len() > 1 && !sorted_entries.windows(2).all(|pair| pair[0].0 < pair[1].0)
        {
            if !sorted_entries.is_sorted_by_key(|&(id, _)| id) {
                sorted_entries.sort_unstable_by_key(|&(id, _)| id);
            }
            if sorted_entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(Error::malformed(
                    "claim catalogue repeats a structural type",
                ));
            }
        }
        let paths_by_slot = (0..sorted_entries.len())
            .map(|_| std::sync::OnceLock::new())
            .collect();
        let roster =
            crate::owned_structure::ClaimRoster::prepare(types).map_err(Error::malformed)?;
        Ok(Self {
            sorted_entries: Arc::from(sorted_entries),
            paths_by_slot,
            roster,
        })
    }

    fn declaration<'types>(
        &self,
        declarations: &'types [StructuralTypeDeclaration],
        identity: StructuralTypeId,
    ) -> Option<&'types StructuralTypeDeclaration> {
        let position = self
            .sorted_entries
            .binary_search_by_key(&identity, |&(id, _)| id)
            .ok()?;
        declarations.get(self.sorted_entries[position].1)
    }

    pub(super) fn paths(
        &self,
        declarations: &[StructuralTypeDeclaration],
        root: StructuralTypeId,
    ) -> Result<&[Arc<[Path]>], Error> {
        let position = self
            .sorted_entries
            .binary_search_by_key(&root, |&(id, _)| id)
            .map_err(|_| Error::malformed("claim catalogue names an absent structural type"))?;
        match self.paths_by_slot[position].get_or_init(|| {
            let lookup = |identity| self.declaration(declarations, identity);
            let claim_types = crate::owned_structure::ClaimTypes::prepared(&lookup, &self.roster);
            crate::owned_structure::claim_catalogue(&claim_types, root, usize::MAX)
                .map(|paths| paths.into_iter().map(Arc::from).collect())
                .map_err(Error::malformed)
        }) {
            Ok(paths) => Ok(paths.as_ref()),
            Err(error) => Err(error.clone()),
        }
    }

    pub(super) fn zero_establishes_linear_claim(
        &self,
        declarations: &[StructuralTypeDeclaration],
        root: StructuralTypeId,
    ) -> Result<bool, Error> {
        let lookup = |identity| self.declaration(declarations, identity);
        let claim_types = crate::owned_structure::ClaimTypes::prepared(&lookup, &self.roster);
        crate::owned_structure::zero_establishes_linear_claim(&claim_types, root)
            .map_err(Error::malformed)
    }
}

impl<'types> Catalogues<'types> {
    pub(super) fn new(types: &'types [StructuralTypeDeclaration]) -> Result<Self, Error> {
        let mut rows = types
            .iter()
            .map(|row| TypeClaims {
                structural_type: row.id,
                paths: None,
            })
            .collect::<Vec<_>>();
        if rows.len() > 1
            && !rows
                .windows(2)
                .all(|pair| pair[0].structural_type < pair[1].structural_type)
        {
            if !rows.is_sorted_by_key(|row| row.structural_type) {
                rows.sort_unstable_by_key(|row| row.structural_type);
            }
            if rows
                .windows(2)
                .any(|pair| pair[0].structural_type == pair[1].structural_type)
            {
                return Err(Error::malformed(
                    "claim catalogue repeats a structural type",
                ));
            }
        }
        Ok(Self {
            rows,
            types: crate::owned_structure::ClaimTypes::new(types).map_err(Error::malformed)?,
        })
    }
    pub(super) fn paths(&mut self, root: StructuralTypeId) -> Result<&[Arc<[Path]>], Error> {
        let position = self
            .rows
            .binary_search_by_key(&root, |row| row.structural_type)
            .map_err(|_| Error::malformed("claim catalogue names an absent structural type"))?;
        let paths = &mut self.rows[position].paths;
        if paths.is_none() {
            *paths = Some(
                crate::owned_structure::claim_catalogue(&self.types, root, usize::MAX)
                    .map(|rows| rows.into_iter().map(Arc::from).collect())
                    .map_err(Error::malformed)?,
            );
        }
        Ok(paths.as_deref().expect("queried claim catalogue retained"))
    }
}

impl<'shared, 'types> CatalogueLedger<'shared, 'types> {
    pub(super) fn paths(&mut self, root: StructuralTypeId) -> Result<&[Arc<[Path]>], Error> {
        match self {
            Self::Shared {
                shared,
                declarations,
            } => shared.paths(declarations, root),
            Self::Owned { catalogues, .. } => catalogues.paths(root),
        }
    }

    pub(super) fn zero_establishes_linear_claim(
        &self,
        root: StructuralTypeId,
    ) -> Result<bool, Error> {
        match self {
            Self::Shared {
                shared,
                declarations,
            } => shared.zero_establishes_linear_claim(declarations, root),
            Self::Owned { catalogues, .. } => {
                crate::owned_structure::zero_establishes_linear_claim(&catalogues.types, root)
                    .map_err(Error::malformed)
            }
        }
    }

    pub(super) fn declarations(&self) -> &'types [StructuralTypeDeclaration] {
        match self {
            Self::Shared { declarations, .. } => declarations,
            Self::Owned { declarations, .. } => declarations,
        }
    }
}

#[inline]
pub(super) fn is_disposable_type_parameter(declaration: &StructuralTypeDeclaration) -> bool {
    matches!(
        declaration.shape,
        terminal_psi::StructuralTypeShape::TypeParameter
    ) && declaration.multiplicity != terminal_psi::StructuralMultiplicity::Linear
}
/// The storage an access names: itself, or for a path through a reference,
/// the reference's exact backing when the caller resolved one.
pub(super) fn backing<'a>(
    place: PlaceId,
    path: &'a [Path],
    window: Option<&'a (PlaceId, Vec<Path>)>,
) -> Option<(PlaceId, &'a [Path])> {
    if path.contains(&Path::Referent) {
        window.map(|(place, path)| (*place, path.as_slice()))
    } else {
        Some((place, path))
    }
}
pub(super) fn fresh(next: &mut u64) -> Result<ClaimId, Error> {
    let id = ClaimId::new(*next).ok_or_else(|| Error::malformed("claim identity overflows"))?;
    *next = next
        .checked_add(1)
        .ok_or_else(|| Error::malformed("claim identity overflows"))?;
    Ok(id)
}
pub(super) fn validate_bindings<P: AsRef<[Path]>>(
    expected: &[P],
    supplied: &[Binding],
) -> Result<(), Error> {
    validate_binding_paths(expected, supplied, true)
}

/// A known value carries its active case's paths. An incoming unknown value
/// needs a guarded binding for every potentially active claim in its type.
pub(super) fn validate_binding_paths<P: AsRef<[Path]>>(
    expected: &[P],
    supplied: &[Binding],
    complete: bool,
) -> Result<(), Error> {
    if supplied.is_empty() {
        return if complete && !expected.is_empty() {
            Err(Error::malformed(
                "claim bindings do not cover the exact guarded type catalogue",
            ))
        } else {
            Ok(())
        };
    }
    if supplied.len() == 1 {
        let valid = (!complete || expected.len() == 1)
            && expected
                .iter()
                .any(|path| path.as_ref() == supplied[0].path.as_ref());
        return if valid {
            Ok(())
        } else {
            Err(Error::malformed(
                "claim bindings do not cover the exact guarded type catalogue",
            ))
        };
    }
    if (complete && supplied.len() != expected.len())
        || supplied
            .windows(2)
            .any(|rows| rows[0].claim >= rows[1].claim)
    {
        return Err(Error::malformed(
            "claim bindings do not cover the exact guarded type catalogue",
        ));
    }
    if complete
        && expected.len() == supplied.len()
        && expected
            .iter()
            .zip(supplied)
            .all(|(expected_path, row)| expected_path.as_ref() == row.path.as_ref())
    {
        return Ok(());
    }
    let mut paths = supplied
        .iter()
        .map(|row| row.path.as_ref())
        .collect::<Vec<_>>();
    if !paths.is_sorted() {
        paths.sort_unstable();
    }
    if paths.windows(2).any(|pair| pair[0] == pair[1])
        || expected
            .iter()
            .filter(|path| paths.binary_search(&path.as_ref()).is_ok())
            .count()
            != paths.len()
    {
        return Err(Error::malformed(
            "claim bindings do not cover the exact guarded type catalogue",
        ));
    }
    Ok(())
}

/// Header claims name parameter custody and possible returned paths, without
/// granting an implementation or saying that every outcome selects each path.
pub fn publish_contract_claims(
    contract: &mut MachineContract,
    types: &[StructuralTypeDeclaration],
) -> Result<(), Error> {
    let mut catalogue = CatalogueLedger::Owned {
        catalogues: Catalogues::new(types)?,
        declarations: types,
    };
    publish_claims(contract, &mut catalogue)
}

/// A stored machine publishes the same owned parameter and result paths as
/// its checked signature. Its caller supplies live claim IDs at those paths.
pub fn publish_callable_claims(
    contracts: &mut [terminal_psi::TerminalCallableContract],
    types: &[StructuralTypeDeclaration],
) -> Result<(), Error> {
    if contracts.is_empty() {
        return Ok(());
    }
    let mut catalogue = CatalogueLedger::Owned {
        catalogues: Catalogues::new(types)?,
        declarations: types,
    };
    for contract in contracts {
        publish_claims(&mut contract.proof, &mut catalogue)?;
        let mut entries = Vec::new();
        for (index, parameter) in contract.structural_parameters.iter().enumerate() {
            if parameter.access == StructuralAccess::Owned {
                let argument_index = u32::try_from(index).map_err(|_| {
                    Error::malformed("callable structural argument index overflows")
                })?;
                for path in catalogue.paths(parameter.structural_type)? {
                    entries.push(terminal_psi::TerminalDynamicClaimPath {
                        root: argument_index,
                        path: path.to_vec(),
                    });
                }
            }
        }
        contract.entry_claim_paths = entries;
        contract.result_claim_paths = match contract.result.structural() {
            Some(carrier) => catalogue
                .paths(carrier)?
                .iter()
                .map(|path| path.to_vec())
                .collect(),
            None => Vec::new(),
        };
    }
    Ok(())
}

pub(super) fn publish_entry_claims(
    structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    catalogue: &mut CatalogueLedger<'_, '_>,
) -> Result<Vec<EntryClaim>, Error> {
    let mut next = 1;
    let mut entries = Vec::new();
    for formal in structural_parameters {
        if formal.access != StructuralAccess::Owned {
            continue;
        }
        for path in catalogue.paths(formal.structural_type)? {
            entries.push(EntryClaim {
                claim: fresh(&mut next)?,
                input: formal.place,
                path: path.as_ref().into(),
            });
        }
    }
    Ok(entries)
}

fn publish_claims(
    contract: &mut MachineContract,
    catalogue: &mut CatalogueLedger<'_, '_>,
) -> Result<(), Error> {
    contract.entry_claims = publish_entry_claims(&contract.structural_parameters, catalogue)?;
    Ok(())
}

/// A normal call can replace the contents of an exclusive argument. Bind the
/// possible new claims to the exact region of the caller that it borrowed.
pub(super) fn prepare_loan_completions_body(
    machine: &TerminalMachine,
    body: super::super::body_view::BodyView<'_>,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    catalogue: &mut CatalogueLedger<'_, '_>,
    mode: Mode,
    next: &mut u64,
    published: &[&terminal_psi::LoanCompletion],
) -> Result<Vec<terminal_psi::LoanCompletion>, Error> {
    let mut requests = Vec::new();
    for block_slot in 0..body.block_count() {
        for op_index in 0..body.block_op_count(block_slot) {
            let op_id = body.op_id_at(block_slot, op_index);
            for argument in body.op_call_arguments_at(block_slot, op_index) {
                if argument.access != StructuralAccess::MutableBorrow
                    || body
                        .structural_parameter(machine, argument.place)
                        .is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
                {
                    continue;
                }
                let root =
                    machine
                        .structural_place_type(argument.place)
                        .ok_or(Error::malformed(
                            "exclusive call argument has no storage type",
                        ))?;
                if !crate::projection_stays_in_inline_storage(types, root, &argument.path) {
                    continue;
                }
                let Some(subject) = crate::runtime_structural_path_tip(types, root, &argument.path)
                else {
                    continue;
                };
                let children = catalogue.paths(subject.id)?;
                if children.is_empty() {
                    continue;
                }
                let paths = children
                    .iter()
                    .map(|child| {
                        let mut path = Vec::with_capacity(argument.path.len() + child.len());
                        path.extend_from_slice(&argument.path);
                        path.extend_from_slice(child);
                        path
                    })
                    .collect::<Vec<_>>();
                requests.push((
                    op_id,
                    argument.place,
                    argument.path.clone(),
                    subject.multiplicity,
                    paths,
                ));
            }
        }
    }
    if requests.len() > 1
        && !requests
            .windows(2)
            .all(|pair| (pair[0].0, pair[0].1, &pair[0].2) <= (pair[1].0, pair[1].1, &pair[1].2))
    {
        requests
            .sort_by(|left, right| (left.0, left.1, &left.2).cmp(&(right.0, right.1, &right.2)));
    }
    if mode == Mode::Verify && published.len() != requests.len() {
        return Err(Error::malformed(
            "exclusive call has an inexact loan completion roster",
        ));
    }
    let mut completions = Vec::new();
    for (request_index, (operation, place, path, multiplicity, paths)) in
        requests.into_iter().enumerate()
    {
        let claims = if mode == Mode::Verify {
            let row = published[request_index];
            if row.operation != operation
                || row.place != place
                || row.path != path
                || row.multiplicity != multiplicity
            {
                return Err(Error::malformed(
                    "loan completion differs from the exclusive call argument",
                ));
            }
            validate_bindings(&paths, &row.claims)?;
            row.claims.clone()
        } else {
            paths
                .into_iter()
                .map(|path| {
                    Ok(Binding {
                        claim: fresh(next)?,
                        path: Arc::from(path),
                    })
                })
                .collect::<Result<Vec<_>, Error>>()?
        };
        completions.push(terminal_psi::LoanCompletion {
            operation,
            place,
            path: path.into_vec(),
            multiplicity,
            claims,
        });
    }
    Ok(completions)
}
