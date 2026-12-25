// Claim flow initialization, fresh-result tracking, relocation, and frontier snapshots.

use super::*;

impl<'shared, 'types> Flow<'shared, 'types> {
    /// Whether this walk checks claim rows the machine already publishes.
    pub(in crate::storage::plain_affine) fn verifies(&self) -> bool {
        self.mode == Mode::Verify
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

    pub(crate) fn new_indexed_with_shared(
        machine: &TerminalMachine,
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'types>,
        shared_catalogue: Option<&'shared SharedClaimCatalogue>,
        mode: Mode,
        stable_field: impl Fn(&Op) -> Option<(Kind, Option<StructuralTypeId>)>,
    ) -> Result<(Self, ClaimsState), Error> {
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
            for (row_idx, row) in entry_claims.iter().enumerate() {
                if let Some(bucket) = map.get_mut(row.input.get()) {
                    bucket.push(row_idx);
                } else {
                    map.insert(row.input.get(), vec![row_idx]);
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
                            .map(|&row_idx| {
                                let row = &entry_claims[row_idx];
                                Binding {
                                    claim: row.claim,
                                    path: row.path.clone(),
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
                        path: row.path.clone(),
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
                    path: row.path,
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
                for (row_idx, row) in machine.block_entry_claims.iter().enumerate() {
                    if let Some(bucket) = map.get_mut(row.input.get()) {
                        bucket.push(row_idx);
                    } else {
                        map.insert(row.input.get(), vec![row_idx]);
                    }
                }
                Some(map)
            } else {
                None
            };
        let mut block_claims = Vec::new();
        for block in &machine.blocks {
            for formal in &block.structural_parameters {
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
                                    .map(|&row_idx| {
                                        let row = &machine.block_entry_claims[row_idx];
                                        Binding {
                                            claim: row.claim,
                                            path: row.path.clone(),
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
                                path: row.path.clone(),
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
                        path: row.path,
                    });
                }
            }
        }
        if mode == Mode::Verify && block_claims.len() != machine.block_entry_claims.len() {
            return Err(Error::malformed("block claim names an absent formal"));
        }
        let mut fresh_results = Vec::new();
        for operation in machine.operations() {
            let Some(result) = operation.result.as_structural() else {
                continue;
            };
            let expected = catalogue.paths(result.structural_type)?;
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
                result.claims.clone()
            };
            if matches!(
                operation.kind,
                Op::CallStructural { .. }
                    | Op::CallStructuralWithScalarArguments { .. }
                    | Op::CallMachine { .. }
                    | Op::BoundaryCall { .. }
            ) {
                let transports_result = stable_field(&operation.kind)
                    .is_some_and(|(kind, _)| matches!(kind, Kind::Take | Kind::Swap));
                validate_binding_paths(expected, &rows, !transports_result)?;
            }
            fresh_results.push(OperationClaims {
                operation: operation.id,
                bindings: rows,
            });
        }
        if fresh_results.len() > 1
            && !fresh_results
                .windows(2)
                .all(|pair| pair[0].operation < pair[1].operation)
        {
            if !fresh_results.is_sorted_by_key(|row| row.operation) {
                fresh_results.sort_unstable_by_key(|row| row.operation);
            }
            if fresh_results
                .windows(2)
                .any(|pair| pair[0].operation == pair[1].operation)
            {
                return Err(Error::malformed("claim results repeat an operation"));
            }
        }
        // A runtime-indexed stable write or swap re-issues its whole array
        // field's claims. Publication reserves those names for every such
        // accessor; verification reads the rows the walk must reproduce.
        let mut indexed_reserved = Vec::new();
        let (indexed_published, call_published): (Vec<_>, Vec<_>) =
            if machine.loan_completions.is_empty() {
                (Vec::new(), Vec::new())
            } else {
                let mut stable_ops: arena::FlatFnvMap<u64, ()> = arena::FlatFnvMap::default();
                for operation in machine.operations() {
                    if stable_field(&operation.kind).is_some() {
                        stable_ops.insert(operation.id.get(), ());
                    }
                }
                machine
                    .loan_completions
                    .iter()
                    .partition(|row| stable_ops.contains_key(row.operation.get()))
            };
        if mode == Mode::Publish {
            for operation in machine.operations() {
                let Some((Kind::Write | Kind::Swap, Some(field))) = stable_field(&operation.kind)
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
                    indexed_reserved.push((operation.id, rows));
                }
            }
        }
        let indexed_published = indexed_published.into_iter().cloned().collect::<Vec<_>>();
        for claim in indexed_published.iter().flat_map(|row| &row.claims) {
            if !assigned.insert(claim.claim) {
                return Err(Error::malformed(
                    "an indexed completion repeats a claim identity",
                ));
            }
        }
        let loan_completions = prepare_loan_completions(
            machine,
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
            for operation in machine.operations() {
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
                    _ => {}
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
                    .iter()
                    .flat_map(|row| row.bindings.iter().map(|binding| binding.claim)),
            )
            .chain(
                loan_completions
                    .iter()
                    .chain(&indexed_published)
                    .flat_map(|row| row.claims.iter().map(|binding| binding.claim)),
            )
            .chain(
                indexed_reserved
                    .iter()
                    .flat_map(|(_, rows)| rows.iter().map(|binding| binding.claim)),
            )
            .collect();
        let mut state = ClaimsState::new(machine, claim_ids)?;
        for claim in entry_locations {
            state.put(claim)?;
        }
        let operation_results = fresh_results
            .iter()
            .map(|row| OperationClaims {
                operation: row.operation,
                bindings: Vec::new(),
            })
            .collect();
        let mut returned_claims = machine
            .blocks
            .iter()
            .filter_map(|block| {
                if let Terminator::ReturnStructural { edge, .. } = &block.terminator {
                    Some(ReturnClaims {
                        edge: *edge,
                        bindings: None,
                    })
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        if returned_claims.len() > 1
            && !returned_claims
                .windows(2)
                .all(|pair| pair[0].edge < pair[1].edge)
        {
            if !returned_claims.is_sorted_by_key(|row| row.edge) {
                returned_claims.sort_unstable_by_key(|row| row.edge);
            }
            if returned_claims
                .windows(2)
                .any(|pair| pair[0].edge == pair[1].edge)
            {
                return Err(Error::malformed("claim returns repeat an edge"));
            }
        }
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
        for block in &machine.blocks {
            for formal in &block.structural_parameters {
                if formal.access == StructuralAccess::Owned
                    && is_disposable_param(formal.structural_type)
                {
                    disposable_type_parameters.push(formal.place);
                }
            }
        }
        for operation in machine.operations() {
            if let Some(result) = operation.result.as_structural()
                && is_disposable_param(result.structural_type)
            {
                disposable_type_parameters.push(result.place);
            }
        }
        sort_dedup_if_needed(&mut disposable_type_parameters);
        Ok((
            Self {
                resident_claim_words: Box::default(),
                mode,
                catalogues: catalogue,
                fresh_results,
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
        self.fresh_results
            .binary_search_by_key(&operation, |row| row.operation)
            .ok()
            .map(|position| self.fresh_results[position].bindings.as_slice())
    }
    pub(super) fn record_result(
        &mut self,
        operation: &Operation,
        state: &ClaimsState,
    ) -> Result<(), Error> {
        if let Some(result) = operation.result.as_structural() {
            if self.mode == Mode::Verify
                && result.claims.is_empty()
                && !state.has_claims_at(result.place)
            {
                return Ok(());
            }
            let bindings = state.under(result.place);
            if self.mode == Mode::Verify && result.claims != bindings {
                return Err(Error::malformed(
                    "operation result claims do not match transported custody",
                ));
            }
            let position = self
                .plan
                .operation_results
                .binary_search_by_key(&operation.id, |row| row.operation)
                .map_err(|_| Error::malformed("claim result names an undeclared operation"))?;
            self.plan.operation_results[position].bindings = bindings;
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
            self.plan
                .record_frontier(site, state.live().cloned().collect::<Vec<_>>());
        }
    }
}
