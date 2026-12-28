// Sealed/stable field placement and runtime-indexed completion claim transitions.

use super::*;

impl<'shared, 'types> Flow<'shared, 'types> {
    /// A sealed stable accessor only transports existing local custody. A
    /// borrowed input introduces its resident claims into this activation
    /// using the same names as an ordinary move out of an exclusive input.
    pub(in crate::storage::plain_affine) fn placed(
        &mut self,
        state: &mut ClaimsState,
        operation: &Operation,
        kind: terminal_psi::TerminalAccessorKind,
        mut backing: FieldCustody<'_>,
        settled: bool,
    ) -> Result<(), Error> {
        let site = InvocationSite::Operation(operation.id);
        self.snapshot(site, state, settled);
        if let FieldCustody::Local {
            resident,
            incoming: false,
            indexed: Some(field),
        } = &backing
        {
            return self.indexed_placed(state, operation, kind, resident, *field, settled);
        }
        if matches!(kind, Kind::Take | Kind::Swap)
            && let Some(result) = operation.result.as_structural()
        {
            match &mut backing {
                FieldCustody::Local {
                    resident,
                    incoming: false,
                    ..
                } => {
                    if state.at(resident.place).next().is_some() {
                        Self::relocate(state, resident, result.place, &[])?;
                    }
                }
                _ => {
                    let installed = match &mut backing {
                        FieldCustody::Resident { installed, .. } => installed.take(),
                        _ => None,
                    };
                    let bindings = if let Some(bindings) = installed {
                        bindings
                    } else {
                        let bindings = self.fresh_result(operation.id).unwrap_or_default().to_vec();
                        validate_bindings(
                            self.catalogues.paths(result.structural_type)?,
                            &bindings,
                        )?;
                        bindings
                    };
                    for binding in bindings {
                        state.put(ClaimLocation {
                            identity: binding.claim,
                            place: result.place,
                            path: binding.path.to_vec(),
                        })?;
                    }
                }
            }
        } else if matches!(&backing, FieldCustody::Local { resident, .. } if state.at(resident.place).any(|claim| claim.path.starts_with(&resident.path)))
            || matches!(&backing, FieldCustody::Resident {installed, ..} if installed.as_ref().is_some_and(|bindings| !bindings.is_empty()))
        {
            return Err(Error::Violation {
                detail: "stable access would copy or discard a resident logical claim",
                site: None,
            });
        }
        if let FieldCustody::Resident {
            installed,
            value_type: Some(ty),
        } = &mut backing
            && matches!(kind, Kind::Write | Kind::Swap)
            && !self.catalogues.paths(*ty)?.is_empty()
        {
            // A known replacement may inhabit a case with no live claim
            // even though another case of its type carries a guarded claim.
            **installed = Some(Vec::new());
        }
        let mut receipts = Vec::new();
        for (ordinal, replacement) in terminal_psi::call_structural_arguments(&operation.kind)
            .iter()
            .enumerate()
            .skip(1)
        {
            for mut claim in state.take(replacement)? {
                receipts.push(CompletionReceipt {
                    claim: claim.identity,
                    argument_index: u32::try_from(ordinal)
                        .map_err(|_| Error::malformed("stable operand ordinal overflows"))?,
                    path: claim.path.clone().into(),
                });
                if let FieldCustody::Resident { installed, .. } = &mut backing {
                    installed.get_or_insert_with(Vec::new).push(Binding {
                        claim: claim.identity,
                        path: Arc::from(claim.path),
                    });
                } else if let FieldCustody::Local {
                    resident,
                    incoming: false,
                    ..
                } = &backing
                {
                    let place = resident.place;
                    let path = &resident.path;
                    if path.iter().any(|part| {
                        !matches!(part, Path::Field(_) | Path::Case(_) | Path::FixedIndex(_))
                    }) {
                        return Err(Error::unsupported(
                            "stable claim transport requires an exact inline path",
                        ));
                    }
                    let mut receiving = path.to_vec();
                    receiving.extend(claim.path);
                    claim.path = receiving;
                    claim.place = place;
                    state.put(claim)?;
                }
            }
        }
        if receipts.len() > 1 && !receipts.is_sorted_by_key(|row| row.claim) {
            receipts.sort_by_key(|row| row.claim);
        }
        let Op::BoundaryCall {
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(Error::malformed("stable accessor requires a boundary call"));
        };
        if self.mode == Mode::Verify && completion_receipts != &receipts {
            return Err(Error::malformed(
                "stable completion receipts differ from exact replacement custody",
            ));
        }
        if settled && !receipts.is_empty() {
            self.plan.record_completion_receipts(site, receipts);
        }
        self.record_result(operation, state)
    }
    /// A runtime index selects an element of a local array field, but claim
    /// paths name only fixed elements, so the checker cannot say which claim
    /// leaves. Take and swap retire every claim of the array field and give
    /// the displaced value fresh names. A take leaves the array without
    /// claims until a store at the same index refills it; that store, and a
    /// swap, re-issue fresh names for the whole field. The availability walk
    /// has already proved that the store fills the vacancy the take opened.
    /// Each transfer publishes the re-issue as a completion of the array
    /// field, which the interpreter applies after the transfer.
    fn indexed_placed(
        &mut self,
        state: &mut ClaimsState,
        operation: &Operation,
        kind: Kind,
        resident: &StructuralArgument,
        field: IndexedField,
        settled: bool,
    ) -> Result<(), Error> {
        let place = resident.place;
        let region = resident.path.get(..field.length).ok_or(Error::malformed(
            "indexed stable transfer lost its array field",
        ))?;
        if region
            .iter()
            .any(|part| !matches!(part, Path::Field(_) | Path::Case(_) | Path::FixedIndex(_)))
        {
            return Err(Error::unsupported(
                "a runtime-indexed stable transfer needs an exact inline array field",
            ));
        }
        let mut expected = self
            .catalogues
            .paths(field.structural_type)?
            .iter()
            .map(|relative| [region, relative].concat())
            .collect::<Vec<_>>();
        if expected.len() > 1 && !expected.is_sorted() {
            expected.sort();
        }
        let open = state
            .windows
            .iter()
            .position(|(window, path)| *window == place && path == region);
        if !expected.is_empty() {
            if field.multiplicity == terminal_psi::StructuralMultiplicity::Affine {
                // An affine completion would schedule the whole field for
                // disposal while one of its elements is absent.
                return Err(Error::unsupported(
                    "a runtime-indexed stable transfer cannot re-issue claims of an affine array",
                ));
            }
            match kind {
                Kind::Take | Kind::Swap => {
                    if open.is_some() {
                        return Err(Error::unsupported(
                            "a runtime-indexed vacancy is already open in this array",
                        ));
                    }
                    if state.at(place).any(|claim| {
                        region.starts_with(&claim.path) && claim.path.len() < region.len()
                    }) {
                        return Err(Error::Violation {
                            detail: "a runtime-indexed transfer would split an intrinsic logical claim",
                            site: None,
                        });
                    }
                    let mut held = state
                        .at(place)
                        .filter(|claim| claim.path.starts_with(region))
                        .map(|claim| claim.path.clone())
                        .collect::<Vec<_>>();
                    if held.len() > 1 && !held.is_sorted() {
                        held.sort();
                    }
                    if held != expected {
                        return Err(Error::unsupported(
                            "a runtime-indexed transfer needs every element of its array to hold its claims",
                        ));
                    }
                    state.take_at(place, |claim| claim.path.starts_with(region));
                    let result = operation.result.as_structural().ok_or(Error::malformed(
                        "stable take or swap has no structural result",
                    ))?;
                    let bindings = self.fresh_result(operation.id).unwrap_or_default().to_vec();
                    validate_bindings(self.catalogues.paths(result.structural_type)?, &bindings)?;
                    for binding in bindings {
                        state.put(ClaimLocation {
                            identity: binding.claim,
                            place: result.place,
                            path: binding.path.to_vec(),
                        })?;
                    }
                }
                Kind::Write => {
                    let Some(open) = open else {
                        return Err(Error::unsupported(
                            "a runtime-indexed store of a claimed element needs the vacancy a take opened at the same index",
                        ));
                    };
                    state.windows.remove(open);
                }
                Kind::Read => {
                    return Err(Error::malformed(
                        "a stable read cannot copy a claimed element",
                    ));
                }
            }
        }
        let mut receipts = Vec::new();
        for (ordinal, replacement) in terminal_psi::call_structural_arguments(&operation.kind)
            .iter()
            .enumerate()
            .skip(1)
        {
            // The replacement joins the array; the re-issue below names it.
            for claim in state.take(replacement)? {
                receipts.push(CompletionReceipt {
                    claim: claim.identity,
                    argument_index: u32::try_from(ordinal)
                        .map_err(|_| Error::malformed("stable operand ordinal overflows"))?,
                    path: claim.path.into(),
                });
            }
        }
        if receipts.len() > 1 && !receipts.is_sorted_by_key(|row| row.claim) {
            receipts.sort_by_key(|row| row.claim);
        }
        let Op::BoundaryCall {
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(Error::malformed("stable accessor requires a boundary call"));
        };
        if self.mode == Mode::Verify && completion_receipts != &receipts {
            return Err(Error::malformed(
                "stable completion receipts differ from exact replacement custody",
            ));
        }
        if !expected.is_empty() {
            let completion = self.indexed_completion(operation.id, kind, place, region, field)?;
            if kind == Kind::Take {
                let entry = (place, region.to_vec());
                if !state.windows.last().is_some_and(|last| !(*last <= entry)) {
                    state.windows.push(entry);
                } else {
                    let insert_index = state.windows.partition_point(|existing| *existing < entry);
                    state.windows.insert(insert_index, entry);
                }
            }
            for binding in &completion.claims {
                state.put(ClaimLocation {
                    identity: binding.claim,
                    place,
                    path: binding.path.to_vec(),
                })?;
            }
            if settled {
                let rows = &mut self.plan.loan_completions;
                let completion_key = (
                    completion.operation,
                    completion.place,
                    completion.path.as_slice(),
                );
                if rows.last().is_some_and(|last| {
                    (last.operation, last.place, last.path.as_slice()) < completion_key
                }) {
                    rows.push(completion);
                } else if let Err(position) = rows.binary_search_by(|row| {
                    (row.operation, row.place, row.path.as_slice()).cmp(&completion_key)
                }) {
                    rows.insert(position, completion);
                }
            }
        }
        if settled && !receipts.is_empty() {
            self.plan
                .record_completion_receipts(InvocationSite::Operation(operation.id), receipts);
        }
        self.record_result(operation, state)
    }
    /// The completion row that re-issues an indexed array field's claims:
    /// none after a take, fresh names for every element after a store.
    fn indexed_completion(
        &mut self,
        operation: OperationId,
        kind: Kind,
        place: PlaceId,
        region: &[Path],
        field: IndexedField,
    ) -> Result<terminal_psi::LoanCompletion, Error> {
        let expected = self
            .catalogues
            .paths(field.structural_type)?
            .iter()
            .map(|relative| [region, relative].concat())
            .collect::<Vec<_>>();
        let claims = if self.mode == Mode::Verify {
            let row = crate::exactly_one::exactly_one(self.indexed_published.iter(), |row| {
                row.operation == operation
            })
            .ok_or(Error::malformed(
                "a runtime-indexed stable transfer has no exact array completion",
            ))?;
            if row.place != place || row.path != region || row.multiplicity != field.multiplicity {
                return Err(Error::malformed(
                    "an indexed completion differs from the stable transfer's array field",
                ));
            }
            if kind == Kind::Take {
                if !row.claims.is_empty() {
                    return Err(Error::malformed(
                        "a runtime-indexed take re-issues claims into its vacancy",
                    ));
                }
            } else {
                validate_bindings(&expected, &row.claims)?;
            }
            row.claims.clone()
        } else if kind == Kind::Take {
            Vec::new()
        } else {
            let rows = self
                .indexed_reserved
                .get(operation)
                .ok_or(Error::malformed(
                    "a runtime-indexed stable store has no reserved claim names",
                ))?;
            rows.iter()
                .map(|binding| Binding {
                    claim: binding.claim,
                    path: Arc::from([region, binding.path.as_ref()].concat()),
                })
                .collect()
        };
        Ok(terminal_psi::LoanCompletion {
            operation,
            place,
            path: region.to_vec(),
            multiplicity: field.multiplicity,
            claims,
        })
    }
}
