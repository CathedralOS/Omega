// Operation, branch, terminal, cleanup, and unreachable-block claim flow transitions.

use super::*;

impl<'shared, 'types> Flow<'shared, 'types> {
    #[cfg(test)]
    pub fn operation(
        &mut self,
        state: &mut ClaimsState,
        operation: &Operation,
        types: &[StructuralTypeDeclaration],
        roots: &[Option<super::super::Root>],
        window: Option<&(PlaceId, Vec<Path>)>,
        settled: bool,
    ) -> Result<(), Error> {
        let index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
        self.operation_with_indices(
            state,
            operation,
            &index,
            roots,
            window,
            false,
            settled,
            |_| None,
            |_| None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn operation_with_indices(
        &mut self,
        state: &mut ClaimsState,
        operation: &Operation,
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
        roots: &[Option<super::super::Root>],
        window: Option<&(PlaceId, Vec<Path>)>,
        is_partial_initializer: bool,
        settled: bool,
        mut fixed_index: impl FnMut(semantic_vocabulary::ValueId) -> Option<u64>,
        mut value_active_case: impl FnMut(
            &StructuralArgument,
        ) -> Option<semantic_vocabulary::StructuralCaseId>,
    ) -> Result<(), Error> {
        fn resolve_argument_cow<'arg>(
            argument: &'arg StructuralArgument,
            fixed_index: &mut impl FnMut(semantic_vocabulary::ValueId) -> Option<u64>,
        ) -> std::borrow::Cow<'arg, StructuralArgument> {
            if !argument
                .path
                .iter()
                .any(|part| matches!(part, Path::RuntimeIndex { .. }))
            {
                return std::borrow::Cow::Borrowed(argument);
            }
            let path = argument
                .path
                .iter()
                .map(|part| match part {
                    Path::RuntimeIndex { index, .. } => fixed_index(*index)
                        .map(Path::FixedIndex)
                        .unwrap_or_else(|| part.clone()),
                    other => other.clone(),
                })
                .collect();
            std::borrow::Cow::Owned(StructuralArgument {
                place: argument.place,
                path,
                access: argument.access,
            })
        }
        fn resolve_path_slice(
            path: &[Path],
            fixed_index: &mut impl FnMut(semantic_vocabulary::ValueId) -> Option<u64>,
        ) -> Vec<Path> {
            path.iter()
                .map(|part| match part {
                    Path::RuntimeIndex { index, .. } => fixed_index(*index)
                        .map(Path::FixedIndex)
                        .unwrap_or_else(|| part.clone()),
                    other => other.clone(),
                })
                .collect()
        }
        let root = |place: PlaceId| {
            roots
                .get(super::super::index(place.get())?)
                .map(Option::as_ref)
                .ok_or_else(|| Error::malformed("claim place is outside the machine"))
        };
        // Storage reached through a reference belongs to the reference's
        // backing (`window`), not to the carrier that spells the access.
        let lent_input = |place: PlaceId| -> Result<bool, Error> {
            Ok(root(place)?.is_some_and(|root| root.parameter && root.exclusive))
        };
        let root_type = |place: PlaceId| {
            roots
                .get(super::super::index(place.get())?)
                .and_then(Option::as_ref)
                .map(|row| row.structural_type)
                .ok_or_else(|| Error::malformed("claim field has no exact owned carrier"))
        };
        let site = InvocationSite::Operation(operation.id);
        // Releasing an activation claim consumes exactly the one claim its
        // owned descriptor holds (resources/activation_storage.md, "Custody").
        if let Op::ReleaseActivationClaim { source, claim } = &operation.kind {
            let source = resolve_argument_cow(source, &mut fixed_index);
            let taken = state.take(source.as_ref())?;
            let [released] = taken.as_slice() else {
                return Err(Error::malformed(
                    "activation release must consume exactly one claim",
                ));
            };
            if !released.path.is_empty() {
                return Err(Error::malformed(
                    "activation release must consume its descriptor's own claim",
                ));
            }
            if self.mode == Mode::Verify && *claim != released.identity {
                return Err(Error::malformed(
                    "activation release names another claim than the one it consumes",
                ));
            }
            if settled {
                self.plan.record_released_claim(site, released.identity);
            }
            return self.record_result(operation, state);
        }
        // An admitted claim is a fresh debt of the established outcome only
        // (resources/activation_storage.md, "The bounded claim").
        if let Op::EstablishActivationClaim { .. } = &operation.kind {
            if let Some(result) = operation.result.as_structural() {
                state.put_batch(self.fresh_result(operation.id).into_iter().flatten().map(
                    |binding| ClaimLocation {
                        identity: binding.claim,
                        place: result.place,
                        path: binding.path.to_vec(),
                    },
                ))?;
            }
            return self.record_result(operation, state);
        }
        let is_call = matches!(
            operation.kind,
            Op::Call { .. }
                | Op::CallUnit { .. }
                | Op::CallStructuralScalar { .. }
                | Op::CallStructural { .. }
                | Op::CallStructuralWithScalarArguments { .. }
                | Op::CallMachine { .. }
                | Op::BoundaryCall { .. }
        );
        if is_call {
            self.snapshot(site, state, settled);
            let mut transfers = Vec::new();
            if state.has_any() {
                let raw_arguments = terminal_psi::call_structural_arguments(&operation.kind);
                if raw_arguments
                    .iter()
                    .any(|arg| arg.access == StructuralAccess::Owned && state.has_place(arg.place))
                {
                    let call_arguments: std::borrow::Cow<'_, [StructuralArgument]> =
                        if raw_arguments.iter().any(|arg| {
                            arg.path
                                .iter()
                                .any(|part| matches!(part, Path::RuntimeIndex { .. }))
                        }) {
                            std::borrow::Cow::Owned(
                                raw_arguments
                                    .iter()
                                    .map(|arg| {
                                        resolve_argument_cow(arg, &mut fixed_index).into_owned()
                                    })
                                    .collect(),
                            )
                        } else {
                            std::borrow::Cow::Borrowed(raw_arguments)
                        };
                    transfers = state.take_call_transfers(&call_arguments)?;
                }
            }
            if matches!(operation.kind, Op::BoundaryCall { .. }) {
                let receipts = transfers
                    .iter()
                    .map(|row| CompletionReceipt {
                        claim: row.claim,
                        argument_index: row.argument_index,
                        path: row.path.clone(),
                    })
                    .collect::<Vec<_>>();
                if self.mode == Mode::Verify {
                    let Op::BoundaryCall {
                        completion_receipts,
                        ..
                    } = &operation.kind
                    else {
                        unreachable!()
                    };
                    if completion_receipts != &receipts {
                        return Err(Error::malformed(
                            "boundary completion receipts differ from exact transferred custody",
                        ));
                    }
                }
                if settled && !receipts.is_empty() {
                    self.plan.record_completion_receipts(site, receipts);
                }
            } else {
                if self.mode == Mode::Verify && operation.kind.claim_transfers() != transfers {
                    return Err(Error::malformed(
                        "call transfers differ from exact incoming custody",
                    ));
                }
                if settled && !transfers.is_empty() {
                    self.plan.record_call_transfers(site, transfers);
                }
            }
            let completions = &self.plan.loan_completions;
            let first = if completions.is_empty() {
                0
            } else {
                completions.partition_point(|row| row.operation < operation.id)
            };
            for completion in completions[first..]
                .iter()
                .take_while(|row| row.operation == operation.id)
            {
                // Only the borrowed region changes hands. The ordinary loan and
                // availability judgments still require an intact return.
                state.take(&StructuralArgument {
                    place: completion.place,
                    path: completion.path.clone().into(),
                    access: StructuralAccess::Owned,
                })?;
                state.put_batch(completion.claims.iter().map(|binding| ClaimLocation {
                    identity: binding.claim,
                    place: completion.place,
                    path: binding.path.to_vec(),
                }))?;
            }
            if let Some(result) = operation.result.as_structural() {
                state.put_batch(self.fresh_result(operation.id).into_iter().flatten().map(
                    |binding| ClaimLocation {
                        identity: binding.claim,
                        place: result.place,
                        path: binding.path.to_vec(),
                    },
                ))?;
            }
        } else {
            match &operation.kind {
                Op::DecomposeStructuralValue { subject } => {
                    let selected = crate::runtime_structural_path_tip(
                        types,
                        root_type(subject.place)?,
                        &subject.path,
                    )
                    .ok_or_else(|| Error::malformed("decomposition has no exact claim carrier"))?;
                    // Only the declaration's own wrapper obligation ends here.
                    // Its component claims remain at their original paths.
                    if selected.owns_linear_claim {
                        if state.at(subject.place).any(|claim| {
                            subject.path.starts_with(&claim.path) && claim.path != subject.path
                        }) {
                            return Err(Error::Violation {
                                detail: "decomposition crosses an intact logical claim",
                                site: None,
                            });
                        }
                        let retired =
                            state.take_at(subject.place, |claim| claim.path == subject.path);
                        if retired.len() != 1 {
                            return Err(Error::malformed(
                                "decomposition has no unique intrinsic wrapper claim",
                            ));
                        }
                    }
                }
                Op::MoveStructuralValue { source } | Op::TransformContent { source, .. } => {
                    if let Some(result) = operation.result.as_structural()
                        && state.has_place(source.place)
                    {
                        let source = resolve_argument_cow(source, &mut fixed_index);
                        Self::relocate(state, &source, result.place, &[])?;
                    }
                }
                Op::MoveStructuralField {
                    source,
                    path,
                    field,
                } => {
                    let Some(result) = operation.result.as_structural() else {
                        return self.finish_operation(operation, state, settled);
                    };
                    let carried = !self.catalogues.paths(result.structural_type)?.is_empty();
                    let (source, path) = match backing(*source, path, window) {
                        Some(found) => found,
                        None if carried => {
                            return Err(Error::unsupported(
                                "a claim moved through a reference has no exact backing",
                            ));
                        }
                        None => return self.finish_operation(operation, state, settled),
                    };
                    if lent_input(source)? {
                        // A move through an exclusive input brings the selected
                        // payload into this activation for the first time.
                        let bindings = self.fresh_result(operation.id).unwrap_or_default().to_vec();
                        validate_bindings(
                            self.catalogues.paths(result.structural_type)?,
                            &bindings,
                        )?;
                        state.put_batch(bindings.into_iter().map(|binding| ClaimLocation {
                            identity: binding.claim,
                            place: result.place,
                            path: binding.path.to_vec(),
                        }))?;
                        return self.record_result(operation, state);
                    }
                    if state.at(source).next().is_some() {
                        let selected = resolve_path_slice(
                            &super::super::field_path(types, root_type(source)?, path, *field)?,
                            &mut fixed_index,
                        );
                        Self::relocate(
                            state,
                            &StructuralArgument {
                                place: source,
                                path: selected.into(),
                                access: StructuralAccess::Owned,
                            },
                            result.place,
                            &[],
                        )?;
                    }
                }
                Op::StoreStructuralField {
                    destination,
                    path: original_path,
                    field,
                    value,
                    ..
                } => {
                    let path_crossed_referent = original_path.contains(&Path::Referent);
                    let carried = state.has_claims_at(value.place);
                    let value = if carried || !state.windows.is_empty() {
                        resolve_argument_cow(value, &mut fixed_index)
                    } else {
                        std::borrow::Cow::Borrowed(value)
                    };
                    let (destination, path) = match backing(*destination, original_path, window) {
                        Some(found) => found,
                        None if carried => {
                            return Err(Error::unsupported(
                                "a claim stored through a reference has no exact backing",
                            ));
                        }
                        None => return self.finish_operation(operation, state, settled),
                    };
                    let Some(destination_root) = root(destination)? else {
                        if carried {
                            return Err(Error::malformed("claim field has no exact owned carrier"));
                        }
                        return Ok(());
                    };
                    let destination_root_type = destination_root.structural_type;
                    let destination_has_claims = state.has_claims_at(destination);
                    let root_catalogue_non_empty =
                        !self.catalogues.paths(destination_root_type)?.is_empty();
                    if !carried && !destination_has_claims && !root_catalogue_non_empty {
                        return Ok(());
                    }
                    let selected = resolve_path_slice(
                        &super::super::field_path(types, destination_root_type, path, *field)?,
                        &mut fixed_index,
                    );
                    let destination_type =
                        crate::runtime_structural_path_tip(types, destination_root_type, &selected)
                            .ok_or_else(|| {
                                Error::malformed("claim store has no exact destination carrier")
                            })?;
                    let expected_paths = self.catalogues.paths(destination_type.id)?;
                    let active_case = (!is_partial_initializer
                        && expected_paths.iter().any(|expected| {
                            expected.iter().any(|part| matches!(part, Path::Case(_)))
                        }))
                    .then(|| value_active_case(value.as_ref()))
                    .flatten();
                    let intact_catalogue = !expected_paths.is_empty()
                        && destination_type.shape.sum_cases().is_some()
                        && if value.path.is_empty() {
                            self.guarded_calls
                                .binary_search_by_key(&value.place, |&(place, _)| place)
                                .ok()
                                .and_then(|slot| self.fresh_results.get(self.guarded_calls[slot].1))
                                .is_some_and(|bindings| {
                                    state.matches_bindings(value.place, bindings)
                                })
                        } else {
                            state.matches_entry_projection(&value, &self.plan.entry_claims)
                        };
                    // Only an intact source can be narrowed by case evidence.
                    // Leave siblings outside the projection untouched.
                    if intact_catalogue && let Some(case) = active_case {
                        state.select_case(value.place, &value.path, case);
                    }
                    if lent_input(destination)? {
                        if !expected_paths.is_empty() && value.access != StructuralAccess::Owned {
                            return Err(Error::Violation {
                                detail: "a structural store into claimed storage requires owned value custody",
                                site: None,
                            });
                        }
                        // The checked store restores the caller's storage. Its
                        // replacement claims leave this activation with it.
                        let taken = state.take(&value)?;
                        let actual_paths: Vec<&[Path]> =
                            taken.iter().map(|claim| claim.path.as_slice()).collect();
                        validate_store_claim_frontier(
                            destination_type,
                            expected_paths,
                            &actual_paths,
                            is_partial_initializer,
                            path_crossed_referent,
                            active_case,
                            intact_catalogue,
                        )?;
                        return Ok(());
                    }
                    if !carried {
                        if destination_has_claims
                            && state.at(destination).any(|held| {
                                held.path.starts_with(&selected) || selected.starts_with(&held.path)
                            })
                        {
                            return Err(Error::Violation {
                                detail: "a structural store cannot overwrite storage holding a live logical claim",
                                site: None,
                            });
                        }
                        if !expected_paths.is_empty() {
                            if !is_partial_initializer && value.access != StructuralAccess::Owned {
                                return Err(Error::Violation {
                                    detail: "a structural store into claimed storage requires owned value custody",
                                    site: None,
                                });
                            }
                            validate_store_claim_frontier(
                                destination_type,
                                expected_paths,
                                &[],
                                is_partial_initializer,
                                path_crossed_referent,
                                active_case,
                                false,
                            )?;
                        }
                        return Ok(());
                    }
                    if value.access != StructuralAccess::Owned
                        && (!expected_paths.is_empty()
                            || state
                                .at(value.place)
                                .any(|claim| claim.path.starts_with(&value.path)))
                    {
                        return Err(Error::Violation {
                            detail: "a structural store into claimed storage requires owned value custody",
                            site: None,
                        });
                    }
                    let actual_paths: Vec<&[Path]> = state
                        .at(value.place)
                        .filter(|claim| claim.path.starts_with(&value.path))
                        .map(|claim| &claim.path[value.path.len()..])
                        .collect();
                    validate_store_claim_frontier(
                        destination_type,
                        expected_paths,
                        &actual_paths,
                        is_partial_initializer,
                        path_crossed_referent,
                        active_case,
                        intact_catalogue,
                    )?;
                    Self::relocate(state, &value, destination, &selected)?;
                }
                Op::EstablishRecord { fields } | Op::EstablishStructuralCase { fields, .. } => {
                    if let Some(result) = operation.result.as_structural() {
                        let owner = types.find(result.structural_type).ok_or_else(|| {
                            Error::malformed("claim constructor has no declared carrier")
                        })?;
                        let (case, _) = operation
                            .kind
                            .constructor_fields()
                            .expect("matched constructor");
                        let mut members =
                            terminal_psi::structural_initializer_declarations(&owner.shape, case)
                                .ok_or_else(|| {
                                Error::malformed("claim constructor has no field roster")
                            })?;
                        for field in fields {
                            let (namespace, member) = members.next().filter(|(_, member)| member.id == field.field)
                                .ok_or_else(|| Error::malformed("claim constructor field does not belong to its declared carrier"))?;
                            let RecordFieldValue::Structural(argument) = &field.value else {
                                continue;
                            };
                            if !state.has_place(argument.place) {
                                continue;
                            }
                            let mut prefix_buf =
                                [Path::Field(member.identity), Path::Field(member.identity)];
                            let prefix: &[Path] = if let Some(case_id) = namespace {
                                prefix_buf[0] = Path::Case(case_id);
                                &prefix_buf[..2]
                            } else {
                                &prefix_buf[..1]
                            };
                            let argument = resolve_argument_cow(argument, &mut fixed_index);
                            Self::relocate(state, &argument, result.place, prefix)?;
                        }
                        if members.next().is_some() {
                            return Err(Error::malformed(
                                "claim constructor field roster is incomplete",
                            ));
                        }
                        if owner.owns_linear_claim {
                            let row = self
                                .fresh_result(operation.id)
                                .and_then(|rows| rows.iter().find(|row| row.path.is_empty()))
                                .ok_or_else(|| {
                                    Error::malformed(
                                        "logical constructor has no exact intrinsic root binding",
                                    )
                                })?;
                            state.put(ClaimLocation {
                                identity: row.claim,
                                place: result.place,
                                path: Vec::new(),
                            })?;
                        }
                    }
                }
                Op::EstablishStructuralArray { elements } => {
                    if let Some(result) = operation.result.as_structural() {
                        for (index, argument) in elements.iter().enumerate() {
                            if !state.has_place(argument.place) {
                                continue;
                            }
                            let argument = resolve_argument_cow(argument, &mut fixed_index);
                            Self::relocate(
                                state,
                                &argument,
                                result.place,
                                &[Path::FixedIndex(u64::try_from(index).map_err(|_| {
                                    Error::malformed("claim array index overflows")
                                })?)],
                            )?;
                        }
                    }
                }
                Op::EstablishZeroedStructural { .. } => {
                    if let Some(result) = operation.result.as_structural()
                        && self
                            .catalogues
                            .zero_establishes_linear_claim(result.structural_type)?
                    {
                        return Err(Error::Violation {
                            detail: "implicit zero-filled storage establishes no linear claim",
                            site: None,
                        });
                    }
                }
                Op::StructuralLeafCopy { source, path } => {
                    for claim in state.at(*source) {
                        let overlaps = crate::structural_claim_paths_may_overlap(
                            types,
                            root_type(*source)?,
                            &claim.path,
                            path,
                        )
                        .ok_or_else(|| {
                            Error::malformed("claim copy has an invalid storage path")
                        })?;
                        if overlaps {
                            return Err(Error::malformed(
                                "a copy duplicates logical claim custody",
                            ));
                        }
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
                | Op::ReleaseActivationClaim { .. }
                | Op::SplitActivationClaim { .. }
                | Op::MergeActivationClaim { .. }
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
                | Op::EstablishScalarCase { .. }
                | Op::StructuralCaseMembership { .. }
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
                | Op::CallMachine { .. }
                | Op::Call { .. }
                | Op::CallUnit { .. }
                | Op::CallStructuralScalar { .. }
                | Op::CallStructural { .. }
                | Op::CallStructuralWithScalarArguments { .. }
                | Op::BoundaryCall { .. }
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
        self.finish_operation(operation, state, settled)
    }
    fn finish_operation(
        &mut self,
        operation: &Operation,
        state: &ClaimsState,
        settled: bool,
    ) -> Result<(), Error> {
        if settled {
            self.record_result(operation, state)?;
        }
        Ok(())
    }
    pub(crate) fn select_case(
        &self,
        state: &mut ClaimsState,
        terminator: &Terminator,
        edge: EdgeId,
    ) -> Result<(), Error> {
        let Terminator::StructuralCase {
            source,
            path,
            cases,
            ..
        } = terminator
        else {
            return Ok(());
        };
        let Some(selected) = cases.iter().find(|case| case.edge == edge) else {
            return Ok(());
        };
        state.select_case(*source, path, selected.case);
        Ok(())
    }
    #[cfg(test)]
    pub fn successor(
        &mut self,
        state: &mut ClaimsState,
        machine: &TerminalMachine,
        target: BlockId,
        arguments: &[StructuralArgument],
    ) -> Result<(), Error> {
        self.successor_body(
            state,
            super::super::body_view::BodyView::Blocks(&machine.blocks),
            target,
            arguments,
        )
    }

    pub(in crate::storage::plain_affine) fn successor_body(
        &mut self,
        state: &mut ClaimsState,
        body: super::super::body_view::BodyView<'_>,
        target: BlockId,
        arguments: &[StructuralArgument],
    ) -> Result<(), Error> {
        let block_slot = body
            .block_slot(target)
            .ok_or_else(|| Error::malformed("claim successor block is absent"))?;
        let parameters = body.block_structural_parameters(block_slot);
        let captured = arguments
            .iter()
            .zip(parameters)
            .map(|(argument, formal)| {
                // An owned argument may lend to a borrowed destination. That
                // attenuation preserves its owner's custody at the source.
                if formal.access == StructuralAccess::Owned {
                    state.take(argument)
                } else {
                    Ok(Vec::new())
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let total_incoming: usize = captured.iter().map(Vec::len).sum();
        if total_incoming == 0 {
            return Ok(());
        }
        let mut incoming_batch = Vec::with_capacity(total_incoming);
        if self.plan.block_entry_claims.len() > 8 && total_incoming > 4 {
            let mut indexed: Vec<(PlaceId, &[Path], ClaimId)> = self
                .plan
                .block_entry_claims
                .iter()
                .map(|binding| (binding.input, binding.path.as_slice(), binding.claim))
                .collect();
            indexed.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
            for (formal, claims) in parameters.iter().zip(captured) {
                for mut claim in claims {
                    let pos = indexed
                        .binary_search_by(|&(input, path, _)| {
                            input
                                .cmp(&formal.place)
                                .then_with(|| path.cmp(claim.path.as_slice()))
                        })
                        .map_err(|_| {
                            Error::malformed("claim arrival has no exact destination binding")
                        })?;
                    claim.identity = indexed[pos].2;
                    claim.place = formal.place;
                    incoming_batch.push(claim);
                }
            }
        } else {
            for (formal, claims) in parameters.iter().zip(captured) {
                for mut claim in claims {
                    let binding = self
                        .plan
                        .block_entry_claims
                        .iter()
                        .find(|binding| binding.input == formal.place && binding.path == claim.path)
                        .ok_or_else(|| {
                            Error::malformed("claim arrival has no exact destination binding")
                        })?;
                    claim.identity = binding.claim;
                    claim.place = formal.place;
                    incoming_batch.push(claim);
                }
            }
        }
        state.put_batch(incoming_batch)?;
        Ok(())
    }
    pub fn terminal(
        &mut self,
        state: &mut ClaimsState,
        terminator: &Terminator,
        settled: bool,
    ) -> Result<(), Error> {
        if let Terminator::InvokeNoNormal {
            edge,
            structural_arguments,
            claim_transfers,
            ..
        } = terminator
        {
            let site = InvocationSite::InvokeNoNormal(*edge);
            self.snapshot(site, state, settled);
            let mut rows = Vec::new();
            for (ordinal, argument) in structural_arguments.iter().enumerate() {
                for claim in state.take(argument)? {
                    rows.push(ClaimTransfer {
                        claim: claim.identity,
                        argument_index: u32::try_from(ordinal)
                            .map_err(|_| Error::malformed("terminal claim ordinal overflows"))?,
                        path: claim.path.into(),
                    });
                }
            }
            if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.claim) {
                rows.sort_by_key(|row| row.claim);
            }
            if self.mode == Mode::Verify && &rows != claim_transfers {
                return Err(Error::malformed(
                    "terminal call claim rows differ from actual custody",
                ));
            }
            if settled && !rows.is_empty() {
                self.plan.record_call_transfers(site, rows);
            }
        }
        if let Terminator::ExternalCompletion {
            edge,
            structural_arguments,
            ..
        } = terminator
        {
            self.snapshot(InvocationSite::ExternalCompletion(*edge), state, settled);
            for argument in structural_arguments {
                if !state.take(argument)?.is_empty() {
                    return Err(Error::unsupported(
                        "external completion with owned claims needs its declared custody handoff",
                    ));
                }
            }
        }
        if let Terminator::ReturnStructural {
            edge,
            source,
            returned_claims,
            ..
        } = terminator
        {
            let returned = state
                .take(&StructuralArgument::whole(*source, StructuralAccess::Owned))?
                .into_iter()
                .map(|claim| Binding {
                    claim: claim.identity,
                    path: Arc::from(claim.path),
                })
                .collect::<Vec<_>>();
            if self.mode == Mode::Verify && returned != *returned_claims {
                return Err(Error::malformed(
                    "return claims differ from actual returned custody",
                ));
            }
            if settled {
                let position = self
                    .plan
                    .returned_claims
                    .position(*edge)
                    .ok_or(Error::malformed("claim return names an undeclared edge"))?;
                self.plan.returned_claims.set_at(position, &returned);
            }
        }
        Ok(())
    }
    pub fn cleanup(
        &mut self,
        state: &mut ClaimsState,
        edge: EdgeId,
        actions: &[TerminalAffineCleanupAction],
        settled: bool,
    ) -> Result<(), Error> {
        for (ordinal, action) in actions.iter().enumerate() {
            if let TerminalAffineCleanupAction::DiscardRoot(place) = action {
                if self.disposable_type_parameters.binary_search(place).is_ok() {
                    let _ = state.take_at(*place, |claim| claim.path.is_empty());
                }
                continue;
            }
            if let TerminalAffineCleanupAction::DiscardResidual(discard) = action {
                if terminal_psi::find_structural_type(
                    self.catalogues.declarations(),
                    discard.structural_type,
                )
                .is_some_and(is_disposable_type_parameter)
                {
                    let _ = state.take_at(discard.place, |claim| claim.path == discard.path);
                }
                continue;
            }
            let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action else {
                continue;
            };
            let site = InvocationSite::Cleanup {
                edge,
                action_ordinal: u32::try_from(ordinal)
                    .map_err(|_| Error::malformed("cleanup claim ordinal overflows"))?,
            };
            self.snapshot(site, state, settled);
            let mut transfers = state
                .take(&cleanup.subject)?
                .into_iter()
                .map(|claim| ClaimTransfer {
                    claim: claim.identity,
                    argument_index: 0,
                    path: claim.path.into(),
                })
                .collect::<Vec<_>>();
            if transfers.len() > 1 && !transfers.is_sorted_by_key(|row| row.claim) {
                transfers.sort_by_key(|row| row.claim);
            }
            if self.mode == Mode::Verify && transfers != cleanup.claim_transfers {
                return Err(Error::malformed(
                    "cleanup transfers differ from exact incoming custody",
                ));
            }
            if settled && !transfers.is_empty() {
                self.plan.record_call_transfers(site, transfers);
            }
        }
        Ok(())
    }
    pub(in crate::storage::plain_affine) fn unreachable_block_body(
        &mut self,
        body: super::super::body_view::BodyView<'_>,
        block_slot: usize,
    ) {
        use super::super::body_view::op_tag_is_call;
        use terminal_psi::machines::body_slab::TermTag;
        for op_index in 0..body.block_op_count(block_slot) {
            let op_id = body.op_id_at(block_slot, op_index);
            if !self.fresh_results.is_empty()
                && let Some(fresh) = self.fresh_results.get(op_id)
            {
                self.plan.operation_results.set_or_insert(op_id, fresh);
            }
            let is_call = match body.slab_op_row(block_slot, op_index) {
                Some((_, row)) => row.op_tag().is_some_and(op_tag_is_call),
                None => body.op_ref_at(block_slot, op_index).is_ok_and(|operation| {
                    matches!(
                        operation.kind,
                        Op::Call { .. }
                            | Op::CallUnit { .. }
                            | Op::CallStructuralScalar { .. }
                            | Op::CallStructural { .. }
                            | Op::CallStructuralWithScalarArguments { .. }
                            | Op::CallMachine { .. }
                            | Op::BoundaryCall { .. }
                    )
                }),
            };
            if is_call {
                self.plan.mark_unreachable(InvocationSite::Operation(op_id));
            }
        }
        if let Some((slab, term_row)) = body.slab_term_row(block_slot) {
            let is_terminal_call = matches!(
                term_row.term_tag(),
                Some(TermTag::InvokeNoNormal | TermTag::ExternalCompletion)
            );
            let mut has_owned_cleanup = false;
            if term_row.term_tag().is_some() {
                term_row.visit_cleanup_callees(slab, |_| {
                    has_owned_cleanup = true;
                });
            }
            if !is_terminal_call && !has_owned_cleanup {
                return;
            }
        }
        let Ok(term) = body.term_ref_at(block_slot) else {
            return;
        };
        match &*term {
            Terminator::InvokeNoNormal { edge, .. } => {
                self.plan
                    .mark_unreachable(InvocationSite::InvokeNoNormal(*edge));
            }
            Terminator::ExternalCompletion { edge, .. } => {
                self.plan
                    .mark_unreachable(InvocationSite::ExternalCompletion(*edge));
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
        for (edge, actions) in term.cleanup_rosters() {
            for (ordinal, action) in actions.iter().enumerate() {
                if matches!(action, TerminalAffineCleanupAction::InvokeOwned(_))
                    && let Ok(action_ordinal) = u32::try_from(ordinal)
                {
                    self.plan.mark_unreachable(InvocationSite::Cleanup {
                        edge,
                        action_ordinal,
                    });
                }
            }
        }
    }
    pub fn finish(mut self, machine: &TerminalMachine) -> Result<ClaimsPlan, Error> {
        self.verify_catalogues(machine)?;
        if self
            .indexed_published
            .iter()
            .any(|row| !self.plan.loan_completions.contains(row))
        {
            return Err(Error::malformed(
                "an indexed completion has no runtime-indexed stable transfer",
            ));
        }
        Ok(self.plan)
    }
    fn verify_catalogues(&mut self, machine: &TerminalMachine) -> Result<(), Error> {
        if let Some(result) = machine.result.structural() {
            let paths = self.catalogues.paths(result.structural_type)?;
            let returns = self.plan.returned_claims.iter_present();
            if !crate::result_claim_paths_match_returns(paths, returns) {
                return Err(Error::malformed(
                    "normal result claim paths differ from the guarded declared result type",
                ));
            }
        }
        Ok(())
    }
}

fn validate_store_claim_frontier(
    destination_type: &StructuralTypeDeclaration,
    expected_paths: &[Arc<[Path]>],
    actual_paths: &[&[Path]],
    is_partial_initializer: bool,
    path_crossed_referent: bool,
    active_case: Option<semantic_vocabulary::StructuralCaseId>,
    intact_catalogue: bool,
) -> Result<(), Error> {
    if expected_paths.is_empty() {
        if !actual_paths.is_empty() {
            return Err(Error::Violation {
                detail: "a structural store transfers claims into claim-free storage",
                site: None,
            });
        }
        return Ok(());
    }
    if path_crossed_referent && is_partial_initializer {
        return Err(Error::Violation {
            detail: "a borrowed restoration cannot install an incomplete value into claimed storage",
            site: None,
        });
    }
    for actual in actual_paths {
        let recognized = expected_paths
            .iter()
            .any(|expected| expected.as_ref() == *actual);
        if !recognized {
            return Err(Error::Violation {
                detail: "a structural store carries claims that do not match the destination claim frontier",
                site: None,
            });
        }
    }
    if is_partial_initializer {
        return Ok(());
    }
    for expected in expected_paths {
        let is_unconditional = !expected
            .iter()
            .any(|segment| matches!(segment, Path::Case(_)));
        if is_unconditional
            && !actual_paths
                .iter()
                .any(|actual| *actual == expected.as_ref())
        {
            return Err(Error::Violation {
                detail: "a structural store does not restore the destination's required logical claims",
                site: None,
            });
        }
    }
    let Some(cases) = destination_type.shape.sum_cases() else {
        return Ok(());
    };
    // Before dispatch a sum carries one guarded catalogue, not simultaneous
    // ownership of all the payloads. Require the original identities and
    // exact destination coverage before transferring it intact.
    if intact_catalogue
        && active_case.is_none()
        && actual_paths.len() == expected_paths.len()
        && expected_paths
            .iter()
            .all(|path| actual_paths.contains(&path.as_ref()))
    {
        return Ok(());
    }
    let mut inferred_case: Option<semantic_vocabulary::StructuralCaseId> = None;
    for actual in actual_paths {
        if let Some(Path::Case(case_id)) = actual.first() {
            match inferred_case {
                Some(existing) if existing != *case_id => {
                    return Err(Error::Violation {
                        detail: "a structural store mixes logical claims from incompatible sum cases",
                        site: None,
                    });
                }
                None => inferred_case = Some(*case_id),
                Some(_) => {}
            }
        }
    }
    if let (Some(known), Some(inferred)) = (active_case, inferred_case)
        && known != inferred
    {
        return Err(Error::Violation {
            detail: "a structural store carries logical claims for an inactive sum case",
            site: None,
        });
    }
    let selected_case = inferred_case.or(active_case);
    if let Some(case_id) = selected_case {
        for expected in expected_paths {
            if let Some((Path::Case(expected_case), tail)) = expected.split_first()
                && *expected_case == case_id
                && !tail.iter().any(|segment| matches!(segment, Path::Case(_)))
                && !actual_paths
                    .iter()
                    .any(|actual| *actual == expected.as_ref())
            {
                return Err(Error::Violation {
                    detail: "a structural store does not restore the active case's required logical claims",
                    site: None,
                });
            }
        }
    } else {
        let has_claim_free_case = cases.iter().any(|case| {
            !expected_paths.iter().any(|expected| {
                matches!(expected.split_first(), Some((Path::Case(expected_case), tail))
                    if *expected_case == case.id
                        && !tail.iter().any(|segment| matches!(segment, Path::Case(_))))
            })
        });
        if !has_claim_free_case {
            return Err(Error::Violation {
                detail: "a structural store does not restore the destination's required logical claims",
                site: None,
            });
        }
    }
    Ok(())
}

#[test]
fn store_preserves_only_an_intact_unselected_call_catalogue() {
    use semantic_vocabulary::StructuralCaseId;
    use terminal_psi::{StructuralCaseDeclaration, StructuralTypeShape, TerminalIdentityIndex};

    let mut types = super::super::tests::reconvergence_types();
    let owner = &mut types[1];
    let fields = owner.shape.direct_fields().unwrap();
    let mut expected: Vec<Arc<[Path]>> = Vec::new();
    let mut cases = Vec::new();
    for ordinal in 1..=2 {
        let id = StructuralCaseId::new(ordinal).unwrap();
        let field = fields[ordinal as usize - 1].clone();
        expected.push(Arc::from([Path::Case(id), Path::Field(field.identity)]));
        cases.push(StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: TerminalIdentityIndex(ordinal as u32 + 7),
            fields: vec![field],
        });
    }
    owner.shape = StructuralTypeShape::Sum { cases };
    let first = StructuralCaseId::new(1).unwrap();
    let all = [expected[0].as_ref(), expected[1].as_ref()];
    let check = |actual: &[&[Path]], selected, intact| {
        validate_store_claim_frontier(owner, &expected, actual, false, false, selected, intact)
    };
    check(&all, None, true).unwrap();
    assert!(check(&all, None, false).is_err());
    assert!(check(&all, Some(first), true).is_err());
    check(&all[..1], Some(first), false).unwrap();
    assert!(check(&all[1..], Some(first), false).is_err());
}

#[test]
fn guarded_field_needs_its_original_entry_identities_and_paths() {
    use semantic_vocabulary::StructuralCaseId;
    use terminal_psi::TerminalIdentityIndex;
    let source = PlaceId::new(1).unwrap();
    let target = PlaceId::new(2).unwrap();
    let field = Path::Field(TerminalIdentityIndex(4));
    let sibling = Path::Field(TerminalIdentityIndex(5));
    let projection = StructuralArgument {
        place: source,
        path: vec![field.clone()].into(),
        access: StructuralAccess::Owned,
    };
    let first = StructuralCaseId::new(1).unwrap();
    let second = StructuralCaseId::new(2).unwrap();
    let entries = [(2, second), (1, first)].map(|(ordinal, case)| EntryClaim {
        input: source,
        claim: ClaimId::new(ordinal).unwrap(),
        path: vec![field.clone(), Path::Case(case)].into(),
    });
    let mut state = ClaimsState {
        claim_ids: (1..=3)
            .map(|ordinal| ClaimId::new(ordinal).unwrap())
            .collect(),
        place_ids: Arc::from([source, target]),
        live_claim_bits: vec![0].into_boxed_slice(),
        ..ClaimsState::default()
    };
    let location = |entry: &EntryClaim| ClaimLocation {
        identity: entry.claim,
        place: entry.input,
        path: entry.path.to_vec(),
    };
    state.put(location(&entries[0])).unwrap();
    assert!(!state.matches_entry_projection(&projection, &entries));
    let mut foreign = location(&entries[1]);
    foreign.identity = ClaimId::new(3).unwrap();
    state.put(foreign).unwrap();
    assert!(!state.matches_entry_projection(&projection, &entries));
    state.take_at(source, |claim| claim.identity == ClaimId::new(3).unwrap());
    state.put(location(&entries[1])).unwrap();
    let mut swapped = entries.clone();
    swapped[0].claim = entries[1].claim;
    swapped[1].claim = entries[0].claim;
    assert!(!state.matches_entry_projection(&projection, &swapped));
    let mut original = entries.to_vec();
    original.push(EntryClaim {
        input: source,
        claim: ClaimId::new(3).unwrap(),
        path: vec![sibling].into(),
    });
    assert!(state.matches_entry_projection(&projection, &original));
    let mut borrowed = projection.clone();
    borrowed.access = StructuralAccess::MutableBorrow;
    assert!(!state.matches_entry_projection(&borrowed, &original));
    Flow::relocate(&mut state, &projection, target, &[]).unwrap();
    assert_eq!(state.at(source).count(), 0);
    assert_eq!(state.at(target).count(), 2);
    state.select_case(target, &[], first);
    let retained = state.at(target).collect::<Vec<_>>();
    assert_eq!(retained.len(), 1);
    assert_eq!(retained[0].identity, entries[1].claim);
    assert_eq!(retained[0].path, [Path::Case(first)]);
}
