/*
    Record construction staging, packed scalar arrays, and identity-bounded
    structural storage tables in the Terminal Psi interpreter.

    We stage record and array constructor payloads under paid row reservations,
    preserve independent common and case-payload field namespaces, and retire
    replaced or disposed subtrees cleanly.
*/

pub(crate) mod scalar_array;
pub(crate) mod structural_storage;

pub(crate) mod record {
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::StructuralRuntimePlace;
    use crate::boundary::values::StructuralScalarRuntimeField;
    use crate::boundary::values::TerminalStructuralValue;
    use crate::engine::execution::TerminalExecution;
    use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
    use crate::storage::runtime_rows::RuntimeRows;
    use terminal_psi::StructuralAccess;
    use terminal_psi::StructuralFieldType;
    use terminal_psi::StructuralMultiplicity;
    use terminal_psi::StructuralParameterDeclaration;
    use terminal_psi::StructuralPathSegment;
    use terminal_psi::StructuralTypeShape;

    pub(crate) mod byte_fields;
    pub(crate) mod owned_value;
    pub(crate) mod storage;
    pub(crate) mod structural_array;

    pub(crate) use operands::ResultClaimOrigin;

    pub(crate) mod operands {
        use crate::boundary::errors::TerminalInterpretError;
        use crate::boundary::structural_inputs::case_membership::case_projection_with_membership_is_active;
        use crate::boundary::values::StructuralRuntimePlace;
        use crate::engine::custody::{
            resolve_single_structural_argument, resolve_structural_path_type, whole_path_discard,
        };
        use crate::engine::execution::{LiveClaim, TerminalExecution};
        use crate::storage::scalar_array::initialization::ArrayRetirement;
        use semantic_vocabulary::StructuralCaseId;
        use std::collections::{BTreeMap, BTreeSet};
        use terminal_psi::{
            StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity,
            StructuralOperationResult, StructuralPathSegment,
        };

        #[derive(Clone, Copy, PartialEq, Eq)]
        pub(crate) enum ResultClaimOrigin {
            Construction,
            Transfer,
        }

        pub(crate) struct PreparedConstructorOperands {
            homes: Vec<(Option<semantic_vocabulary::PlaceId>, ArrayRetirement)>,
            frontier: BTreeSet<StructuralAffineDiscard>,
            claims: BTreeMap<semantic_vocabulary::ClaimId, LiveClaim>,
        }

        impl PreparedConstructorOperands {
            pub(crate) fn commit(
                self,
                execution: &mut TerminalExecution<'_>,
            ) -> Result<(), TerminalInterpretError> {
                for (whole_place, retirement) in self.homes {
                    execution.prune_subtree(retirement)?;
                    if let Some(place) = whole_place {
                        execution.structural_values.remove(&place);
                    }
                }
                execution.live_affine_frontier = self.frontier;
                execution.live_claims = self.claims;
                Ok(())
            }
        }

        fn bind_constructor_claims(
            origin: ResultClaimOrigin,
            result: &StructuralOperationResult,
            is_live: impl Fn(semantic_vocabulary::ClaimId) -> bool,
            mut transported: Vec<(semantic_vocabulary::ClaimId, Vec<StructuralPathSegment>)>,
            nominal_root: Option<semantic_vocabulary::ClaimId>,
            active: impl Fn(&[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
        ) -> Result<Vec<(semantic_vocabulary::ClaimId, LiveClaim)>, TerminalInterpretError>
        {
            let invalid = || TerminalInterpretError::ClaimTransferMismatch;
            if origin == ResultClaimOrigin::Transfer && nominal_root.is_some() {
                return Err(invalid());
            }
            transported.sort_unstable_by_key(|(id, _)| *id);
            if transported.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(invalid());
            }
            let mut bound = Vec::with_capacity(result.claims.len());
            for binding in &result.claims {
                let transported_position =
                    transported.binary_search_by_key(&binding.claim, |(id, _)| *id);
                if !active(&binding.path)? {
                    if transported_position.is_ok() || is_live(binding.claim) {
                        return Err(invalid());
                    }
                    continue;
                }
                match transported_position {
                    Ok(position) if transported[position].1 == binding.path => {
                        transported.remove(position);
                    }
                    Err(_) if nominal_root == Some(binding.claim) => {}
                    _ => return Err(invalid()),
                }
                bound.push((
                    binding.claim,
                    LiveClaim::at(
                        result.place,
                        binding.path.clone(),
                        StructuralMultiplicity::Linear,
                    ),
                ));
            }
            if !transported.is_empty() {
                return Err(invalid());
            }
            bound.sort_unstable_by_key(|(id, _)| *id);
            if bound.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(invalid());
            }
            Ok(bound)
        }

        impl TerminalExecution<'_> {
            pub(crate) fn stored_case_at_value(
                &self,
                value: &crate::boundary::values::TerminalStructuralValue,
                path: &[StructuralPathSegment],
            ) -> Option<StructuralCaseId> {
                crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
                    &self.structural_types(),
                    value,
                    &self.array_initialization.cases(&self.structural_cases),
                    path,
                )
            }

            pub(crate) fn stored_case_at(
                &self,
                current: &StructuralAffineDiscard,
            ) -> Option<StructuralCaseId> {
                self.stored_case_at_value(
                    self.structural_values.get(&current.place)?,
                    &current.path,
                )
            }

            pub(crate) fn validate_transferred_affine_complement(
                &self,
                source: &StructuralArgument,
                result: &StructuralOperationResult,
                result_frontier: &BTreeSet<StructuralAffineDiscard>,
                result_case: &impl Fn(&StructuralAffineDiscard) -> Option<StructuralCaseId>,
            ) -> Result<(), TerminalInterpretError> {
                let types = self.structural_types();
                for (_, claim) in
                    crate::engine::custody::projected_ownership_claims(&self.live_claims, source)?
                {
                    if claim.path.is_empty() && claim.multiplicity != Some(result.multiplicity) {
                        return Err(TerminalInterpretError::ClaimTransferMismatch);
                    }
                }
                let mut actual = self.live_affine_frontier.clone();
                let source_case = |current: &StructuralAffineDiscard| self.stored_case_at(current);
                if let Some(containing) = actual
                    .iter()
                    .find(|entry| {
                        entry.place == source.place
                            && source.path.starts_with(&entry.path)
                            && entry.path != source.path
                    })
                    .cloned()
                {
                    actual.remove(&containing);
                    crate::engine::custody::split_affine_frontier_at_projection(
                        &types,
                        &mut actual,
                        containing,
                        &source.path,
                        &source_case,
                    )?;
                    actual.insert(StructuralAffineDiscard {
                        place: source.place,
                        path: source.path.clone(),
                        structural_type: result.structural_type,
                    });
                }
                // A separately owned component may still hold a linear claim.
                // Compare cleanup regions after those claims take their own
                // regions out, as when forming the destination frontier.
                let covered_claims = self
                    .live_claims
                    .values()
                    .filter_map(|claim| {
                        (claim.place == Some(source.place)
                            && actual.iter().any(|entry| {
                                entry.place == source.place && claim.path.starts_with(&entry.path)
                            }))
                        .then_some((source.place, claim.path.as_slice()))
                    })
                    .collect::<Vec<_>>();
                crate::engine::custody::exclude_linear_regions(
                    &types,
                    &mut actual,
                    covered_claims,
                    &source_case,
                )?;
                let mut remaining = result_frontier
                    .iter()
                    .filter(|entry| entry.place == result.place)
                    .cloned()
                    .collect::<BTreeSet<_>>();
                for entry in actual.iter().filter(|entry| {
                    entry.place == source.place && entry.path.starts_with(&source.path)
                }) {
                    let path = &entry.path[source.path.len()..];
                    let containing = remaining
                        .iter()
                        .find(|expected| path.starts_with(&expected.path))
                        .cloned()
                        .ok_or(TerminalInterpretError::AffineFrontierMismatch)?;
                    let selected =
                        resolve_structural_path_type(&types, result.structural_type, path)?;
                    if selected != entry.structural_type {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                    remaining.remove(&containing);
                    crate::engine::custody::split_affine_frontier_at_projection(
                        &types,
                        &mut remaining,
                        containing,
                        path,
                        result_case,
                    )?;
                }
                if !remaining.is_empty() {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
                Ok(())
            }

            pub(crate) fn stage_constructor_operand(
                &self,
                argument: &StructuralArgument,
                frontier: &mut BTreeSet<StructuralAffineDiscard>,
                consumed: &mut Vec<StructuralArgument>,
            ) -> Result<bool, TerminalInterpretError> {
                self.require_owned_value_claims(argument)?;
                let affine = self.live_affine_frontier.iter().any(|entry| {
                    entry.place == argument.place
                        && terminal_semantics::structural_paths_may_overlap(
                            &entry.path,
                            &argument.path,
                        )
                });
                if affine {
                    if argument.path.is_empty() {
                        let before = frontier.len();
                        frontier.retain(|entry| entry.place != argument.place);
                        if frontier.len() == before {
                            return Err(TerminalInterpretError::AffineFrontierMismatch);
                        }
                    } else if !crate::engine::custody::consume_projected_affine_complement(
                        &self.structural_types(),
                        &self.structural_values,
                        &self.array_initialization.cases(&self.structural_cases),
                        frontier,
                        argument,
                    )? {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                    consumed.push(argument.clone());
                }
                let claimed = self.live_claims.values().any(|claim| {
                    claim.place == Some(argument.place) && claim.path.starts_with(&argument.path)
                });
                if claimed {
                    if consumed.iter().any(|previous| {
                        previous.place == argument.place
                            && (previous.path.starts_with(&argument.path)
                                || argument.path.starts_with(&previous.path))
                    }) && !affine
                    {
                        return Err(TerminalInterpretError::ClaimTransferMismatch);
                    }
                    if !affine {
                        consumed.push(argument.clone());
                    }
                } else if !affine && !argument.path.is_empty() {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
                Ok(affine || claimed)
            }

            pub(crate) fn stage_constructor_claims(
                &self,
                origin: ResultClaimOrigin,
                result: &StructuralOperationResult,
                operands: &[(&StructuralArgument, Vec<StructuralPathSegment>)],
                frontier: &mut BTreeSet<StructuralAffineDiscard>,
                case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<StructuralCaseId>,
            ) -> Result<BTreeMap<semantic_vocabulary::ClaimId, LiveClaim>, TerminalInterpretError>
            {
                let invalid = || TerminalInterpretError::ClaimTransferMismatch;
                let types = self.structural_types();
                let roster = self.program.claim_roster().map_err(|reason| {
                    TerminalInterpretError::VerifiedOperationContractInvalid { reason }
                })?;
                let lookup = |identity| types.get(&identity);
                let claim_types =
                    terminal_semantics::owned_structure::ClaimTypes::prepared(&lookup, &roster);
                let nominal_root = match result.claims.as_slice() {
                    [binding]
                        if origin == ResultClaimOrigin::Construction
                            && result.multiplicity == StructuralMultiplicity::Linear
                            && binding.path.is_empty()
                            && !self.live_claims.contains_key(&binding.claim)
                            && types
                                .get(&result.structural_type)
                                .is_some_and(|declaration| {
                                    declaration.owns_linear_claim
                                    && declaration.multiplicity == StructuralMultiplicity::Linear
                                    && terminal_semantics::owned_structure::intrinsic_claim_root_by(
                                        &claim_types,
                                        declaration.id,
                                    ) == Ok(true)
                                    && matches!(
                                        declaration.shape,
                                        terminal_psi::StructuralTypeShape::Record { .. }
                                            | terminal_psi::StructuralTypeShape::Sum { .. }
                                            | terminal_psi::StructuralTypeShape::Mixed { .. }
                                            | terminal_psi::StructuralTypeShape::TargetSum { .. }
                                    )
                                }) =>
                    {
                        Some(binding.claim)
                    }
                    _ => None,
                };
                let mut remaining = self.live_claims.clone();
                let mut transported = Vec::new();
                for (argument, destination) in operands {
                    for (identity, claim) in &self.live_claims {
                        if claim.place != Some(argument.place) {
                            continue;
                        }
                        let Some(suffix) = claim.path.strip_prefix(argument.path.as_slice()) else {
                            continue;
                        };
                        let mut path = destination.clone();
                        path.extend_from_slice(suffix);
                        if remaining.remove(identity).is_none() {
                            return Err(invalid());
                        }
                        transported.push((*identity, path));
                    }
                }
                let bound = bind_constructor_claims(
                    origin,
                    result,
                    |identity| self.live_claims.contains_key(&identity),
                    transported,
                    nominal_root,
                    |path| self.constructor_claim_is_active(result, path, case_membership),
                )?;
                for (identity, claim) in bound {
                    if remaining.insert(identity, claim).is_some() {
                        return Err(invalid());
                    }
                }
                self.stage_result_affine_frontier(result, frontier, case_membership)?;
                Ok(remaining)
            }

            pub(crate) fn constructor_claim_is_active(
                &self,
                result: &StructuralOperationResult,
                path: &[StructuralPathSegment],
                membership: &impl Fn(&StructuralAffineDiscard) -> Option<StructuralCaseId>,
            ) -> Result<bool, TerminalInterpretError> {
                let types = self.structural_types();
                case_projection_with_membership_is_active(
                    &types,
                    result.structural_type,
                    path,
                    &|prefix| {
                        let structural_type =
                            resolve_structural_path_type(&types, result.structural_type, prefix)
                                .ok()?;
                        membership(&StructuralAffineDiscard {
                            place: result.place,
                            path: prefix.to_vec(),
                            structural_type,
                        })
                    },
                )
            }

            pub(crate) fn stage_result_affine_frontier(
                &self,
                result: &StructuralOperationResult,
                frontier: &mut BTreeSet<StructuralAffineDiscard>,
                case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<StructuralCaseId>,
            ) -> Result<(), TerminalInterpretError> {
                if result.multiplicity == StructuralMultiplicity::Affine {
                    let mut active_claims = Vec::new();
                    for claim in &result.claims {
                        if self.constructor_claim_is_active(result, &claim.path, case_membership)? {
                            active_claims.push((result.place, claim.path.as_slice()));
                        }
                    }
                    let root = whole_path_discard(result.place, result.structural_type);
                    if !frontier.insert(root) {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                    crate::engine::custody::exclude_linear_regions(
                        &self.structural_types(),
                        frontier,
                        active_claims,
                        case_membership,
                    )?;
                }
                Ok(())
            }

            pub(crate) fn commit_constructor_operands(
                &mut self,
                frontier: BTreeSet<StructuralAffineDiscard>,
                consumed: &[StructuralArgument],
                claims: BTreeMap<semantic_vocabulary::ClaimId, LiveClaim>,
            ) -> Result<(), TerminalInterpretError> {
                self.prepare_constructor_operands(frontier, consumed, claims)?
                    .commit(self)?;
                Ok(())
            }

            pub(crate) fn prepare_constructor_operands(
                &self,
                frontier: BTreeSet<StructuralAffineDiscard>,
                consumed: &[StructuralArgument],
                claims: BTreeMap<semantic_vocabulary::ClaimId, LiveClaim>,
            ) -> Result<PreparedConstructorOperands, TerminalInterpretError> {
                let homes = consumed
                    .iter()
                    .map(|argument| {
                        let child = resolve_single_structural_argument(
                            &self.structural_types(),
                            &self.structural_values,
                            argument,
                        )?;
                        Ok((
                            argument.path.is_empty().then_some(argument.place),
                            self.prepare_subtree_retirement(&StructuralRuntimePlace::from(&child))?,
                        ))
                    })
                    .collect::<Result<Vec<_>, TerminalInterpretError>>()?;
                Ok(PreparedConstructorOperands {
                    homes,
                    frontier,
                    claims,
                })
            }
        }

        #[cfg(test)]
        mod claim_binding_tests {
            use super::*;
            use semantic_vocabulary::{ClaimId, PlaceId, StructuralTypeId};
            use terminal_psi::{StructuralResultClaimBinding, TerminalIdentityIndex};

            fn result(
                multiplicity: StructuralMultiplicity,
                paths: &[(u64, Vec<StructuralPathSegment>)],
            ) -> StructuralOperationResult {
                StructuralOperationResult {
                    place: PlaceId::new(1).unwrap(),
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    multiplicity,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: paths
                        .iter()
                        .map(|(id, path)| StructuralResultClaimBinding {
                            claim: ClaimId::new(*id).unwrap(),
                            path: path.clone(),
                        })
                        .collect(),
                }
            }
            fn field(id: u32) -> Vec<StructuralPathSegment> {
                vec![StructuralPathSegment::Field(TerminalIdentityIndex(id))]
            }
            fn claim_pairs(
                paths: &[(u64, Vec<StructuralPathSegment>)],
            ) -> Vec<(ClaimId, Vec<StructuralPathSegment>)> {
                paths
                    .iter()
                    .map(|(id, path)| (ClaimId::new(*id).unwrap(), path.clone()))
                    .collect()
            }
            fn bind_claims(
                origin: ResultClaimOrigin,
                result: &StructuralOperationResult,
                transported: &[(u64, Vec<StructuralPathSegment>)],
                nominal_root: Option<ClaimId>,
                active: impl Fn(&[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
            ) -> Result<Vec<(ClaimId, LiveClaim)>, TerminalInterpretError> {
                bind_constructor_claims(
                    origin,
                    result,
                    |_| false,
                    claim_pairs(transported),
                    nominal_root,
                    active,
                )
            }

            #[test]
            fn transported_sibling_claims_stay_linear_in_an_affine_result() {
                let paths = [(1, field(1)), (2, field(2))];
                let result = result(StructuralMultiplicity::Affine, &paths);
                let bound = bind_claims(ResultClaimOrigin::Transfer, &result, &paths, None, |_| {
                    Ok(true)
                })
                .unwrap();
                assert_eq!(bound.len(), 2);
                for binding in &result.claims {
                    let claim = &bound
                        .iter()
                        .find(|(identity, _)| *identity == binding.claim)
                        .unwrap()
                        .1;
                    assert_eq!(claim.place, Some(result.place));
                    assert_eq!(claim.path, binding.path);
                    assert_eq!(claim.multiplicity, Some(StructuralMultiplicity::Linear));
                }
            }

            #[test]
            fn a_new_root_never_subsumes_transported_children_or_mints_during_transfer() {
                let root = ClaimId::new(3).unwrap();
                let result = result(StructuralMultiplicity::Linear, &[(3, Vec::new())]);
                let fresh = bind_claims(
                    ResultClaimOrigin::Construction,
                    &result,
                    &[],
                    Some(root),
                    |_| Ok(true),
                )
                .unwrap();
                assert_eq!(fresh.len(), 1);
                assert!(
                    bind_claims(
                        ResultClaimOrigin::Transfer,
                        &result,
                        &[],
                        Some(root),
                        |_| Ok(true),
                    )
                    .is_err()
                );
                let children = [(1, field(1)), (2, field(2))];
                assert!(
                    bind_claims(
                        ResultClaimOrigin::Construction,
                        &result,
                        &children,
                        Some(root),
                        |_| Ok(true),
                    )
                    .is_err()
                );
            }

            #[test]
            fn inactive_case_bindings_cannot_hide_a_transported_claim() {
                let case_field = |c, f| {
                    vec![
                        StructuralPathSegment::Case(
                            semantic_vocabulary::StructuralCaseId::new(c).unwrap(),
                        ),
                        StructuralPathSegment::Field(TerminalIdentityIndex(f)),
                    ]
                };
                let (first, second) = (case_field(1, 1), case_field(2, 2));
                let result = result(
                    StructuralMultiplicity::Affine,
                    &[(1, first.clone()), (2, second.clone())],
                );
                let bound = bind_claims(
                    ResultClaimOrigin::Transfer,
                    &result,
                    &[(1, first.clone())],
                    None,
                    |path| Ok(path == first),
                )
                .unwrap();
                assert_eq!(bound.len(), 1);
                assert!(
                    bind_claims(
                        ResultClaimOrigin::Transfer,
                        &result,
                        &[(1, first.clone()), (2, second)],
                        None,
                        |path| Ok(path == first),
                    )
                    .is_err()
                );
            }
        }
    }

    use storage::{ConstructorStorage, ConstructorValue};

    impl TerminalExecution<'_> {
        pub(crate) fn establish_record(
            &mut self,
            operation: semantic_vocabulary::OperationId,
            result: &terminal_psi::StructuralOperationResult,
            fields: &[terminal_psi::RecordFieldInitializer],
        ) -> Result<(), TerminalInterpretError> {
            if self.structural_values.contains_key(&result.place) {
                return Err(malformed());
            }
            let declaration = self
                .program
                .structural_declaration(result.structural_type)?;
            let StructuralTypeShape::Record {
                fields: declarations,
                ..
            } = &declaration.shape
            else {
                return Err(malformed());
            };
            let declarations = declarations
                .iter()
                .filter(|field| !field.relevance.is_erased());
            if fields.len() != declarations.clone().count() {
                return Err(malformed());
            }
            let mut value = TerminalStructuralValue::minted(
                self.local_structural_identities.allocate()?,
                result.structural_type,
                result.qualifications.clone(),
            );
            let mut storage = ConstructorStorage::new(self.account.as_ref());

            let mut consumed = Vec::new();
            let mut claim_operands = Vec::new();
            let mut frontier = self.live_affine_frontier.clone();
            let checked = self.program.package_sites()?;
            for (binding, declaration) in fields.iter().zip(declarations) {
                if binding.field != declaration.id || declaration.relevance.is_erased() {
                    return Err(malformed());
                }
                let field_type = checked
                    .field_type(self.current_machine, operation, binding.field)
                    .unwrap_or(&declaration.field_type);
                match &binding.value {
                    terminal_psi::RecordFieldValue::Uninitialized => continue,
                    terminal_psi::RecordFieldValue::Scalar { value: operand, .. }
                    | terminal_psi::RecordFieldValue::PendingScalar { value: operand } => {
                        let scalar = self.scalar_value(*operand)?;
                        let matches = field_type.scalar_type() == Some(scalar.scalar_type())
                            || matches!(
                                (field_type.scalar_type(), scalar.scalar_type()),
                                (
                                    Some(semantic_vocabulary::ScalarType::Callable(dst)),
                                    semantic_vocabulary::ScalarType::Callable(src),
                                ) if self
                                    .program
                                    .catalogs
                                    .execution
                                    .callables
                                    .structural_widens_from(dst, src)
                            )
                            || checked.repacked_field(self.current_machine, operation, binding.field).is_some_and(|origin| {
                                matches!(scalar.scalar_type(), semantic_vocabulary::ScalarType::Callable(actual)
                                    if checked.admits_descriptor(&self.program.catalogs, self.current_machine, origin, actual))
                            });
                        if !matches || !terminal_scalar_belongs_to_type(&scalar) {
                            return Err(malformed());
                        }
                        storage.stage_scalar_endpoint(
                        &crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(
                            StructuralScalarRuntimeField::member(
                                StructuralRuntimePlace::from(&value),
                                binding.field,
                            ),
                        ),
                        scalar,
                    )?;
                    }
                    terminal_psi::RecordFieldValue::Structural(argument) => {
                        claim_operands.push((
                            argument,
                            vec![StructuralPathSegment::Field(declaration.identity)],
                        ));
                        let child = ConstructorValue::resolve(self, argument)?;
                        let field_prefix = [StructuralPathSegment::Field(declaration.identity)];
                        if *field_type != declaration.field_type {
                            let mut actual_rows = Vec::new();
                            child.append_memberships(&field_prefix, &mut actual_rows);
                            let (actual_whole, actual_projected) =
                                terminal_psi::StructuralPathQualification::select(
                                    &[],
                                    &actual_rows,
                                    &field_prefix,
                                );
                            let (public_whole, public_projected) =
                                terminal_psi::StructuralPathQualification::select(
                                    &[],
                                    &result.projected_qualifications,
                                    &field_prefix,
                                );
                            let op_ref = self
                                .program
                                .verified_machine(self.current_machine)?
                                .operations()
                                .find(|candidate| candidate.id == operation)
                                .ok_or_else(malformed)?;
                            if !checked.field_memberships(
                                &self.program.catalogs,
                                self.current_machine,
                                op_ref,
                                declaration.id,
                                &terminal_semantics::structural_qualifications::Memberships {
                                    whole: public_whole,
                                    projected: public_projected,
                                },
                                &terminal_semantics::structural_qualifications::Memberships {
                                    whole: actual_whole,
                                    projected: actual_projected,
                                },
                            ) {
                                return Err(malformed());
                            }
                            for row in &result.projected_qualifications {
                                if row.path.first() == field_prefix.first() {
                                    value.projected_qualifications.push(row.clone());
                                }
                            }
                        } else {
                            child.append_memberships(
                                &field_prefix,
                                &mut value.projected_qualifications,
                            );
                        }
                        if let Some(bytes) = self.prepare_constructor_byte_field(
                            declaration,
                            argument,
                            &child,
                            &mut frontier,
                            &mut consumed,
                        )? {
                            storage.stage_byte_field(
                                crate::boundary::values::StructuralByteSequenceRuntimeField {
                                    parent: StructuralRuntimePlace::from(&value),
                                    namespace:
                                        crate::boundary::values::StructuralFieldNamespace::Member,
                                    field: binding.field,
                                },
                                bytes,
                            )?;
                            continue;
                        }
                        if argument.access != StructuralAccess::Owned
                            || *field_type
                                != StructuralFieldType::Structural(child.structural_type())
                        {
                            return Err(malformed());
                        }
                        let transfers_custody =
                            self.stage_constructor_operand(argument, &mut frontier, &mut consumed)?;
                        let mut member_path = value.path.clone();
                        member_path.push(StructuralPathSegment::Field(declaration.identity));
                        let home = StructuralRuntimePlace {
                            opaque_identity: value.opaque_identity,
                            path: member_path,
                        };
                        storage.stage(self, argument, &child, &home, transfers_custody)?;
                        if *field_type != declaration.field_type
                            && matches!(
                                self.structural_declaration(child.structural_type())?.shape,
                                StructuralTypeShape::Record { .. }
                            )
                            && !storage.package_owner_storage.contains_key(&home)
                        {
                            storage
                                .package_owner_storage
                                .insert(home, child.structural_type())?;
                        }
                    }
                }
            }
            value.projected_qualifications.sort();
            value.projected_qualifications.dedup();
            storage.validate_projected_memberships(
                self,
                &value,
                result.projected_qualifications.iter().filter(|row| {
                    !terminal_psi::uninitialized_constructor_member(
                        &declaration.shape,
                        None,
                        fields,
                        &row.path,
                    )
                }),
            )?;
            storage.publish_construction(
                self,
                result,
                value,
                &claim_operands,
                frontier,
                &consumed,
            )?;
            Ok(())
        }
        pub(crate) fn stage_owned_value_arguments(
            &self,
            parameters: &[StructuralParameterDeclaration],
            values: &mut RuntimeRows<semantic_vocabulary::PlaceId, TerminalStructuralValue>,
            cursor: &mut Option<u64>,
        ) -> Result<ConstructorStorage, TerminalInterpretError> {
            let mut payload = ConstructorStorage::new(self.account.as_ref());
            for parameter in parameters {
                if parameter.access != StructuralAccess::Owned
                    || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                {
                    continue;
                }
                let types = self.structural_types();
                let declaration = types.declaration(&parameter.structural_type)?;
                let composite = declaration.shape.is_composite_shape();
                let primitive = match declaration.shape {
                    StructuralTypeShape::PrimitiveScalar(scalar_type) => Some(scalar_type),
                    _ => None,
                };
                if !composite
                    && primitive.is_none()
                    && !declaration.is_bounded_owned_byte_sequence()
                {
                    continue;
                }
                let value = values.get_mut(&parameter.place).ok_or(
                    TerminalInterpretError::VerifiedStructuralPlaceMissing(parameter.place),
                )?;
                let source = StructuralRuntimePlace::from(&*value);
                let identity = self.local_structural_identities.allocate_staged(cursor)?;
                if let Some(scalar_type) = primitive {
                    let (storage, actual, shared_view) =
                        self.primitive_view_access(value, &[], scalar_type, false)?;
                    let scalar = self.read_primitive_storage(
                        parameter.place,
                        storage,
                        actual,
                        scalar_type,
                        shared_view,
                    )?;
                    payload.stage_scalar_endpoint(
                        &crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(
                            StructuralRuntimePlace {
                                opaque_identity: identity,
                                path: Vec::new(),
                            },
                        ),
                        scalar,
                    )?;
                } else if composite {
                    payload.stage_subtree(
                        self,
                        &source,
                        &StructuralRuntimePlace {
                            opaque_identity: identity,
                            path: Vec::new(),
                        },
                        false,
                    )?;
                }
                value.opaque_identity = identity;
                value.path.clear();
            }
            Ok(payload)
        }
    }
}
