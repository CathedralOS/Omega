// Installed provider call validation and required claim-content projection joining.
//
// Psi owns operand types, availability, paths, access, and source custody.
// Installation joins the exact retained call to its selected conformance and
// substitutes candidate completion and content claims across machine
// namespaces. Requiring the caller's consumed value to be an unchanged entry
// parameter would repeat a narrower ownership judgment and reject ordinary
// locals or relocated values.
//
// For content claims, the canonical operation and completion receipt
// authenticate current custody. Claim identity survives moves and admitted
// qualification introduction, so a later home may carry additional independent
// content projections; `claim_content_projections` selects projections on the
// required formal at the argument-relative path without establish-time history
// scanning.

use super::ProviderInstallationError;
use abstract_operations::{AbstractFunctionResult, AbstractOperation};
use operation_evidence::provider_calls::InstalledProviderCallEvidence;
use terminal_psi::{
    ClaimContentProjection, ProviderCandidateConformance, StructuralParameterDeclaration,
    StructuralPathQualification, StructuralPathSegment, TerminalModule,
};

fn external_completion_provider_result(
    completion: semantic_vocabulary::BoundaryCompletion,
    required: &terminal_psi::BoundaryMachineResult,
    supplied: &terminal_psi::TerminalMachineResult,
    types: &[terminal_psi::StructuralTypeDeclaration],
    requirement: terminal_psi::TerminalIdentityIndex,
    declaration: Option<&terminal_psi::NominalDeclarationIdentity>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
) -> Result<(), String> {
    if !terminal_semantics::inhabitation::external_result_is_erased(
        completion,
        required.structural(),
        types,
    )? {
        return Err("checked external-completion provider has a normal return contract".into());
    }
    if !required.accepts_provider_result(supplied, requirement, declaration, domains) {
        return Err(
            "checked external-completion provider changes the declared logical result".into(),
        );
    }
    Ok(())
}

// Borrows the slice directly when strictly sorted; otherwise builds a
// deduplicated index that keeps the first occurrence for duplicate keys.
enum SortedKeyIndex<'a, T, K> {
    Direct(&'a [T], fn(&T) -> K),
    Indexed {
        items: &'a [T],
        entries: Vec<(K, usize)>,
    },
}

impl<'a, T, K: Ord + Copy> SortedKeyIndex<'a, T, K> {
    fn new(items: &'a [T], key: fn(&T) -> K) -> Self {
        if items.windows(2).all(|pair| key(&pair[0]) < key(&pair[1])) {
            return Self::Direct(items, key);
        }
        let mut entries: Vec<(K, usize)> = items
            .iter()
            .enumerate()
            .map(|(row_position, row)| (key(row), row_position))
            .collect();
        if entries.len() > 1 {
            if !entries.is_sorted_by_key(|&(id, row_position)| (id, row_position)) {
                entries.sort_unstable_by_key(|&(id, row_position)| (id, row_position));
            }
            entries.dedup_by_key(|(id, _)| *id);
        }
        Self::Indexed { items, entries }
    }

    fn get(&self, target: K) -> Option<&'a T> {
        match self {
            Self::Direct(items, key) => items
                .binary_search_by_key(&target, key)
                .ok()
                .map(|item_index| &items[item_index]),
            Self::Indexed { items, entries } => entries
                .binary_search_by_key(&target, |(id, _)| *id)
                .ok()
                .map(|entry_index| &items[entries[entry_index].1]),
        }
    }
}

struct ClaimMatchTracker {
    inline_mask: u64,    // Tracks up to 64 matched entry claims without heap allocation.
    overflow: Vec<bool>, // Allocated lazily when a call has more than 64 entry claims.
}

impl ClaimMatchTracker {
    fn new() -> Self {
        Self {
            inline_mask: 0,
            overflow: Vec::new(),
        }
    }

    fn reset(&mut self, len: usize) {
        self.inline_mask = 0;
        self.overflow.clear();
        if len > 64 {
            self.overflow.resize(len, false);
        }
    }

    fn mark_if_unseen(&mut self, index: usize) -> bool {
        if index < 64 && self.overflow.is_empty() {
            let bit = 1u64 << index;
            if self.inline_mask & bit != 0 {
                return false;
            }
            self.inline_mask |= bit;
            true
        } else {
            if self.overflow.is_empty() {
                self.overflow.resize(index + 1, false);
                for bit_index in 0..64 {
                    if self.inline_mask & (1u64 << bit_index) != 0
                        && bit_index < self.overflow.len()
                    {
                        self.overflow[bit_index] = true;
                    }
                }
            }
            if index >= self.overflow.len() {
                self.overflow.resize(index + 1, false);
            }
            if self.overflow[index] {
                return false;
            }
            self.overflow[index] = true;
            true
        }
    }
}

pub(super) fn validate_installed_provider_calls(
    boundary_calls: &crate::bindings::boundary_calls::BoundaryCalls<'_>,
    module: &terminal_psi::TerminalModule,
    installed: &[ProviderCandidateConformance],
) -> Result<Vec<InstalledProviderCallEvidence>, ProviderInstallationError> {
    if installed.is_empty() {
        return Ok(Vec::new());
    }
    let plan = boundary_calls.plan();
    let installed_by_boundary = SortedKeyIndex::new(installed, |row| row.boundary);
    let boundary_by_id = SortedKeyIndex::new(&plan.boundary_machines, |row| row.id);
    let function_by_id = SortedKeyIndex::new(&plan.functions, |row| row.machine);
    let mut expected_claims: Vec<(u32, &[StructuralPathSegment], semantic_vocabulary::ClaimId)> =
        Vec::new();
    let mut matched_claims = ClaimMatchTracker::new();
    let mut calls = Vec::new();
    for (caller, operations) in boundary_calls.by_caller() {
        for operation in operations {
            if let AbstractOperation::ExternalCompletion {
                psi_edge,
                boundary,
                kind,
                arguments,
                structural_arguments,
                requirement_obligations,
                frontier_lower_bound,
            } = operation
            {
                let Some(provider) = installed_by_boundary.get(*boundary) else {
                    continue;
                };
                let invocation_site =
                    semantic_vocabulary::InvocationSite::ExternalCompletion(*psi_edge);
                let malformed = || ProviderInstallationError::InstalledCallMismatch {
                    caller: caller.machine,
                    invocation_site,
                    boundary: *boundary,
                };
                let declaration = boundary_by_id.get(*boundary).ok_or_else(malformed)?;
                let candidate = module.machine(provider.candidate).ok_or_else(malformed)?;
                let source = module.machine(caller.machine).ok_or_else(malformed)?;
                let mut edges = source.blocks.iter().filter_map(|block| {
                    if let terminal_psi::Terminator::ExternalCompletion { edge, .. } =
                        &block.terminator
                        && edge == psi_edge
                    {
                        Some(&block.terminator)
                    } else {
                        None
                    }
                });
                external_completion_provider_result(
                    declaration.completion,
                    &declaration.result,
                    &candidate.result,
                    &module.types.structural_types,
                    declaration.identity,
                    declaration
                        .declaration
                        .as_ref()
                        .map(|callable| &callable.source.state),
                    &module.types.structural_domains,
                )
                .map_err(|reason| {
                    ProviderInstallationError::ExternalCompletionResultMismatch {
                        caller: caller.machine,
                        invocation_site,
                        boundary: *boundary,
                        reason: reason.into(),
                    }
                })?;
                let exact_edge = match (edges.next(), edges.next()) {
                    (
                        Some(terminal_psi::Terminator::ExternalCompletion {
                            edge: term_edge,
                            boundary: term_boundary,
                            kind: term_kind,
                            arguments: term_arguments,
                            structural_arguments: term_structural_arguments,
                            requirement_obligations: term_requirement_obligations,
                            frontier_lower_bound: term_frontier_lower_bound,
                        }),
                        None,
                    ) => {
                        term_edge == psi_edge
                            && term_boundary == boundary
                            && term_kind == kind
                            && term_arguments == arguments
                            && term_structural_arguments == structural_arguments
                            && term_requirement_obligations == requirement_obligations
                            && term_frontier_lower_bound == frontier_lower_bound
                    }
                    _ => false,
                };
                if !exact_edge
                    || declaration.identity != provider.requirement_identity
                    || declaration.completion
                        != semantic_vocabulary::BoundaryCompletion::External(*kind)
                    || declaration.scalar_parameters.len() != arguments.len()
                    || declaration.structural_parameters.len() != structural_arguments.len()
                    || candidate.parameters.len() != arguments.len()
                    || candidate.structural_parameters.len() != structural_arguments.len()
                    || !candidate.entry_claims.is_empty()
                    || !candidate.content_entry_claims.is_empty()
                {
                    return Err(malformed());
                }
                calls.push(InstalledProviderCallEvidence {
                    caller: caller.machine,
                    invocation_site,
                    boundary: *boundary,
                    provider: provider.clone(),
                    result: terminal_psi::OperationResult::Unit,
                    scalar_arguments: arguments.clone(),
                    structural_arguments: structural_arguments.clone(),
                    completion_claim_sources: Vec::new(),
                    completion_receipts: Vec::new(),
                });
                continue;
            }
            let AbstractOperation::BoundaryCall {
                psi_operation,
                suspension_crossing,
                result,
                boundary,
                arguments,
                structural_arguments,
                completion_claim_sources,
                completion_receipts,
            } = operation
            else {
                unreachable!("boundary roster contains only calls and external completions");
            };
            let Some(provider) = installed_by_boundary.get(*boundary) else {
                continue;
            };
            let malformed = || ProviderInstallationError::InstalledCallMismatch {
                caller: caller.machine,
                invocation_site: (*psi_operation).into(),
                boundary: *boundary,
            };
            let boundary_declaration = boundary_by_id.get(*boundary).ok_or_else(malformed)?;
            let candidate = function_by_id
                .get(provider.candidate)
                .ok_or_else(malformed)?;
            let terminal_candidate = module.machine(provider.candidate).ok_or_else(malformed)?;
            let terminal_caller = module.machine(caller.machine).ok_or_else(malformed)?;
            let terminal_operation = terminal_caller
                .operation(*psi_operation)
                .ok_or_else(malformed)?;
            let exact_result = match (result, &terminal_operation.result) {
                (
                    abstract_operations::AbstractBoundaryResult::Unit,
                    terminal_psi::OperationResult::Unit,
                ) => true,
                (
                    abstract_operations::AbstractBoundaryResult::Scalar(actual),
                    terminal_psi::OperationResult::Scalar(expected),
                ) => actual.value == expected.id && actual.scalar_type == expected.scalar_type,
                (
                    abstract_operations::AbstractBoundaryResult::Structural(actual),
                    terminal_psi::OperationResult::Structural(expected),
                ) => actual == expected.as_ref(),
                _ => false,
            };
            if !exact_result
                || *suspension_crossing != terminal_operation.suspension_crossing
                || boundary_declaration.identity != provider.requirement_identity
                || !matches_provider_result(
                    &terminal_operation.result,
                    boundary_declaration,
                    &candidate.result,
                    terminal_candidate,
                    &module.types.structural_domains,
                )
                || structural_arguments.len() != provider.signature.parameters.len()
                || boundary_declaration.structural_parameters.len() != structural_arguments.len()
                || candidate.structural_parameters.len() != structural_arguments.len()
            {
                return Err(malformed());
            }
            if let terminal_psi::OperationResult::Structural(result) = &terminal_operation.result
                && !terminal_semantics::result_claim_bindings_match_returns(
                    &result.claims,
                    terminal_candidate.blocks.iter().filter_map(|block| {
                        if let terminal_psi::Terminator::ReturnStructural {
                            returned_claims, ..
                        } = &block.terminator
                        {
                            Some(returned_claims.as_slice())
                        } else {
                            None
                        }
                    }),
                )
            {
                return Err(malformed());
            }
            let terminal_psi::OperationKind::BoundaryCall {
                boundary: terminal_boundary,
                arguments: terminal_arguments,
                structural_arguments: terminal_structural_arguments,
                completion_receipts: terminal_completion_receipts,
                requirement_obligations: _,
            } = &terminal_operation.kind
            else {
                return Err(malformed());
            };
            if boundary != terminal_boundary
                || arguments != terminal_arguments
                || structural_arguments != terminal_structural_arguments
                || completion_receipts != terminal_completion_receipts
            {
                return Err(malformed());
            }

            if completion_receipts.len() != terminal_candidate.entry_claims.len() {
                return Err(malformed());
            }
            if completion_receipts.is_empty() {
                if !terminal_candidate.content_entry_claims.is_empty() {
                    return Err(malformed());
                }
            } else {
                expected_claims.clear();
                expected_claims.reserve(terminal_candidate.entry_claims.len());
                for claim in &terminal_candidate.entry_claims {
                    let argument_index = terminal_psi::structural_parameter_position(
                        &terminal_candidate.structural_parameters,
                        claim.input,
                    )
                    .ok_or_else(malformed)? as u32;
                    expected_claims.push((argument_index, claim.path.as_slice(), claim.claim));
                }
                matched_claims.reset(expected_claims.len());
                for receipt in completion_receipts {
                    let mut matches =
                        expected_claims
                            .iter()
                            .enumerate()
                            .filter(|(_, (position, path, _))| {
                                *position == receipt.argument_index
                                    && *path == receipt.path.as_slice()
                            });
                    let (match_idx, (_, _, candidate_claim)) =
                        matches.next().ok_or_else(malformed)?;
                    if matches.next().is_some() || !matched_claims.mark_if_unseen(match_idx) {
                        return Err(malformed());
                    }
                    let source = completion_claim_sources
                        .iter()
                        .find(|source| source.claim == receipt.claim);
                    let content_mismatch =
                        |reason| ProviderInstallationError::InstalledContentClaimMismatch {
                            caller: caller.machine,
                            operation: *psi_operation,
                            boundary: *boundary,
                            claim: receipt.claim,
                            reason,
                        };
                    let required_parameter = boundary_declaration
                        .structural_parameters
                        .get(receipt.argument_index as usize)
                        .ok_or_else(malformed)?;
                    let required_projections =
                        claim_content_projections(module, required_parameter, &receipt.path)
                            .map_err(content_mismatch)?;
                    if let Some(candidate_content) = terminal_candidate
                        .content_entry_claims
                        .iter()
                        .find(|content| content.claim == *candidate_claim)
                    {
                        if required_projections != candidate_content.projections {
                            return Err(content_mismatch(
                                "required and provider claims have different content projections",
                            ));
                        }
                    } else if !required_projections.is_empty()
                        || source.is_some_and(|source| source.content.is_some())
                    {
                        return Err(malformed());
                    }
                }
                if terminal_candidate
                    .content_entry_claims
                    .iter()
                    .any(|content| {
                        !terminal_candidate
                            .entry_claims
                            .iter()
                            .any(|entry| entry.claim == content.claim)
                    })
                {
                    return Err(malformed());
                }
            }
            calls.push(InstalledProviderCallEvidence {
                caller: caller.machine,
                invocation_site: (*psi_operation).into(),
                result: terminal_operation.result.clone(),
                boundary: *boundary,
                provider: provider.clone(),
                scalar_arguments: arguments.clone(),
                structural_arguments: structural_arguments.clone(),
                completion_claim_sources: completion_claim_sources.clone(),
                completion_receipts: completion_receipts.clone(),
            });
        }
    }
    Ok(calls)
}

fn claim_content_projections(
    module: &TerminalModule,
    parameter: &StructuralParameterDeclaration,
    path: &[StructuralPathSegment],
) -> Result<Vec<ClaimContentProjection>, &'static str> {
    let (selected, _) = StructuralPathQualification::select(
        &parameter.qualifications,
        &parameter.projected_qualifications,
        path,
    );
    if selected.is_empty() {
        return Ok(Vec::new());
    }
    let mut projections = Vec::with_capacity(selected.len());
    for domain in selected {
        let declaration = module
            .structural_domain(domain)
            .ok_or("required content qualification is absent from the module")?;
        if let Some(projection) = &declaration.content_projection {
            projections.push(ClaimContentProjection {
                projection: projection.identity,
                algebra: projection.algebra.clone(),
            });
        }
    }
    if projections.len() > 1 {
        if !projections.is_sorted() {
            projections.sort_unstable();
        }
        projections.dedup();
    }
    Ok(projections)
}

fn matches_provider_result(
    occurrence: &terminal_psi::OperationResult,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    candidate: &AbstractFunctionResult,
    terminal_machine: &terminal_psi::TerminalMachine,
    domains: &[terminal_psi::StructuralDomainDeclaration],
) -> bool {
    if !boundary.result.accepts_provider_result(
        &terminal_machine.result,
        boundary.identity,
        boundary
            .declaration
            .as_ref()
            .map(|callable| &callable.source.state),
        domains,
    ) {
        return false;
    }
    match (
        occurrence,
        &boundary.result,
        candidate,
        &terminal_machine.result,
    ) {
        (
            terminal_psi::OperationResult::Unit,
            terminal_psi::BoundaryMachineResult::Unit,
            AbstractFunctionResult::Unit,
            terminal_psi::TerminalMachineResult::Unit,
        ) => true,
        (
            terminal_psi::OperationResult::Scalar(occurrence),
            terminal_psi::BoundaryMachineResult::Scalar(boundary),
            AbstractFunctionResult::Scalar(candidate),
            terminal_psi::TerminalMachineResult::Scalar(terminal_candidate),
        ) => {
            occurrence.value_type() == *boundary
                && candidate.scalar_type == boundary.scalar_type
                && terminal_candidate.value_type() == *boundary
                && candidate.value == terminal_candidate.id
        }
        (
            terminal_psi::OperationResult::Structural(occurrence),
            terminal_psi::BoundaryMachineResult::Structural(boundary),
            AbstractFunctionResult::Structural(candidate),
            terminal_psi::TerminalMachineResult::Structural(terminal_candidate),
        ) => {
            candidate == terminal_candidate
                && occurrence.structural_type == boundary.structural_type
                && candidate.structural_type == boundary.structural_type
                && occurrence.multiplicity == boundary.multiplicity
                && candidate.multiplicity == boundary.multiplicity
                && occurrence.qualifications == boundary.qualifications
                && occurrence.projected_qualifications == boundary.projected_qualifications
                && boundary
                    .projected_qualifications
                    .iter()
                    .all(|row| candidate.projected_qualifications.contains(row))
        }
        _ => false,
    }
}

#[cfg(test)]
mod index_tests {
    use super::*;

    #[derive(Debug, PartialEq, Eq)]
    struct Row {
        id: u32,
        tag: u32,
    }

    #[test]
    fn sorted_key_index_uses_direct_fast_path_and_stable_first_dedup() {
        let sorted = [
            Row { id: 10, tag: 1 },
            Row { id: 20, tag: 2 },
            Row { id: 30, tag: 3 },
        ];
        let direct = SortedKeyIndex::new(&sorted, |row| row.id);
        assert!(matches!(direct, SortedKeyIndex::Direct(..)));
        assert_eq!(direct.get(20).map(|row| row.tag), Some(2));
        assert_eq!(direct.get(25), None);

        // Unsorted with duplicate id=10 must preserve first occurrence (tag=101).
        let unsorted = [
            Row { id: 30, tag: 300 },
            Row { id: 10, tag: 101 },
            Row { id: 10, tag: 999 },
            Row { id: 20, tag: 200 },
        ];
        let indexed = SortedKeyIndex::new(&unsorted, |row| row.id);
        assert!(matches!(indexed, SortedKeyIndex::Indexed { .. }));
        assert_eq!(indexed.get(10).map(|row| row.tag), Some(101));
        assert_eq!(indexed.get(20).map(|row| row.tag), Some(200));
        assert_eq!(indexed.get(30).map(|row| row.tag), Some(300));
        assert_eq!(indexed.get(15), None);
    }

    #[test]
    fn claim_match_tracker_handles_inline_and_overflow_modes() {
        let mut tracker = ClaimMatchTracker::new();
        tracker.reset(4);
        assert!(tracker.mark_if_unseen(0));
        assert!(tracker.mark_if_unseen(3));
        assert!(!tracker.mark_if_unseen(3));

        // Overflow mode (> 64 claims) and reset back to inline mode.
        tracker.reset(80);
        assert!(tracker.mark_if_unseen(0));
        assert!(tracker.mark_if_unseen(79));
        assert!(!tracker.mark_if_unseen(79));

        tracker.reset(8);
        assert!(tracker.overflow.is_empty());
        assert!(tracker.mark_if_unseen(0));
        assert!(!tracker.mark_if_unseen(0));
    }
}

#[cfg(test)]
mod external_completion_tests;
