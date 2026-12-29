#![deny(clippy::wildcard_enum_match_arm)]
// We verify requested provider installations against one artifact's callable
// catalog and retain the checked execution identity, receiving applications, and
// region arguments needed by downstream consumers.
//
// `admit_provider_selections` indexes `module.interfaces.provider_candidates` by
// `BoundaryMachineId` (`CandidateBoundaryIndex`), refuses empty identities,
// non-callable boundaries, duplicate boundary selections, missing bodies,
// weakened termination guarantees (`boundary.unconditional_termination`), and
// conservation failures (`provider_candidates::conservation::verify`). The
// resulting `AdmittedProviderSelections` stores entries sorted by
// `BoundaryMachineId` so `provider_entry` probes direct 1-based slots before
// falling back to binary search, and `admit_folded_constant_closure` verifies that
// historical folded-constant providers match the runtime selection.
//
// Submodules extend this admission surface to whole-program closure and cross-
// artifact boundaries:
//   - `logical_reach`: computes the fixpoint of reached boundaries and checked
//     provider bodies for a target and entry set.
//   - `dependency_reach`: enforces per-edge package reach ceilings and `Unsafe`
//     opt-in gates over the reached call graph.
//   - `component`: admits a provider in a separately published artifact against a
//     receiving boundary and projects its membership maps and progress summary.
//
// Scope boundary: this crate validates and seals provider selections against
// published Terminal Psi metadata; it does not compile, link, or execute provider
// bodies.
#![forbid(unsafe_code)]

#[path = "dependency_reach/dependency_reach.rs"]
pub mod dependency_reach;
mod direct_reach;
pub use direct_reach::SharedDirectModuleCache;
pub mod logical_reach;

#[path = "component/component.rs"]
mod component;
pub use component::{
    AdmittedComponentProvider, admit_component_provider, invocation_progress_failure,
};

pub use terminal_semantics::synchronization::{
    PausedCall, PrivateWaitFailure, ProgressScope, ProgressStart,
};

use semantic_vocabulary::{BoundaryMachineId, MachineId};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ProviderInstallationSelection {
    pub boundary: BoundaryMachineId,
    pub provider_identity: Box<str>,
    pub provider_declaration: Box<str>,
    pub candidate: MachineId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedProviderSelections {
    code_identity: terminal_codec::TerminalExecutionIdentity,
    providers: std::sync::Arc<[(BoundaryMachineId, AdmittedProviderSelection)]>, // Strictly sorted by `BoundaryMachineId`; unique per boundary.
    folded_constant_target: Option<std::sync::Arc<str>>, // Set once `admit_folded_constant_closure` validates target constants.
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AdmittedProviderSelection {
    candidate: MachineId,
    provider_declaration: terminal_psi::NominalDeclarationIdentity,
    declaration_application: terminal_psi::TerminalIdentityIndex,
    receiving_application: terminal_psi::TerminalIdentityIndex,
    receiving_region_arguments: Vec<terminal_psi::TerminalIdentityIndex>,
}

impl AdmittedProviderSelections {
    fn provider_entry(&self, boundary: BoundaryMachineId) -> Option<&AdmittedProviderSelection> {
        let providers = self.providers.as_ref();
        if providers.is_empty() {
            return None;
        }
        if let Some(slot) = boundary
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some((id, selected)) = providers.get(slot)
            && *id == boundary
        {
            return Some(selected);
        }
        let first = &providers[0];
        if boundary <= first.0 {
            return (boundary == first.0).then_some(&first.1);
        }
        let last_index = providers.len() - 1;
        let last = &providers[last_index];
        if boundary >= last.0 {
            return (boundary == last.0).then_some(&last.1);
        }
        if last_index <= 1 {
            return None;
        }
        providers[1..last_index]
            .binary_search_by_key(&boundary, |&(id, _)| id)
            .ok()
            .map(|index| &providers[1 + index].1)
    }

    pub fn is_subset_of(&self, complete: &Self) -> bool {
        if self.code_identity != complete.code_identity
            || self.providers.len() > complete.providers.len()
            || !self
                .folded_constant_target
                .as_ref()
                .is_none_or(|target| complete.folded_constant_target.as_ref() == Some(target))
        {
            return false;
        }
        if self.providers.is_empty() {
            return true;
        }
        if self.providers.len() == complete.providers.len() {
            return self.providers == complete.providers;
        }
        if self.providers[0].0 < complete.providers[0].0
            || self.providers[self.providers.len() - 1].0
                > complete.providers[complete.providers.len() - 1].0
        {
            return false;
        }
        if self.providers.len().saturating_mul(4) >= complete.providers.len() {
            let mut complete_index = 0usize;
            for (sub_index, (boundary, selected)) in self.providers.iter().enumerate() {
                if self.providers.len() - sub_index > complete.providers.len() - complete_index {
                    return false;
                }
                while complete_index < complete.providers.len()
                    && complete.providers[complete_index].0 < *boundary
                {
                    complete_index += 1;
                }
                let Some((other_boundary, other_selected)) = complete.providers.get(complete_index)
                else {
                    return false;
                };
                if other_boundary != boundary || other_selected != selected {
                    return false;
                }
                complete_index += 1;
            }
            return true;
        }
        self.providers
            .iter()
            .all(|(boundary, selected)| complete.provider_entry(*boundary) == Some(selected))
    }

    pub fn admit_folded_constant_closure(
        mut self,
        artifact: terminal_codec::TerminalArtifactView<'_>,
        target: &str,
        plan_preimages: &[Vec<u8>],
    ) -> Result<Self, String> {
        if self.code_identity
            != terminal_codec::TerminalExecutionIdentity::portable(artifact.identity())
        {
            return Err("folded constant closure names another Terminal artifact".into());
        }
        let module = artifact.module();
        module
            .scalars
            .folded_constants
            .validate(module)
            .map_err(str::to_owned)?;
        if module.scalars.folded_constants.target.as_deref() != Some(target) {
            return Err("folded constant closure belongs to another target".into());
        }
        module
            .scalars
            .folded_constants
            .validate_plan_inputs(target, plan_preimages)
            .map_err(str::to_owned)?;
        let candidate_index = CandidateBoundaryIndex::new(&module.interfaces.provider_candidates);
        let mut historical = Vec::new();
        for dependency in module
            .scalars
            .folded_constants
            .dependencies
            .iter()
            .filter(|dependency| dependency.target.as_ref() == target)
        {
            let Some(association) = &dependency.candidate else {
                continue;
            };
            let candidate = unique_folded_constant_candidate(
                &candidate_index,
                association,
                dependency.requirement,
            )?;
            if self.provider_entry(candidate.boundary).is_some()
                && !self.contains_candidate(candidate)
            {
                return Err("runtime provider substitutes the folded constant realization".into());
            }
            historical.push(ProviderInstallationSelection {
                boundary: candidate.boundary,
                candidate: candidate.candidate,
                provider_identity: module
                    .identities
                    .text(candidate.provider_identity)
                    .ok_or("historical provider identity is absent")?
                    .into(),
                provider_declaration: module
                    .identities
                    .text(candidate.provider_declaration.identity())
                    .ok_or("historical selecting declaration is absent")?
                    .into(),
            });
        }
        if historical.len() > 1 {
            if !historical.is_sorted() {
                historical.sort_unstable();
            }
            historical.dedup();
        }
        admit_provider_selections(
            module,
            terminal_codec::TerminalExecutionIdentity::portable(artifact.identity()),
            &historical,
        )
        .map_err(|error| format!("folded constant catalog admission rejected: {error:?}"))?;
        self.folded_constant_target = Some(std::sync::Arc::from(target));
        Ok(self)
    }

    pub fn folded_constant_target(&self) -> Option<&str> {
        self.folded_constant_target.as_deref()
    }
    pub fn contains_candidate(
        &self,
        candidate: &terminal_psi::ProviderCandidateConformance,
    ) -> bool {
        self.provider_entry(candidate.boundary)
            .is_some_and(|installed| {
                installed.candidate == candidate.candidate
                    && installed.provider_declaration == candidate.provider_declaration
                    && installed.declaration_application == candidate.declaration_application
                    && installed.receiving_application == candidate.receiving_application
                    && installed.receiving_region_arguments == candidate.receiving_region_arguments
            })
    }

    pub fn terminal_psi(&self) -> terminal_psi::TerminalPsiIdentity {
        self.code_identity.semantic()
    }

    pub fn execution_identity(&self) -> &terminal_codec::TerminalExecutionIdentity {
        &self.code_identity
    }

    pub fn receiving_application(
        &self,
        boundary: BoundaryMachineId,
    ) -> terminal_psi::TerminalIdentityIndex {
        self.provider_entry(boundary).map_or(
            terminal_psi::TerminalIdentityIndex::default(),
            |selection| selection.receiving_application,
        )
    }

    pub fn receiving_region_arguments(
        &self,
        boundary: BoundaryMachineId,
    ) -> &[terminal_psi::TerminalIdentityIndex] {
        self.provider_entry(boundary).map_or(&[], |selection| {
            selection.receiving_region_arguments.as_slice()
        })
    }

    pub fn providers(&self) -> impl Iterator<Item = (BoundaryMachineId, MachineId)> + '_ {
        self.providers
            .iter()
            .map(|(boundary, selection)| (*boundary, selection.candidate))
    }
}

#[derive(Debug)]
pub enum ProviderInstallationError {
    SemanticDecode(terminal_codec::CodecError),
    UnknownOrDuplicateSelection {
        boundary: BoundaryMachineId,
        candidate: MachineId,
    },
}

pub fn admit_provider_execution_installation(
    code: terminal_codec::TerminalExecutionView<'_>,
    selections: &[ProviderInstallationSelection],
) -> Result<AdmittedProviderSelections, ProviderInstallationError> {
    admit_provider_selections(code.module(), code.custody_identity(), selections)
}

pub fn admit_provider_installation(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    selections: &[ProviderInstallationSelection],
) -> Result<AdmittedProviderSelections, ProviderInstallationError> {
    admit_provider_selections(
        artifact.module(),
        terminal_codec::TerminalExecutionIdentity::portable(artifact.identity()),
        selections,
    )
}

pub fn admit_provider_installation_from_artifact(
    semantic_bytes: &[u8],
    selections: &[ProviderInstallationSelection],
) -> Result<AdmittedProviderSelections, ProviderInstallationError> {
    let module = terminal_codec::decode_module(semantic_bytes)
        .map_err(ProviderInstallationError::SemanticDecode)?;
    let identity = terminal_codec::terminal_psi_identity(&module)
        .map_err(ProviderInstallationError::SemanticDecode)?;
    admit_provider_selections(
        &module,
        terminal_codec::TerminalExecutionIdentity::portable(identity),
        selections,
    )
}

enum CandidateBoundaryIndex<'module> {
    Borrowed(&'module [terminal_psi::ProviderCandidateConformance]),
    Sorted(Vec<&'module terminal_psi::ProviderCandidateConformance>),
}

impl<'module> CandidateBoundaryIndex<'module> {
    fn new(candidates: &'module [terminal_psi::ProviderCandidateConformance]) -> Self {
        if candidates.is_sorted_by_key(|candidate| candidate.boundary) {
            Self::Borrowed(candidates)
        } else {
            let mut sorted: Vec<_> = candidates.iter().collect();
            sorted.sort_unstable_by_key(|candidate| candidate.boundary);
            Self::Sorted(sorted)
        }
    }

    fn candidates_for_boundary(
        &self,
        boundary: BoundaryMachineId,
    ) -> impl Iterator<Item = &'module terminal_psi::ProviderCandidateConformance> + '_ {
        let (borrowed, sorted): (&[terminal_psi::ProviderCandidateConformance], &[&_]) = match self
        {
            Self::Borrowed(slice) => {
                let start = if slice.is_empty() || boundary <= slice[0].boundary {
                    0
                } else if boundary > slice[slice.len() - 1].boundary {
                    slice.len()
                } else {
                    1 + slice[1..].partition_point(|candidate| candidate.boundary < boundary)
                };
                (&slice[start..], &[])
            }
            Self::Sorted(slice) => {
                let start = if slice.is_empty() || boundary <= slice[0].boundary {
                    0
                } else if boundary > slice[slice.len() - 1].boundary {
                    slice.len()
                } else {
                    1 + slice[1..].partition_point(|candidate| candidate.boundary < boundary)
                };
                (&[], &slice[start..])
            }
        };
        borrowed
            .iter()
            .take_while(move |candidate| candidate.boundary == boundary)
            .chain(
                sorted
                    .iter()
                    .copied()
                    .take_while(move |candidate| candidate.boundary == boundary),
            )
    }
}

fn unique_folded_constant_candidate<'module>(
    candidate_index: &CandidateBoundaryIndex<'module>,
    association: &terminal_psi::FoldedConstantCandidate,
    requirement: terminal_psi::TerminalIdentityIndex,
) -> Result<&'module terminal_psi::ProviderCandidateConformance, String> {
    let mut matches = candidate_index
        .candidates_for_boundary(association.boundary)
        .filter(|candidate| {
            candidate.candidate == association.machine
                && candidate.provider_declaration == association.declaration
                && candidate.source_requirement_identity == requirement
        });
    let candidate = matches
        .next()
        .ok_or("folded constant historical candidate is absent")?;
    if matches.next().is_some() {
        return Err("folded constant historical candidate is ambiguous".into());
    }
    Ok(candidate)
}

fn first_duplicate_boundary_selection(
    selections: &[ProviderInstallationSelection],
) -> Option<usize> {
    if selections.len() <= 1 {
        return None;
    }
    if selections.len() == 2 {
        return (selections[0].boundary == selections[1].boundary).then_some(1);
    }
    if selections
        .windows(2)
        .all(|pair| pair[0].boundary < pair[1].boundary)
    {
        return None;
    }
    let mut indexed: Vec<_> = selections
        .iter()
        .enumerate()
        .map(|(selection_index, selection)| (selection.boundary, selection_index))
        .collect();
    indexed.sort_unstable();
    let mut earliest: Option<usize> = None;
    for pair in indexed.windows(2) {
        if pair[0].0 == pair[1].0 {
            let duplicate_index = pair[1].1;
            earliest = Some(earliest.map_or(duplicate_index, |best| best.min(duplicate_index)));
        }
    }
    earliest
}

fn admit_provider_selections(
    module: &terminal_psi::TerminalModule,
    identity: terminal_codec::TerminalExecutionIdentity,
    selections: &[ProviderInstallationSelection],
) -> Result<AdmittedProviderSelections, ProviderInstallationError> {
    let mut installed: Vec<(BoundaryMachineId, AdmittedProviderSelection)> =
        Vec::with_capacity(selections.len());
    if !selections.is_empty() {
        let candidate_index = CandidateBoundaryIndex::new(&module.interfaces.provider_candidates);
        let first_dup_boundary = first_duplicate_boundary_selection(selections);
        for (selection_index, selection) in selections.iter().enumerate() {
            let mut candidates = candidate_index
                .candidates_for_boundary(selection.boundary)
                .filter(|candidate| {
                    module.identities.text(candidate.provider_identity)
                        == Some(selection.provider_identity.as_ref())
                        && module
                            .identities
                            .text(candidate.provider_declaration.identity())
                            == Some(selection.provider_declaration.as_ref())
                        && candidate.candidate == selection.candidate
                });
            let candidate = candidates.next();
            let boundary = module.boundary_machine(selection.boundary);
            let is_callable = boundary
                .is_some_and(|row| row.role == terminal_psi::BoundaryDeclarationRole::Callable);
            if selection.provider_identity.is_empty()
                || selection.provider_declaration.is_empty()
                || !is_callable
                || first_dup_boundary == Some(selection_index)
                || candidates.next().is_some()
            {
                return Err(ProviderInstallationError::UnknownOrDuplicateSelection {
                    boundary: selection.boundary,
                    candidate: selection.candidate,
                });
            }
            let Some(candidate) = candidate else {
                return Err(ProviderInstallationError::UnknownOrDuplicateSelection {
                    boundary: selection.boundary,
                    candidate: selection.candidate,
                });
            };
            let Some(boundary) = boundary else {
                return Err(ProviderInstallationError::SemanticDecode(
                    terminal_codec::CodecError::MalformedStructuralFoundation(
                        "selected provider requirement is missing",
                    ),
                ));
            };
            let Some(machine) = module.machine(candidate.candidate) else {
                return Err(ProviderInstallationError::SemanticDecode(
                    terminal_codec::CodecError::MalformedStructuralFoundation(
                        "selected provider candidate body is missing",
                    ),
                ));
            };
            if boundary.unconditional_termination
                && machine.contract.termination != semantic_vocabulary::Termination::Terminates
            {
                return Err(ProviderInstallationError::SemanticDecode(
                    terminal_codec::CodecError::MalformedStructuralFoundation(
                        "selected provider lacks the boundary's termination guarantee",
                    ),
                ));
            }
            terminal_semantics::provider_candidates::conservation::verify(module, candidate)
                .map_err(|reason| {
                    ProviderInstallationError::SemanticDecode(
                        terminal_codec::CodecError::MalformedStructuralFoundation(reason),
                    )
                })?;
            installed.push((
                selection.boundary,
                AdmittedProviderSelection {
                    candidate: candidate.candidate,
                    provider_declaration: candidate.provider_declaration.clone(),
                    declaration_application: candidate.declaration_application,
                    receiving_application: candidate.receiving_application,
                    receiving_region_arguments: candidate.receiving_region_arguments.clone(),
                },
            ));
        }
        if installed.len() > 1 && !installed.is_sorted_by_key(|&(id, _)| id) {
            installed.sort_unstable_by_key(|&(id, _)| id);
        }
    }
    Ok(AdmittedProviderSelections {
        code_identity: identity,
        providers: installed.into(),
        folded_constant_target: None,
    })
}

#[cfg(test)]
mod termination_tests {
    use super::*;
    use semantic_vocabulary::{BlockId, ContractId, Termination};
    use terminal_psi::{
        BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryRequirementKind, MachineContract,
        NominalDeclarationIdentity, ProviderCandidateConformance, ProviderRefinement,
        ProviderSignature, RegisterTargetApplicability, TerminalIdentityTableBuilder,
        TerminalMachine, TerminalModule, TerminalPsiIdentity,
    };

    fn fixture_module(
        boundary_terminates: bool,
        candidate_termination: Termination,
    ) -> (TerminalModule, ProviderInstallationSelection) {
        let boundary_id = BoundaryMachineId::new(1).unwrap();
        let machine_id = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(machine_id);
        let mut identities = TerminalIdentityTableBuilder::default();
        let req_id = identities.intern("pkg::Work::run");
        let prov_id = identities.intern("pkg::Impl::run");
        let prov_declaration = identities.intern("pkg::Impl");
        let owner_id = identities.intern("pkg::Work");
        module.identities = identities.build();

        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: boundary_id,
                identity: req_id,
                owner: NominalDeclarationIdentity::new(owner_id),
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Trait,
                completion: BoundaryCompletion::NormalReturn,
                unconditional_termination: boundary_terminates,
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                result_reference_regions: Vec::new(),
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
                declaration: None,
                numeric_intrinsic: None,
            });

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = candidate_termination;
        module.machines.push(TerminalMachine {
            id: machine_id,
            entry: BlockId::new(1).unwrap(),
            blocks: Default::default(),
            contract,
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            attachment: None,
            ranked_scc: None,
            call_formations: Default::default(),
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
        });

        module
            .interfaces
            .provider_candidates
            .push(ProviderCandidateConformance {
                boundary: boundary_id,
                requirement_identity: req_id,
                source_requirement_identity: req_id,
                declaration_application: Default::default(),
                receiving_application: Default::default(),
                receiving_region_arguments: Vec::new(),
                provider_identity: prov_id,
                provider_declaration: NominalDeclarationIdentity::new(prov_declaration),
                candidate_identity: prov_id,
                source_candidate_identity: prov_id,
                source_candidate_package_identity: None,
                candidate: machine_id,
                signature: ProviderSignature {
                    parameters: Vec::new(),
                },
                refinement: ProviderRefinement {
                    positional_parameters: Vec::new(),
                    required_domains: Vec::new(),
                    realized_service_ceiling: Vec::new(),
                },
            });

        let selection = ProviderInstallationSelection {
            boundary: boundary_id,
            provider_identity: "pkg::Impl::run".into(),
            provider_declaration: "pkg::Impl".into(),
            candidate: machine_id,
        };
        (module, selection)
    }

    #[test]
    fn canonical_provider_wire_matches_ordered_machine_stream_across_waves() {
        use terminal_codec::sealing::{
            StreamingFormat330Encoder, encode_closed_execution_module, encoded_fingerprint,
        };
        let (mut module, _) = fixture_module(true, Termination::Terminates);
        for ordinal in 2..=1025 {
            let mut machine = module.machines[0].clone();
            machine.id = MachineId::new(ordinal).unwrap();
            machine.contract.id = ContractId::new(ordinal).unwrap();
            module.machines.push(machine);
        }
        let mut serial = StreamingFormat330Encoder::new(module.machines.len()).unwrap();
        for machine in &module.machines {
            serial.push_machine(machine).unwrap();
        }
        let expected = serial.finish(&module).unwrap().0;
        let actual = encode_closed_execution_module(&module).unwrap().0;
        assert_eq!(
            encoded_fingerprint(&module, &actual),
            encoded_fingerprint(&module, &expected)
        );
        assert!(
            actual == expected,
            "Format 330 bytes changed across machine waves"
        );
    }

    #[test]
    fn provider_admission_enforces_boundary_termination_guarantee() {
        let identity = terminal_codec::TerminalExecutionIdentity::portable(TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0; 32]),
        });

        // Terminating candidate satisfies terminating boundary.
        let (module, selection) = fixture_module(true, Termination::Terminates);
        assert!(admit_provider_selections(&module, identity.clone(), &[selection]).is_ok());

        // Non-terminating candidate is refused for terminating boundary.
        let (module, selection) = fixture_module(true, Termination::NoGuarantee);
        let err = admit_provider_selections(&module, identity.clone(), &[selection]).unwrap_err();
        assert!(
            matches!(
                err,
                ProviderInstallationError::SemanticDecode(
                    terminal_codec::CodecError::MalformedStructuralFoundation(reason)
                ) if reason.contains("termination guarantee")
            ),
            "unexpected error: {err:?}"
        );

        // Terminating candidate satisfies a terminates? boundary.
        let (module, selection) = fixture_module(false, Termination::Terminates);
        assert!(admit_provider_selections(&module, identity, &[selection]).is_ok());
    }

    #[test]
    fn candidate_boundary_index_and_duplicate_scan_handle_sorted_and_unsorted_inputs() {
        let (mut module, selection_one) = fixture_module(true, Termination::Terminates);
        let boundary_two = BoundaryMachineId::new(2).unwrap();
        let boundary_three = BoundaryMachineId::new(3).unwrap();
        let mut candidate_two = module.interfaces.provider_candidates[0].clone();
        candidate_two.boundary = boundary_two;
        let mut candidate_three = module.interfaces.provider_candidates[0].clone();
        candidate_three.boundary = boundary_three;
        module.interfaces.provider_candidates.push(candidate_two);
        module.interfaces.provider_candidates.push(candidate_three);

        let sorted_index = CandidateBoundaryIndex::new(&module.interfaces.provider_candidates);
        assert!(matches!(sorted_index, CandidateBoundaryIndex::Borrowed(_)));
        assert_eq!(
            sorted_index.candidates_for_boundary(boundary_two).count(),
            1
        );
        assert_eq!(
            sorted_index
                .candidates_for_boundary(BoundaryMachineId::new(9).unwrap())
                .count(),
            0
        );

        module.interfaces.provider_candidates.swap(0, 2);
        let unsorted_index = CandidateBoundaryIndex::new(&module.interfaces.provider_candidates);
        assert!(matches!(unsorted_index, CandidateBoundaryIndex::Sorted(_)));
        assert_eq!(
            unsorted_index
                .candidates_for_boundary(boundary_three)
                .count(),
            1
        );

        let mut selection_two = selection_one.clone();
        selection_two.boundary = boundary_two;
        let mut selection_three = selection_one.clone();
        selection_three.boundary = boundary_three;
        assert_eq!(
            first_duplicate_boundary_selection(&[
                selection_one.clone(),
                selection_two.clone(),
                selection_three.clone(),
            ]),
            None
        );
        assert_eq!(
            first_duplicate_boundary_selection(&[selection_one.clone(), selection_one.clone()]),
            Some(1)
        );
        assert_eq!(
            first_duplicate_boundary_selection(&[
                selection_three,
                selection_one.clone(),
                selection_two,
                selection_one,
            ]),
            Some(3)
        );
    }

    #[test]
    fn folded_constant_candidate_lookup_rejects_absent_and_ambiguous_matches() {
        let (mut module, _) = fixture_module(true, Termination::Terminates);
        let first = module.interfaces.provider_candidates[0].clone();
        let association = terminal_psi::FoldedConstantCandidate {
            boundary: first.boundary,
            machine: first.candidate,
            declaration: first.provider_declaration.clone(),
        };

        let index = CandidateBoundaryIndex::new(&module.interfaces.provider_candidates);
        assert_eq!(
            unique_folded_constant_candidate(
                &index,
                &association,
                first.source_requirement_identity,
            )
            .unwrap()
            .candidate,
            first.candidate
        );

        let missing = terminal_psi::FoldedConstantCandidate {
            boundary: BoundaryMachineId::new(9).unwrap(),
            ..association.clone()
        };
        assert_eq!(
            unique_folded_constant_candidate(&index, &missing, first.source_requirement_identity)
                .unwrap_err(),
            "folded constant historical candidate is absent"
        );

        module.interfaces.provider_candidates.push(first.clone());
        let duplicate_index = CandidateBoundaryIndex::new(&module.interfaces.provider_candidates);
        assert_eq!(
            unique_folded_constant_candidate(
                &duplicate_index,
                &association,
                first.source_requirement_identity,
            )
            .unwrap_err(),
            "folded constant historical candidate is ambiguous"
        );
    }
}
