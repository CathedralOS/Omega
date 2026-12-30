// We verify, install, project, replace, and retire standalone `OwnedPsiProvider`
// images bound to a receiver's closed service schema.

#[path = "owned_provider/live_install.rs"]
pub mod live_install;
#[path = "owned_provider/loader.rs"]
pub mod loader;
#[path = "owned_provider/policy.rs"]
pub mod policy;
#[cfg(test)]
#[path = "owned_provider/tests.rs"]
mod tests;

pub use access_admission::{CodePlacementPhase, InstallationAudience};
pub use live_install::{AdmittedNativeCodeImage, LiveInstalledProvider};
pub use native_provider_runtime::compute_code_placement_digest;
pub use loader::{
    OwnedProviderCandidate, OwnedProviderSlot, ProviderLoaderImport, ProviderLoaderRegistry,
    ProviderReplaceOutcome,
};
pub use policy::{
    OwnedProviderCarrierCheck, OwnedProviderCustodyState, ProviderLoadPolicyInput,
    ProviderLoadRequest, compute_provider_bytes_digest, validate_load_provider_admission,
    validate_load_provider_policy, validate_owned_provider_carrier,
    validate_owned_provider_custody_op,
};

use component_description::{
    AcceptedComponentAssumptions, COMPONENT_DESCRIPTION_SCHEMA, ComponentVerificationRequest,
    verify_component,
};
use native_behavior_exclusions::CanonicalBehaviorExclusionSet;
use psi_authorization::AuthorizedTerminalArtifact;
use semantic_vocabulary::BoundaryMachineId;
use terminal_interpreter::{
    TerminalInstance, TerminalInstantiation, TerminalProgram, TerminalProviderBacking,
    TerminalRuntimeSupplies, TerminalRuntimeSupplyRequest,
};
use terminal_psi::{TargetMachineCallable, TerminalIdentityIndex};

/// An installed provider with no outstanding import, resource or host-effect
/// obligations. Loading a new one does not change an existing installation.
pub struct OwnedPsiProvider {
    receiver: terminal_psi::TerminalPsiIdentity, // Exact receiver artifact this installation was admitted against.
    schema_declaration: TerminalIdentityIndex,
    schema_application: TerminalIdentityIndex,
    program: TerminalProgram<'static>,
    members: Vec<InstalledMember>, // Sorted by `receiving` boundary ID for direct/binary lookup.
    exclusions: CanonicalBehaviorExclusionSet, // Inherited by every `replace_from` / `replace_staged` candidate.
    staged_backings: Vec<TerminalProviderBacking>, // Retired once-only in `retire()`.
}

/// Receipt returned when an [`OwnedPsiProvider`] is retired after its last
/// loan and outstanding invocation session end.
#[derive(Debug)]
pub struct OwnedPsiProviderRetirement {
    receiver: terminal_psi::TerminalPsiIdentity,
    provider: terminal_psi::TerminalPsiIdentity,
    retired_backings: Vec<Vec<u8>>,
}

impl OwnedPsiProviderRetirement {
    pub const fn receiver(&self) -> terminal_psi::TerminalPsiIdentity {
        self.receiver
    }

    pub const fn provider(&self) -> terminal_psi::TerminalPsiIdentity {
        self.provider
    }

    pub fn retired_backings(&self) -> &[Vec<u8>] {
        &self.retired_backings
    }

    pub fn into_retired_backings(self) -> Vec<Vec<u8>> {
        self.retired_backings
    }
}

struct InstalledMember {
    receiving: BoundaryMachineId,
    supplies: TerminalRuntimeSupplies,
}

/// Borrowed operation record projected from an installed [`OwnedPsiProvider`]
/// via [`OwnedPsiProvider::get`].
///
/// Each projected [`PsiProviderMember`] retains the `'owner` loan on the
/// installed provider even after the record itself is dropped or returned
/// through a helper, preventing replacement or retirement while any projected
/// member or started invocation remains live:
///
/// ```compile_fail,E0506
/// use psi_authorization::AuthorizedTerminalArtifact;
/// use semantic_vocabulary::BoundaryMachineId;
/// use terminal_runtime::embedding::OwnedPsiProvider;
///
/// fn swap_after_record_drop(
///     p: &mut OwnedPsiProvider,
///     next: OwnedPsiProvider,
///     app: &AuthorizedTerminalArtifact,
///     id: BoundaryMachineId,
/// ) {
///     let ops = p.get(app).unwrap();
///     let write = ops.member(id).unwrap();
///     drop(ops);
///     *p = next;
///     let _ = write.start(Default::default());
/// }
/// ```
///
/// Retiring the provider while a projected member from `get` is still live is
/// also rejected:
///
/// ```compile_fail,E0505
/// use psi_authorization::AuthorizedTerminalArtifact;
/// use semantic_vocabulary::BoundaryMachineId;
/// use terminal_runtime::embedding::OwnedPsiProvider;
///
/// fn retire_while_member_live(
///     p: OwnedPsiProvider,
///     app: &AuthorizedTerminalArtifact,
///     id: BoundaryMachineId,
/// ) {
///     let ops = p.get(app).unwrap();
///     let write = ops.member(id).unwrap();
///     let _ = p.retire();
///     let _ = write.start(Default::default());
/// }
/// ```
///
/// An outstanding invocation session started from a projected member borrows
/// the installation and blocks replacement until it finishes:
///
/// ```compile_fail,E0506
/// use psi_authorization::AuthorizedTerminalArtifact;
/// use semantic_vocabulary::BoundaryMachineId;
/// use terminal_runtime::embedding::OwnedPsiProvider;
///
/// fn swap_with_outstanding_session(
///     p: &mut OwnedPsiProvider,
///     next: OwnedPsiProvider,
///     app: &AuthorizedTerminalArtifact,
///     id: BoundaryMachineId,
/// ) {
///     let ops = p.get(app).unwrap();
///     let mut session = ops.member(id).unwrap().start(Default::default()).unwrap();
///     *p = next;
///     let _ = session.invoke(&mut terminal_work::WorkMeter::with_budget(10));
/// }
/// ```
pub struct PsiProviderRecord<'owner> {
    owner: &'owner OwnedPsiProvider,
}

impl<'owner> PsiProviderRecord<'owner> {
    pub const fn schema_declaration(&self) -> TerminalIdentityIndex {
        self.owner.schema_declaration
    }

    pub const fn schema_application(&self) -> TerminalIdentityIndex {
        self.owner.schema_application
    }

    pub fn provider_identity(&self) -> terminal_psi::TerminalPsiIdentity {
        self.owner.provider_identity()
    }

    pub fn len(&self) -> usize {
        self.owner.members.len()
    }

    pub fn is_empty(&self) -> bool {
        self.owner.members.is_empty()
    }

    pub fn member(&self, requirement: BoundaryMachineId) -> Option<PsiProviderMember<'owner>> {
        let members = &self.owner.members;
        let first = members.first()?;
        if requirement < first.receiving {
            return None;
        }
        if requirement == first.receiving {
            return Some(PsiProviderMember {
                owner: self.owner,
                member: first,
            });
        }
        let last_index = members.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = &members[last_index];
        if requirement > last.receiving {
            return None;
        }
        if requirement == last.receiving {
            return Some(PsiProviderMember {
                owner: self.owner,
                member: last,
            });
        }
        if last_index <= 1 {
            return None;
        }
        // Fast path: when boundary IDs are dense (or the target happens to sit
        // at `requirement - first`), index directly without binary search.
        let first_raw = first.receiving.get();
        let delta = (requirement.get() - first_raw) as usize;
        if last.receiving.get() - first_raw == last_index as u64
            || (delta < last_index && members[delta].receiving == requirement)
        {
            return Some(PsiProviderMember {
                owner: self.owner,
                member: &members[delta],
            });
        }
        let member_index = 1 + members[1..last_index]
            .binary_search_by_key(&requirement, |candidate| candidate.receiving)
            .ok()?;
        Some(PsiProviderMember {
            owner: self.owner,
            member: &members[member_index],
        })
    }

    pub fn members(
        &self,
    ) -> impl Iterator<Item = (BoundaryMachineId, PsiProviderMember<'owner>)> + '_ {
        self.owner.members.iter().map(|member| {
            (
                member.receiving,
                PsiProviderMember {
                    owner: self.owner,
                    member,
                },
            )
        })
    }
}

/// The member and any invocation started from it borrow the installed image.
///
/// Even a member returned by a helper prevents an earlier replacement:
/// ```compile_fail,E0506
/// use psi_authorization::AuthorizedTerminalArtifact;
/// use semantic_vocabulary::BoundaryMachineId;
/// use terminal_runtime::embedding::{OwnedPsiProvider, PsiProviderMember};
///
/// fn project<'a>(p: &'a OwnedPsiProvider, app: &AuthorizedTerminalArtifact, id: BoundaryMachineId)
///     -> PsiProviderMember<'a> { p.member(app, id).unwrap() }
///
/// fn swap_too_early(p: &mut OwnedPsiProvider, next: OwnedPsiProvider,
///                   app: &AuthorizedTerminalArtifact, id: BoundaryMachineId) {
///     let call = project(p, app, id);
///     *p = next;
///     let _ = call.start(Default::default());
/// }
/// ```
pub struct PsiProviderMember<'owner> {
    owner: &'owner OwnedPsiProvider,
    member: &'owner InstalledMember,
}

impl OwnedPsiProvider {
    pub fn load(
        receiver: &AuthorizedTerminalArtifact,
        declaration: TerminalIdentityIndex,
        application: TerminalIdentityIndex,
        image: AuthorizedTerminalArtifact,
        description: &[u8],
        environment: TerminalRuntimeSupplyRequest<'_>,
    ) -> Result<Self, String> {
        Self::load_with_exclusions(
            receiver,
            declaration,
            application,
            image,
            description,
            environment,
            &CanonicalBehaviorExclusionSet::default(),
        )
    }

    /// Independently verify `description` and `image` before accepting the
    /// supplier under `exclusions`. Every exported member must satisfy the
    /// exclusion envelope; dormant bodies in `image` need not.
    pub fn load_with_exclusions(
        receiver: &AuthorizedTerminalArtifact,
        declaration: TerminalIdentityIndex,
        application: TerminalIdentityIndex,
        image: AuthorizedTerminalArtifact,
        description: &[u8],
        environment: TerminalRuntimeSupplyRequest<'_>,
        exclusions: &CanonicalBehaviorExclusionSet,
    ) -> Result<Self, String> {
        if environment.entry.is_some() {
            return Err("the exported operation, not the caller, supplies the entry".into());
        }
        let checked = verify_component(
            description,
            &ComponentVerificationRequest {
                expected_subject: image.artifact().view().identity(),
                accepted_schemas: [COMPONENT_DESCRIPTION_SCHEMA].into(),
                accepted_assumptions: AcceptedComponentAssumptions::Exact(Default::default()),
            },
        )
        .and_then(|component| component.with_executable_artifact(image.shared_artifact()))
        .map_err(|reason| reason.to_string())?;
        let left = receiver.artifact().semantic_module();
        let expected = left.service_schema(declaration, application)?;
        let right = checked.module();
        let declaration_text = left
            .identities
            .text(declaration)
            .filter(|text| !text.is_empty());
        let application_text = left
            .identities
            .text(application)
            .filter(|text| !text.is_empty());
        let inspection = checked.inspect_component();
        let selected = declaration_text
            .zip(application_text)
            .and_then(|(declaration, application)| {
                inspection.unique_export(declaration, application)
            })
            .ok_or("image does not export the requested closed provider record")?;
        let export = &right.interfaces.provider_exports[selected.position()];
        let actual = right.service_schema(export.schema_declaration, export.schema_application)?;
        if actual.surface != expected.surface {
            return Err("exported and requested operation record contracts differ".into());
        }
        // Admit demands only for an actual export of the requested record.
        // This route does not install suppliers with unmet dependencies.
        if !(checked.imports().is_empty()
            && checked.obligations().is_empty()
            && checked.custody().is_empty()
            && checked.outgoing().is_empty())
        {
            return Err("provider needs import, authority, resource or custody admission".into());
        }
        let resolved_exclusions = if exclusions.is_empty() {
            None
        } else {
            Some(
                exclusions
                    .resolve_in_module(right, true)
                    .map_err(|diagnostics| {
                        diagnostics
                            .into_iter()
                            .map(|diagnostic| diagnostic.message)
                            .collect::<Vec<_>>()
                            .join("; ")
                    })?,
            )
        };
        let provider_identity_text = selected.provider();
        let provider_declaration_text = selected.provider_declaration();
        let program = TerminalProgram::retain_authorized(&image);
        let mut left_boundaries_by_identity: Vec<(
            &str,
            &terminal_psi::BoundaryMachineDeclaration,
        )> = left
            .interfaces
            .boundary_machines
            .iter()
            .filter_map(|boundary| {
                left.identities
                    .text(boundary.identity)
                    .filter(|text| !text.is_empty())
                    .map(|text| (text, boundary))
            })
            .collect();
        if !left_boundaries_by_identity.is_sorted_by_key(|&(identity_text, _)| identity_text) {
            left_boundaries_by_identity.sort_unstable_by_key(|&(identity_text, _)| identity_text);
        }
        let mut members = Vec::with_capacity(export.members.len());
        for member in &export.members {
            let boundary = right
                .boundary_machine(member.boundary)
                .ok_or("exported member has no boundary")?;
            let Some(boundary_identity_text) = right
                .identities
                .text(boundary.identity)
                .filter(|text| !text.is_empty())
            else {
                return Err("internal compiler error: receiver has no unique exported requirement for this export".into());
            };
            let bucket_start = match (
                left_boundaries_by_identity.first(),
                left_boundaries_by_identity.last(),
            ) {
                (Some(&(first, _)), Some(&(last, _)))
                    if boundary_identity_text >= first && boundary_identity_text <= last =>
                {
                    let last_index = left_boundaries_by_identity.len() - 1;
                    if boundary_identity_text == first {
                        0
                    } else if last_index <= 1 {
                        1
                    } else {
                        1 + left_boundaries_by_identity[1..last_index].partition_point(
                            |&(identity_text, _)| identity_text < boundary_identity_text,
                        )
                    }
                }
                _ => left_boundaries_by_identity.len(),
            };
            let mut receiving = left_boundaries_by_identity[bucket_start..]
                .iter()
                .take_while(|&&(identity_text, _)| identity_text == boundary_identity_text)
                .map(|&(_, candidate)| candidate)
                .filter(|candidate| {
                    candidate.owner.same_identity_as(
                        &left.identities,
                        &boundary.owner,
                        &right.identities,
                    )
                });
            let (Some(receiving), None) = (receiving.next(), receiving.next()) else {
                return Err("internal compiler error: receiver has no unique exported requirement for this export".into());
            };
            // Check the dependent callable contract between the two artifacts,
            // including loans and evidence, exactly as for a static component.
            let admitted = psi_provider_selections::admit_component_provider(
                receiver.artifact().view(),
                receiving.id,
                image.artifact().view(),
                &psi_provider_selections::ProviderInstallationSelection {
                    boundary: member.boundary,
                    provider_identity: provider_identity_text.into(),
                    provider_declaration: provider_declaration_text.into(),
                    candidate: member.machine,
                },
            )?;
            if let Some(resolved) = resolved_exclusions.as_ref() {
                let candidate = admitted.candidate();
                resolved
                    .validate_semantic_scope(
                        right,
                        candidate,
                        Some(&[candidate]),
                        &Default::default(),
                        "",
                    )
                    .map_err(|diagnostics| {
                        diagnostics
                            .into_iter()
                            .map(|diagnostic| diagnostic.message)
                            .collect::<Vec<_>>()
                            .join("; ")
                    })?;
            }
            let supplies = Self::install_entry(&program, &admitted, environment)?;
            members.push(InstalledMember {
                receiving: admitted.receiving_boundary(),
                supplies,
            });
        }
        if !members.is_sorted_by_key(|member| member.receiving) {
            members.sort_unstable_by_key(|member| member.receiving);
        }
        Ok(Self {
            receiver: receiver.artifact().view().identity(),
            schema_declaration: declaration,
            schema_application: application,
            program,
            members,
            exclusions: exclusions.clone(),
            staged_backings: Vec::new(),
        })
    }

    /// Stage host-owned provider backings alongside a candidate load. On
    /// failure, returns the refusal and every staged backing intact so the
    /// caller can retire or reuse them explicitly.
    pub fn load_staged(
        receiver: &AuthorizedTerminalArtifact,
        declaration: TerminalIdentityIndex,
        application: TerminalIdentityIndex,
        image: AuthorizedTerminalArtifact,
        description: &[u8],
        environment: TerminalRuntimeSupplyRequest<'_>,
        exclusions: &CanonicalBehaviorExclusionSet,
        staged_backings: Vec<TerminalProviderBacking>,
    ) -> Result<Self, (String, Vec<TerminalProviderBacking>)> {
        match Self::load_with_exclusions(
            receiver,
            declaration,
            application,
            image,
            description,
            environment,
            exclusions,
        ) {
            Ok(mut installed) => {
                installed.staged_backings = staged_backings;
                Ok(installed)
            }
            Err(reason) => Err((reason, staged_backings)),
        }
    }

    /// Load a replacement candidate under this accepted installation's
    /// exclusion envelope. Refusal leaves `self` intact.
    pub fn replace_from(
        &self,
        receiver: &AuthorizedTerminalArtifact,
        declaration: TerminalIdentityIndex,
        application: TerminalIdentityIndex,
        image: AuthorizedTerminalArtifact,
        description: &[u8],
        environment: TerminalRuntimeSupplyRequest<'_>,
    ) -> Result<Self, String> {
        if receiver.artifact().view().identity() != self.receiver {
            return Err("replacement receiver differs from the accepted installation".into());
        }
        if declaration != self.schema_declaration || application != self.schema_application {
            return Err("replacement requirement differs from the accepted provider record".into());
        }
        Self::load_with_exclusions(
            receiver,
            declaration,
            application,
            image,
            description,
            environment,
            &self.exclusions,
        )
    }

    /// Stage a replacement candidate with host-owned provider backings under
    /// this accepted installation's exclusion envelope. Refusal leaves `self`
    /// intact and returns every staged backing for explicit retirement.
    pub fn replace_staged(
        &self,
        receiver: &AuthorizedTerminalArtifact,
        declaration: TerminalIdentityIndex,
        application: TerminalIdentityIndex,
        image: AuthorizedTerminalArtifact,
        description: &[u8],
        environment: TerminalRuntimeSupplyRequest<'_>,
        staged_backings: Vec<TerminalProviderBacking>,
    ) -> Result<Self, (String, Vec<TerminalProviderBacking>)> {
        if receiver.artifact().view().identity() != self.receiver {
            return Err((
                "replacement receiver differs from the accepted installation".into(),
                staged_backings,
            ));
        }
        if declaration != self.schema_declaration || application != self.schema_application {
            return Err((
                "replacement requirement differs from the accepted provider record".into(),
                staged_backings,
            ));
        }
        Self::load_staged(
            receiver,
            declaration,
            application,
            image,
            description,
            environment,
            &self.exclusions,
            staged_backings,
        )
    }

    pub const fn exclusions(&self) -> &CanonicalBehaviorExclusionSet {
        &self.exclusions
    }

    pub fn provider_identity(&self) -> terminal_psi::TerminalPsiIdentity {
        self.program.terminal_psi()
    }

    pub const fn receiver_identity(&self) -> terminal_psi::TerminalPsiIdentity {
        self.receiver
    }

    pub fn staged_backings(&self) -> &[TerminalProviderBacking] {
        &self.staged_backings
    }

    /// Project the borrowed operation record (`@R`) bound at construction.
    /// Rejects a receiver artifact other than the one this installation was
    /// admitted against.
    pub fn get(
        &self,
        receiver: &AuthorizedTerminalArtifact,
    ) -> Result<PsiProviderRecord<'_>, String> {
        if receiver.artifact().view().identity() != self.receiver {
            return Err("receiver artifact does not match the installed provider".into());
        }
        Ok(PsiProviderRecord { owner: self })
    }

    /// Retire this installed provider once every borrowed record, projected
    /// member, and outstanding invocation session has ended, retiring any
    /// staged provider backings under their once-only retirement contract.
    pub fn retire(self) -> Result<OwnedPsiProviderRetirement, String> {
        let provider = self.program.terminal_psi();
        let receiver = self.receiver;
        let mut retired_backings = Vec::with_capacity(self.staged_backings.len());
        for backing in self.staged_backings {
            let bytes = backing
                .retire()
                .map_err(|error| format!("retire staged provider backing: {error:?}"))?;
            retired_backings.push(bytes);
        }
        Ok(OwnedPsiProviderRetirement {
            receiver,
            provider,
            retired_backings,
        })
    }

    fn install_entry(
        program: &TerminalProgram<'_>,
        admitted: &psi_provider_selections::AdmittedComponentProvider,
        environment: TerminalRuntimeSupplyRequest<'_>,
    ) -> Result<TerminalRuntimeSupplies, String> {
        if program.terminal_psi() != admitted.provider() {
            return Err("exported entry is not backed by this installed program".into());
        }
        let machine = admitted.candidate();
        let supplies = program
            .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                entry: Some(TargetMachineCallable::Machine(machine)),
                ..environment
            })
            .map_err(|error| format!("exported provider entry: {error:?}"))?;
        if program
            .entry_installed(&supplies)
            .map_err(|error| format!("installed provider entry: {error:?}"))?
            .machine
            != machine
        {
            return Err("provider installation selects a different machine".into());
        }
        let needs = program
            .execution_requirements(
                terminal_interpreter::TerminalExecutionRequirementsRequest::installed(&supplies),
            )
            .map_err(|error| format!("exported provider dependencies: {error:?}"))?;
        if !(needs.imports.is_empty()
            && needs.missing_providers.is_empty()
            && needs.external_completions.is_empty()
            && needs.scalar_applications.is_empty()
            && needs.scalar_entry_conditions.is_empty())
        {
            return Err("exported entry has unresolved execution requirements".into());
        }
        Ok(supplies)
    }

    pub fn member(
        &self,
        receiver: &AuthorizedTerminalArtifact,
        requirement: BoundaryMachineId,
    ) -> Option<PsiProviderMember<'_>> {
        self.get(receiver).ok()?.member(requirement)
    }
}

impl<'owner> PsiProviderMember<'owner> {
    pub fn start(
        &self,
        request: TerminalInstantiation<'_>,
    ) -> Result<TerminalInstance<'owner, 'owner>, String> {
        if request.installation.is_some() {
            return Err("a projected member retains its provider's installation".into());
        }
        // Reuse the installed code and its catalogs for every call; an
        // invocation still borrows this particular owner's installation.
        let program: &TerminalProgram<'owner> = &self.owner.program;
        program
            .instantiate(TerminalInstantiation {
                installation: Some(&self.member.supplies),
                ..request
            })
            .map_err(|error| format!("start exported provider member: {error:?}"))
    }
}
