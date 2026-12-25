// We package the canonical root plan, admitted component artifacts, and host
// provisions handed to a Terminal interpreter. `RuntimeComponent::admit` checks
// that each component's artifact, entry, target, calling application commitment,
// export slot, and same-stack demand all agree before publication;
// `SpilledRuntimeComponent` preserves that verified metadata when the portable
// Psi artifact is spilled to temporary storage and re-verifies identity on
// reload; and `validate_component_roster` runs an iterative three-color DFS
// over the root and transitive component host provisions to prove exact
// coverage, same-stack agreement, acyclicity, and zero unconsumed or duplicate
// component images.

// Native machine code and mutable compilation products stay with the publisher
// and native sponsor; this crate only hands the interpreter admitted portable
// artifacts, checked entries, and verified host/component records.

// The capability token lives in `issuer/src/lib.rs`, borrowed custody lives in
// `runtime_input.rs`, and host/plan provision admission lives in
// `runtime_provisions.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
#[path = "issuer/src/lib.rs"]
pub mod issuer;

use calling_conventions::BoundaryCallingApplication;
use native_stack_demand::StackDemand;
use semantic_vocabulary::MachineId;
use std::sync::Arc;
use terminal_psi::TerminalPsiIdentity;
mod runtime_input;
pub mod runtime_provisions;

pub use runtime_input::{AdmittedRuntimeInput, AdmittedRuntimeInputParts};
pub use runtime_provisions::TerminalRuntimeHostProvision;
use runtime_provisions::{
    NativeRuntimePlan, TerminalCallableRuntimeProvisions, TerminalRuntimeHostProvisions,
};

pub type RuntimeAdapterIdentity = Arc<calling_conventions::PublishedForeignAdapterIdentity>;
pub type RuntimeHostProvisions = TerminalRuntimeHostProvisions<RuntimeAdapterIdentity>;

/// The interpreter receives the admitted component's canonical artifact, its
/// checked entry and the corresponding host records. The image stays with its
/// publisher and the native sponsor.
#[derive(Debug, Clone)]
pub struct RuntimeComponent {
    artifact: Arc<terminal_codec::CanonicalTerminalArtifact>, // Admitted portable Psi artifact for this component.
    selection: psi_provider_selections::AdmittedComponentProvider, // Receiver/boundary/provider/candidate binding.
    application: BoundaryCallingApplication, // Complete ABI application whose commitment matches `locator`.
    runtime: TerminalCallableRuntimeProvisions<RuntimeAdapterIdentity>, // Verified host provisions for this component.
    authority: provider_admission::AdmittedNativeCallableAuthority, // Admitted authority matching `artifact` and `entry`.
    locator: target::NormalizedComponentLocator, // Normalized export-slot locator for the native image.
    plan: provider_stack_contribution::SameStackProviderPlanCommitment, // Exact provider plan digest for stack checks.
    stack_bytes: u64,     // Same-stack byte demand without compiler imports.
    stack_alignment: u32, // Power-of-two alignment required by `demand`.
    hosted_foreign_frames: Vec<[u8; 32]>, // Unbounded hosted frames inherited by every caller.
}

impl RuntimeComponent {
    pub fn admit(
        call: &target_bound_proposal::AdmittedNativeComponentCall<'_>,
        runtime: TerminalCallableRuntimeProvisions<RuntimeAdapterIdentity>,
        authority: provider_admission::AdmittedNativeCallableAuthority,
        demand: &StackDemand,
        image_contents: &[u8],
        export_slot: [u8; 32],
    ) -> Result<Self, &'static str> {
        let selection = call.selection();
        let application = call.application();
        let artifact = call.component().shared_artifact();
        let locator = target::NormalizedComponentLocator::for_image(
            runtime.target(),
            image_contents,
            export_slot,
        )?;
        let (stack_bytes, hosted_foreign_frames) = demand
            .same_stack_supply()
            .ok_or("component calls require a stack demand without compiler imports")?;
        let hosted_foreign_frames = hosted_foreign_frames.to_vec();
        let stack_alignment = demand.stack_alignment();
        if selection.provider() != runtime.identity()
            || selection.provider() != authority.subject()
            || !runtime.matches_artifact(artifact)
            || selection.candidate() != runtime.entry()
            || selection.candidate() != authority.entry()
            || runtime.target().native_target() != application.target
            || authority.review().target() != application.target
            || authority.review().terminal_artifact_identity()
                != *artifact.manifest().identity().as_bytes()
            || demand.psi() != selection.provider()
            || demand.entry() != selection.candidate()
            || demand.target() != application.target
            || !stack_alignment.is_power_of_two()
            || application.recomputed_commitment().ok() != Some(application.commitment)
            || *locator.slot_commitment()
                != target::component_export_slot(
                    selection.provider().vocabulary_marker.get(),
                    selection.provider().program_fingerprint.as_bytes(),
                    &application.commitment,
                )
        {
            return Err(
                "component publication product lost its admitted artifact, entry, target or complete ABI application",
            );
        }
        Ok(Self {
            artifact: Arc::clone(artifact),
            selection: selection.clone(),
            application: application.clone(),
            runtime,
            authority,
            locator,
            plan: provider_stack_contribution::SameStackProviderPlanCommitment::from_digest(
                *call.plan_digest().as_bytes(),
            ),
            stack_bytes,
            stack_alignment,
            hosted_foreign_frames,
        })
    }
    pub fn artifact(&self) -> &Arc<terminal_codec::CanonicalTerminalArtifact> {
        &self.artifact
    }
    pub fn selection(&self) -> &psi_provider_selections::AdmittedComponentProvider {
        &self.selection
    }
    pub fn locator(&self) -> &target::NormalizedComponentLocator {
        &self.locator
    }
    pub fn application(&self) -> &BoundaryCallingApplication {
        &self.application
    }

    pub fn runtime(&self) -> &TerminalCallableRuntimeProvisions<RuntimeAdapterIdentity> {
        &self.runtime
    }
    pub fn authority(&self) -> &provider_admission::AdmittedNativeCallableAuthority {
        &self.authority
    }
    pub const fn stack_bytes(&self) -> u64 {
        self.stack_bytes
    }

    pub const fn stack_alignment(&self) -> u32 {
        self.stack_alignment
    }
    /// Hosted bindings whose unbounded frames run above `stack_bytes`; every
    /// caller inherits them.
    pub fn hosted_foreign_frames(&self) -> &[[u8; 32]] {
        &self.hosted_foreign_frames
    }

    pub fn validate_same_stack(
        &self,
        contribution: &provider_stack_contribution::AdmittedSameStackContribution,
    ) -> Result<(), &'static str> {
        if contribution.provider_plan_commitment() != self.plan
            || contribution.bytes() != self.stack_bytes
            || contribution.alignment() != u64::from(self.stack_alignment)
            || contribution.hosted_foreign_frames() != self.hosted_foreign_frames.as_slice()
        {
            return Err(
                "component same-stack contribution differs from its actual image demand or exact provider plan",
            );
        }
        Ok(())
    }

    pub fn to_spilled(&self) -> SpilledRuntimeComponent {
        SpilledRuntimeComponent {
            expected_identity: self.artifact.manifest().identity(),
            expected_semantic: self.artifact.view().identity(),
            selection: self.selection.clone(),
            application: self.application.clone(),
            runtime: self.runtime.clone(),
            authority: self.authority.clone(),
            locator: self.locator.clone(),
            plan: self.plan,
            stack_bytes: self.stack_bytes,
            stack_alignment: self.stack_alignment,
            hosted_foreign_frames: self.hosted_foreign_frames.clone(),
        }
    }
}

/// Exact admitted component metadata retained while its portable Psi artifact is
/// spilled to temporary storage between compilation and execution.
#[derive(Debug, Clone)]
pub struct SpilledRuntimeComponent {
    expected_identity: terminal_codec::TerminalArtifactIdentity,
    expected_semantic: terminal_psi::TerminalPsiIdentity,
    selection: psi_provider_selections::AdmittedComponentProvider,
    application: BoundaryCallingApplication,
    runtime: TerminalCallableRuntimeProvisions<RuntimeAdapterIdentity>,
    authority: provider_admission::AdmittedNativeCallableAuthority,
    locator: target::NormalizedComponentLocator,
    plan: provider_stack_contribution::SameStackProviderPlanCommitment,
    stack_bytes: u64,
    stack_alignment: u32,
    hosted_foreign_frames: Vec<[u8; 32]>,
}

impl SpilledRuntimeComponent {
    pub const fn expected_identity(&self) -> terminal_codec::TerminalArtifactIdentity {
        self.expected_identity
    }

    pub fn reload(
        &self,
        authorized: &psi_authorization::AuthorizedTerminalArtifact,
    ) -> Result<RuntimeComponent, &'static str> {
        let artifact = authorized.shared_artifact();
        if authorized.identity() != self.expected_identity
            || artifact.view().identity() != self.expected_semantic
        {
            return Err("reloaded component artifact differs from its admitted identity");
        }
        Ok(RuntimeComponent {
            artifact: Arc::clone(artifact),
            selection: self.selection.clone(),
            application: self.application.clone(),
            runtime: self.runtime.clone(),
            authority: self.authority.clone(),
            locator: self.locator.clone(),
            plan: self.plan,
            stack_bytes: self.stack_bytes,
            stack_alignment: self.stack_alignment,
            hosted_foreign_frames: self.hosted_foreign_frames.clone(),
        })
    }
}

#[derive(Debug, Clone)]
pub struct RuntimeExecutionProvisions {
    plan: NativeRuntimePlan<RuntimeAdapterIdentity>, // Root program's admitted runtime plan and host provisions.
    components: Result<Vec<Arc<RuntimeComponent>>, &'static str>, // Roster validation result; deferred so callers inspect `plan` first.
}
impl RuntimeExecutionProvisions {
    pub fn from_plan(
        plan: NativeRuntimePlan<RuntimeAdapterIdentity>,
        components: Vec<Arc<RuntimeComponent>>,
    ) -> Self {
        let components = validate_component_roster(&plan, components.iter().map(AsRef::as_ref))
            .map(|()| components);
        Self { plan, components }
    }

    pub fn into_parts(
        self,
    ) -> (
        NativeRuntimePlan<RuntimeAdapterIdentity>,
        Result<Vec<Arc<RuntimeComponent>>, &'static str>,
    ) {
        (self.plan, self.components)
    }

    /// Every reachable published provider, including the ones selected by other providers.
    pub fn components(&self) -> Result<&[Arc<RuntimeComponent>], &'static str> {
        self.components.as_deref().map_err(|reason| *reason)
    }

    pub fn root_components(&self) -> Result<Vec<&RuntimeComponent>, &'static str> {
        self.selected_components(self.plan.identity(), self.plan.host())
    }

    pub fn component_dependencies(
        &self,
        component: &RuntimeComponent,
    ) -> Result<Vec<&RuntimeComponent>, &'static str> {
        let runtime = component.runtime();
        self.selected_components(runtime.identity(), runtime.host_provisions().host())
    }

    fn selected_components(
        &self,
        receiver: TerminalPsiIdentity,
        host: &[TerminalRuntimeHostProvision],
    ) -> Result<Vec<&RuntimeComponent>, &'static str> {
        let products = self.components()?;
        let refs: Vec<&RuntimeComponent> = products.iter().map(AsRef::as_ref).collect();
        let mut indices = Vec::new();
        let mut seen_marks = Vec::new();
        let mut seen_gen = 0u32;
        component_indices_into(
            receiver,
            host,
            &refs,
            None,
            &mut seen_marks,
            &mut seen_gen,
            &mut indices,
        )?;
        Ok(indices
            .into_iter()
            .map(|index| products[index].as_ref())
            .collect())
    }
    pub fn entry(&self) -> MachineId {
        self.plan.entry()
    }
    pub fn identity(&self) -> TerminalPsiIdentity {
        self.plan.identity()
    }
    pub fn matches_artifact(&self, artifact: &terminal_codec::CanonicalTerminalArtifact) -> bool {
        self.plan.matches_artifact(artifact)
    }
    pub fn target_slot(&self) -> target::ProgramEntrySlotDeclaration {
        self.plan.target_slot()
    }
    pub fn installation(&self) -> Option<&psi_provider_selections::AdmittedProviderSelections> {
        self.plan.installation()
    }
    pub fn scalar_applications(
        &self,
    ) -> Option<&psi_scalar_applications::AdmittedScalarApplications> {
        self.plan.scalar_applications()
    }
    pub fn host_provisions(&self) -> &RuntimeHostProvisions {
        self.plan.host_provisions()
    }
    pub fn host(&self) -> &[TerminalRuntimeHostProvision] {
        self.plan.host()
    }
    pub fn private_entry_ram(&self) -> &[psi_entry_memory::CheckedPrivateEntryRamRecipe] {
        self.plan.private_entry_ram()
    }
    pub fn borrowed_storage_layouts(&self) -> &[runtime_abi::NativeBorrowedStorageLayout] {
        self.plan.borrowed_storage_layouts()
    }
}

type ComponentLookupRow = (
    (semantic_vocabulary::BoundaryMachineId, MachineId, [u8; 32]),
    usize,
);

/// Check that each selected component names its actual receiving boundary,
/// application, published slot, provider and same-stack commitment.
pub fn validate_component_roster<'a, A>(
    plan: &NativeRuntimePlan<A>,
    components: impl Iterator<Item = &'a RuntimeComponent> + Clone,
) -> Result<(), &'static str> {
    const UNVISITED: u8 = 0;
    const ACTIVE: u8 = 1;
    const CHECKED: u8 = 2;

    let products: Vec<_> = components.collect();
    let component_index: Option<Vec<ComponentLookupRow>> = (products.len() > 8).then(|| {
        let mut rows: Vec<ComponentLookupRow> = products
            .iter()
            .enumerate()
            .map(|(index, component)| {
                (
                    (
                        component.selection().receiving_boundary(),
                        component.selection().candidate(),
                        component.application.commitment,
                    ),
                    index,
                )
            })
            .collect();
        if !rows.is_sorted_by_key(|row| row.0) {
            rows.sort_unstable_by_key(|row| row.0);
        }
        rows
    });
    let mut seen_marks = if products.len() > 8 {
        vec![0u32; products.len()]
    } else {
        Vec::new()
    };
    let mut seen_gen = 0u32;
    let mut children = Vec::new();
    component_indices_into(
        plan.identity(),
        plan.host(),
        &products,
        component_index.as_deref(),
        &mut seen_marks,
        &mut seen_gen,
        &mut children,
    )?;
    if products.is_empty() {
        return Ok(());
    }
    // Iterative three-color DFS: `(index, false)` enters a component and pushes
    // `(index, true)` before its children so we catch back-edges (`ACTIVE`) as
    // cycles and verify every supplied component is reachable (`!UNVISITED`).
    let mut pending: Vec<_> = children.iter().map(|&index| (index, false)).collect();
    let mut state = vec![UNVISITED; products.len()];
    while let Some((index, returning)) = pending.pop() {
        if returning {
            state[index] = CHECKED;
            continue;
        }
        if state[index] == CHECKED {
            continue;
        }
        if state[index] == ACTIVE {
            return Err("component runtime roster has a cyclic supplier dependency");
        }
        state[index] = ACTIVE;
        let runtime = products[index].runtime();
        component_indices_into(
            runtime.identity(),
            runtime.host_provisions().host(),
            &products,
            component_index.as_deref(),
            &mut seen_marks,
            &mut seen_gen,
            &mut children,
        )?;
        pending.push((index, true));
        pending.extend(children.iter().map(|&child| (child, false)));
    }
    if state.contains(&UNVISITED) {
        return Err("component runtime roster contains an unconsumed or duplicated image");
    }
    Ok(())
}

fn component_indices_into(
    receiver: TerminalPsiIdentity,
    host: &[TerminalRuntimeHostProvision],
    products: &[&RuntimeComponent],
    component_index: Option<&[ComponentLookupRow]>,
    seen_marks: &mut [u32],
    seen_gen: &mut u32,
    selected: &mut Vec<usize>,
) -> Result<(), &'static str> {
    selected.clear();
    if host.is_empty() {
        return Ok(());
    }
    // Generation-stamped `seen_marks` detects duplicate component calls per
    // receiver in O(1) without clearing the array on every DFS visit.
    let use_marks = !seen_marks.is_empty();
    let mark = if use_marks {
        *seen_gen = seen_gen.wrapping_add(1);
        if *seen_gen == 0 {
            seen_marks.fill(0);
            *seen_gen = 1;
        }
        *seen_gen
    } else {
        0
    };
    let receiver_identity = terminal_codec::TerminalExecutionIdentity::portable(receiver);
    for provision in host {
        let target_vocabulary::BoundarySettlementRealization::NormalizedForeignCall(binding) =
            &provision.realization
        else {
            continue;
        };
        let target_vocabulary::NormalizedForeignCallMechanism::Component {
            locator,
            provider,
            candidate,
            application_commitment,
            same_stack_contribution,
        } = &binding.mechanism
        else {
            continue;
        };
        let matches_component = |component: &RuntimeComponent| {
            component.selection().receiver() == &receiver_identity
                && component.selection().receiving_boundary() == provision.boundary
                && component.selection().provider() == *provider
                && component.selection().candidate() == *candidate
                && &component.locator == locator
                && component.application.commitment == *application_commitment
                && component.application.plan.plan() == &binding.boundary_entry_plan
        };
        let mut found: Option<(usize, &RuntimeComponent)> = None;
        if let Some(indexed) = component_index {
            let key = (provision.boundary, *candidate, *application_commitment);
            let start = indexed.partition_point(|row| row.0 < key);
            for &(row_key, product_index) in &indexed[start..] {
                if row_key != key {
                    break;
                }
                let component = products[product_index];
                if matches_component(component) {
                    if found.is_some() {
                        return Err(
                            "component runtime roster ambiguously duplicates an admitted independent native call",
                        );
                    }
                    found = Some((product_index, component));
                }
            }
        } else {
            for (product_index, &component) in products.iter().enumerate() {
                if matches_component(component) {
                    if found.is_some() {
                        return Err(
                            "component runtime roster ambiguously duplicates an admitted independent native call",
                        );
                    }
                    found = Some((product_index, component));
                }
            }
        }
        let (index, component) = found.ok_or(
            "component runtime roster does not exactly cover an admitted independent native call",
        )?;
        component.validate_same_stack(same_stack_contribution)?;
        if use_marks {
            if seen_marks[index] == mark {
                return Err("duplicate independent call in the receiving runtime provisions");
            }
            seen_marks[index] = mark;
        } else if selected.contains(&index) {
            return Err("duplicate independent call in the receiving runtime provisions");
        }
        selected.push(index);
    }
    Ok(())
}
