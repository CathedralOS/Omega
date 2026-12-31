// Build binding effects, test-group registrations, product queries, and
// provider readiness over ordinary Terminal imports.
//
// Source production supplies designated-operand custody beside the artifact. We
// share one `TerminalBuildBindingHost` across its prepare and commit import
// adapters within a single activation, never across builds. The interpreter owns
// each adapter while we retain the shared state behind `Mutex<BindingState>` and
// take the completed selections after the sole activation returns.
//
// Every binding selection is two-phase: preparation authenticates the original
// compiler-issued Build receiver (or its `tests` facet) and pushes the
// source-issued request into `state.pending`, returning its slot index as a
// private activation ticket. Commit validates and retires that exact slot
// (`state.pending[ticket] = None`), so tickets cannot be replayed or forged.
// Neither an arbitrary integer nor a matching debug name grants selection
// authority, and committed records remain inert until the product owner resolves
// and admits them.

use crate::build_execution::host::requests::build_facet;
use semantic_vocabulary::source_selections::CompositionMode;
use semantic_vocabulary::source_selections::ProductTarget;
use source_compiler::publication::{
    ProviderSelectionOption, TerminalBuildBindingCall, TerminalBuildBindingOperand,
    TerminalBuildBindingOperation, TerminalBuildBindings,
};
use source_compiler::representations::declaration_selection::{
    BuildOperation, BuildSelectionRequest, BuildServiceOperation, ExecutedBuildSelection,
    ExecutedProductSelection, NativeBindingFormation, ProductDeclarationRequest,
    ProductEntryBinding, ProviderReadinessRequest, RootBindingOperand, RootBindingSelection,
};
use std::sync::{Arc, Mutex, MutexGuard};
use terminal_interpreter::{
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalScalarValue, TerminalStructuralValue,
};

mod group_providers;
mod native_bindings;
mod product_queries;
mod test_fixtures;
mod test_groups;
pub use product_queries::{BuildProductDescription, BuildProductQuery};
use test_groups::GroupShape;

pub struct TerminalBuildBindingHost {
    reflected_services: Arc<crate::build_execution::host::requests::ReflectedServices>,
    artifact: terminal_codec::TerminalExecutionIdentity,
    calls: Arc<[TerminalBuildBindingCall]>,
    calls_by_site: Vec<(source_compiler::publication::BuildCallSite, usize)>, // Sorted by `BuildCallSite` for O(log N) lookup.
    operand_by_boundary: Vec<(semantic_vocabulary::BoundaryMachineId, usize)>, // First operand-bearing call per `BoundaryMachineId`.
    group_requests: Vec<source_compiler::publication::TerminalBuildRequestCall>,
    queries: Arc<[source_compiler::publication::TerminalBuildQueryCall]>,
    declarations_facet: Option<TerminalStructuralValue>,
    group_shape: Option<GroupShape>,
    tests_facet: Option<TerminalStructuralValue>, // The original Build's `tests` facet, when a test group is registered.
    account: Option<build_model::accounting::EvaluationInvocationAccount>,
    declarations: Arc<[Arc<ProductDeclarationRequest>]>,
    native_formations: Arc<[NativeBindingFormation]>,
    original: TerminalStructuralValue,
    state: Mutex<BindingState>, // Shared between prepare/commit adapters of one activation.
}

enum ActivationSelection {
    Final(ExecutedBuildSelection),
    TestGroup(test_groups::RegisteredTestGroup),
}

#[derive(Default)]
struct BindingState {
    pending: Vec<Option<source_compiler::publication::TerminalBuildSelectionRequest>>, // Ticket slots; `Some` while prepared, set to `None` when committed.
    executed: Vec<ActivationSelection>,
    native_storage: Vec<build_model::accounting::EvaluationStorageLease>,
    awaiting_provider: Option<usize>, // Ticket index parked in `poll_effect_readiness` awaiting provider install.
    installed_providers: Vec<InstalledBuildProvider>,
    query: Option<product_queries::PendingQuery>, // At most one suspended `Build.declarations` query at a time.
    descriptions: Vec<product_queries::IssuedDescription>, // Indexed by `descending_host_marker_position(opaque_identity)`.
}

struct InstalledBuildProvider {
    request: BuildProviderRequest,
    provider: source_compiler::publication::ProducedBuildProvider,
}

pub type BuildProviderRequest =
    ProviderReadinessRequest<source_compiler::publication::TerminalBuildProviderRequirement>;

impl BindingState {
    fn provider_is_installed(&self, request: &BuildProviderRequest) -> bool {
        self.installed_providers
            .iter()
            .any(|installed| installed.request == *request)
    }

    fn awaiting_provider(&self) -> Result<Option<&BuildProviderRequest>, String> {
        let Some(ticket) = self.awaiting_provider else {
            return Ok(None);
        };
        match self.pending.get(ticket).and_then(Option::as_ref) {
            Some(BuildSelectionRequest::ProviderReadiness(request)) => Ok(Some(request)),
            _ => Err("Build provider pause lost its exact activation ticket".into()),
        }
    }
}

const LOCK_POISONED: &str = "Build binding activation lock was poisoned";

fn lock_state(state: &Mutex<BindingState>) -> Result<MutexGuard<'_, BindingState>, &'static str> {
    state.lock().map_err(|_| LOCK_POISONED)
}

impl BindingState {
    fn take_executed(
        &mut self,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<Vec<ExecutedBuildSelection>, String> {
        if self.pending.iter().any(Option::is_some) || self.query.is_some() {
            return Err("Build binding activation ended with an uncommitted request".to_owned());
        }
        self.executed
            .drain(..)
            .map(|selection| match selection {
                ActivationSelection::Final(selection) => Ok(selection),
                ActivationSelection::TestGroup(group) => group.finish(account),
            })
            .collect()
    }
}

impl TerminalBuildBindingHost {
    pub(crate) fn new(
        artifact: terminal_codec::TerminalExecutionView<'_>,
        bindings: &TerminalBuildBindings,
        requests: &source_compiler::publication::TerminalBuildRequests,
        original: TerminalStructuralValue,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
        reflected_services: Arc<crate::build_execution::host::requests::ReflectedServices>,
    ) -> Result<Arc<Self>, String> {
        let calls = bindings
            .calls_for(artifact)
            .ok_or_else(|| "Build bindings belong to another Terminal artifact".to_owned())?;
        let declarations = bindings.declarations_for(artifact).ok_or_else(|| {
            "Build declaration formation belongs to another Terminal artifact".to_owned()
        })?;
        let queries = bindings
            .queries_for(artifact)
            .ok_or("Build queries belong to another Terminal artifact")?;
        let declarations_facet = if queries.is_empty() {
            None
        } else {
            Some(build_facet(artifact, &original, "declarations")?)
        };
        let mut register_group_call = None;
        let mut has_prepare_tests = false;
        for call in calls.iter() {
            if register_group_call.is_none()
                && call.action == TerminalBuildBindingOperation::RegisterTestGroup
            {
                register_group_call = Some(call);
            } else if call.action == TerminalBuildBindingOperation::PrepareTests {
                has_prepare_tests = true;
            }
            if register_group_call.is_some() && has_prepare_tests {
                break;
            }
        }
        let group_shape = register_group_call
            .map(|call| {
                GroupShape::from_boundary(artifact.module(), call)
                    .ok_or("Build group registration must lend its disabled setting")
            })
            .transpose()?;
        let tests_facet = has_prepare_tests
            .then(|| build_facet(artifact, &original, "tests"))
            .transpose()?;
        let mut calls_by_site: Vec<(source_compiler::publication::BuildCallSite, usize)> = calls
            .iter()
            .enumerate()
            .map(|(call_index, call)| (call.site, call_index))
            .collect();
        if !calls_by_site.is_sorted_by_key(|(site, _)| *site) {
            calls_by_site.sort_by_key(|(site, _)| *site);
        }
        let mut operand_by_boundary: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> = calls
            .iter()
            .enumerate()
            .filter_map(|(call_index, call)| {
                call.operand
                    .is_some()
                    .then_some((call.site.boundary, call_index))
            })
            .collect();
        if !operand_by_boundary.is_sorted_by_key(|(boundary, _)| *boundary) {
            operand_by_boundary.sort_by_key(|(boundary, _)| *boundary);
        }
        operand_by_boundary.dedup_by_key(|(boundary, _)| *boundary);
        Ok(Arc::new(Self {
            reflected_services,
            artifact: artifact.custody_identity(),
            calls: Arc::clone(calls),
            calls_by_site,
            operand_by_boundary,
            queries: Arc::clone(queries),
            group_requests: requests
                .calls_for(artifact)
                .ok_or("Build requests belong to another Terminal artifact")?
                .iter()
                .filter(|call| call.action.configures_test_group())
                .cloned()
                .collect(),
            declarations_facet,
            tests_facet,
            group_shape,
            account: account.cloned(),
            declarations: Arc::clone(declarations),
            native_formations: bindings
                .native_formations_for(artifact)
                .cloned()
                .ok_or("native formation belongs to another Terminal artifact")?,
            original,
            state: Mutex::new(BindingState::default()),
        }))
    }

    pub(crate) fn native_formations(&self) -> Vec<NativeBindingFormation> {
        let native_formation_count = self.native_formations.len();
        let mut formations = Vec::with_capacity(native_formation_count);
        if native_formation_count <= 16 {
            for formation in self.native_formations.iter() {
                if !formations.contains(formation) {
                    formations.push(formation.clone());
                }
            }
            return formations;
        }
        let mut heads: arena::FlatFnvMap<(u64, u64), u32> =
            arena::FlatFnvMap::with_capacity(native_formation_count);
        let mut next_in_bucket: Vec<u32> = Vec::with_capacity(native_formation_count);
        for formation in self.native_formations.iter() {
            let key = (
                ((formation.author.source_id.0 as u64) << 32)
                    ^ (formation.author.span.start as u64),
                ((formation.request.source_span.source_id.0 as u64) << 32)
                    ^ (formation.request.source_span.span.start as u64),
            );
            let mut cursor = heads.get(key).copied();
            let mut duplicate = false;
            while let Some(existing) = cursor {
                if &formations[existing as usize] == formation {
                    duplicate = true;
                    break;
                }
                let next = next_in_bucket[existing as usize];
                cursor = (next != u32::MAX).then_some(next);
            }
            if !duplicate {
                let index = formations.len() as u32;
                let prev_head = heads.get(key).copied().unwrap_or(u32::MAX);
                next_in_bucket.push(prev_head);
                heads.insert(key, index);
                formations.push(formation.clone());
            }
        }
        formations
    }

    pub(crate) fn declared(&self) -> Vec<Arc<ProductDeclarationRequest>> {
        let declaration_count = self.declarations.len();
        let mut declarations = Vec::with_capacity(declaration_count);
        if declaration_count <= 16 {
            for declaration in self.declarations.iter() {
                if !declarations.contains(declaration) {
                    declarations.push(Arc::clone(declaration));
                }
            }
            return declarations;
        }
        let mut heads: arena::FlatFnvMap<(u64, u64), u32> =
            arena::FlatFnvMap::with_capacity(declaration_count);
        let mut next_in_bucket: Vec<u32> = Vec::with_capacity(declaration_count);
        for declaration in self.declarations.iter() {
            let key = (
                ((declaration.source_span.source_id.0 as u64) << 32)
                    ^ (declaration.source_span.span.start as u64),
                ((declaration.source_span.span.end as u64) << 8) | (declaration.operation as u64),
            );
            let mut cursor = heads.get(key).copied();
            let mut duplicate = false;
            while let Some(existing) = cursor {
                if declarations[existing as usize] == *declaration {
                    duplicate = true;
                    break;
                }
                let next = next_in_bucket[existing as usize];
                cursor = (next != u32::MAX).then_some(next);
            }
            if !duplicate {
                let index = declarations.len() as u32;
                let prev_head = heads.get(key).copied().unwrap_or(u32::MAX);
                next_in_bucket.push(prev_head);
                heads.insert(key, index);
                declarations.push(Arc::clone(declaration));
            }
        }
        declarations
    }

    pub(crate) fn awaiting_provider(&self) -> Result<Option<BuildProviderRequest>, String> {
        let state = lock_state(&self.state)?;
        Ok(state.awaiting_provider()?.cloned())
    }

    pub(crate) fn has_installed_backing(
        &self,
        provider: &source_compiler::publication::ProducedBuildProvider,
    ) -> Result<bool, String> {
        let state = lock_state(&self.state)?;
        let request = state
            .awaiting_provider()?
            .ok_or("Build has no provider readiness pause")?;
        let Some(installed) = state.installed_providers.iter().find(|installed| {
            // Open requirements may share an empty schema coordinate. Their checked
            // boundary sets still distinguish the services in this invocation.
            installed.request.requirement == request.requirement
        }) else {
            return Ok(false);
        };
        if installed.provider.declaration() != provider.declaration()
            || installed.provider.package() != provider.package()
        {
            return Err("Build requirement already has a different exact provider backing".into());
        }
        Ok(true)
    }

    pub(crate) fn provider_installed(
        &self,
        provider: &source_compiler::publication::ProducedBuildProvider,
    ) -> Result<(), String> {
        let mut state = lock_state(&self.state)?;
        let request = state
            .awaiting_provider()?
            .ok_or("Build has no provider readiness pause")?
            .clone();
        state.installed_providers.push(InstalledBuildProvider {
            request,
            provider: provider.clone(),
        });
        state.awaiting_provider = None;
        Ok(())
    }

    pub fn adapter(
        self: &Arc<Self>,
        signature: TerminalImportSignature,
    ) -> TerminalBuildBindingAdapter {
        TerminalBuildBindingAdapter {
            host: Arc::clone(self),
            signature,
            presented_group: None,
        }
    }

    pub(crate) fn take_executed(&self) -> Result<Vec<ExecutedBuildSelection>, String> {
        lock_state(&self.state)?.take_executed(self.account.as_ref())
    }

    pub(super) fn call_at_site(
        &self,
        site: source_compiler::publication::BuildCallSite,
    ) -> Option<&TerminalBuildBindingCall> {
        let start = self
            .calls_by_site
            .partition_point(|(candidate, _)| *candidate < site);
        self.calls_by_site
            .get(start)
            .filter(|(candidate, _)| *candidate == site)
            .map(|&(_, call_index)| &self.calls[call_index])
    }

    pub(super) fn call_at(&self, effect: &TerminalEffect) -> Option<&TerminalBuildBindingCall> {
        let site = crate::build_execution::host::effect_call_site(effect)?;
        self.call_at_site(site)
    }

    pub(super) fn has_call_at_site(
        &self,
        site: source_compiler::publication::BuildCallSite,
        predicate: impl Fn(&TerminalBuildBindingCall) -> bool,
    ) -> bool {
        let start = self
            .calls_by_site
            .partition_point(|(candidate, _)| *candidate < site);
        self.calls_by_site[start..]
            .iter()
            .take_while(|(candidate, _)| *candidate == site)
            .any(|&(_, call_index)| predicate(&self.calls[call_index]))
    }

    pub(super) fn find_call_at(
        &self,
        effect: &TerminalEffect,
        predicate: impl Fn(&TerminalBuildBindingCall) -> bool,
    ) -> Option<&TerminalBuildBindingCall> {
        let site = crate::build_execution::host::effect_call_site(effect)?;
        let start = self
            .calls_by_site
            .partition_point(|(candidate, _)| *candidate < site);
        self.calls_by_site[start..]
            .iter()
            .take_while(|(candidate, _)| *candidate == site)
            .map(|&(_, call_index)| &self.calls[call_index])
            .find(|call| predicate(call))
    }

    fn operand_for_boundary(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&TerminalBuildBindingOperand> {
        self.operand_by_boundary
            .binary_search_by_key(&boundary, |(candidate, _)| *candidate)
            .ok()
            .and_then(|position| {
                self.calls[self.operand_by_boundary[position].1]
                    .operand
                    .as_ref()
            })
    }
}

pub struct TerminalBuildBindingAdapter {
    /// The original storage loan authenticated for the current host call.
    presented_group: Option<(terminal_interpreter::TerminalOriginalStorageRoot, usize)>,
    host: Arc<TerminalBuildBindingHost>,
    signature: TerminalImportSignature,
}

impl TerminalImportAdapter for TerminalBuildBindingAdapter {
    fn serves_build_transfer(
        &self,
        program: &terminal_codec::TerminalExecutionIdentity,
        transfer: &terminal_codec::BuildTransfer,
    ) -> bool {
        self.host.artifact == *program
            && matches!(transfer, terminal_codec::BuildTransfer::Wait(_))
            && self.host.has_call_at_site(transfer.site(), |call| {
                call.action == TerminalBuildBindingOperation::AwaitProvider
            })
    }

    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }
}

impl TerminalEffectHandler for TerminalBuildBindingAdapter {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _arguments: &[terminal_interpreter::TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        let operand = self.host.operand_for_boundary(boundary);
        let group_request = self
            .host
            .group_requests
            .iter()
            .any(|call| call.site.boundary == boundary);
        terminal_interpreter::TerminalCallStorageRequirements {
            original: group_request
                || matches!(operand, Some(TerminalBuildBindingOperand::TestGroup { .. })),
            arguments: if operand.is_some() || group_request {
                &[0]
            } else {
                &[]
            },
        }
    }

    fn prepare_original_storage(
        &mut self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        requests: &[terminal_interpreter::TerminalOriginalStorageRequest],
    ) -> Result<terminal_interpreter::TerminalOriginalScalarBackings, TerminalEffectRejection> {
        self.presented_group = None;
        let (group, root, backings) = self.host.original_test_group(boundary, requests)?;
        self.presented_group = Some((root, group));
        Ok(backings)
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage_buffers) = memory.into_buffers()?;
        crate::build_execution::host::require_effect_owner(effect, &self.host.artifact)?;
        if let Some(action) = self
            .host
            .group_requests
            .iter()
            .find(|request| crate::build_execution::host::is_call_at(effect, request.site))
            .map(|request| request.action)
        {
            if !byte_buffers.is_empty() {
                return Err(TerminalEffectRejection::new(
                    "group configuration has an unexpected mutable byte view",
                ));
            }
            let group = self.take_presented_group(storage_buffers)?;
            use source_compiler::publication::TerminalBuildRequestOperation as Action;
            return match action {
                Action::ConfigureTestFixture => self.configure_test_fixture(group, effect),
                Action::ConfigureTestTag => self.configure_test_tag(group, effect),
                Action::ConfigureTestEngine => self.configure_test_engine(group, effect),
                Action::SendDatagram
                | Action::ReceiveDatagram
                | Action::LaunchProgram
                | Action::ArtifactOnly
                | Action::InheritNetwork
                | Action::DelegateProgram
                | Action::RemapDirectory
                | Action::PathDependency
                | Action::BundledDependency
                | Action::GitDependency
                | Action::InputBinding
                | Action::AddBinding
                | Action::ExtendReach
                | Action::ExtendWorkspace
                | Action::CopyBytes
                | Action::PrepareDependency
                | Action::ValidateDependency
                | Action::ValidateBinding
                | Action::LogLine
                | Action::SandboxWrite => Err(TerminalEffectRejection::new(
                    "unknown group configuration request",
                )),
            };
        }
        let operand = self
            .host
            .call_at(effect)
            .and_then(|call| call.operand.as_ref());
        if let Some(operand) = operand {
            if !byte_buffers.is_empty() {
                return Err(TerminalEffectRejection::new(
                    "Build selection has unexpected mutable byte buffers",
                ));
            }
            match operand {
                TerminalBuildBindingOperand::TestGroup { .. } => {
                    let group = self.take_presented_group(storage_buffers)?;
                    return self.commit_binding(effect, None, Some(group));
                }
                TerminalBuildBindingOperand::NativeLocator(_) => {
                    return self.commit_native(effect, storage_buffers);
                }
                TerminalBuildBindingOperand::ProviderOption {
                    structural_type,
                    cases,
                } => {
                    use terminal_interpreter::TerminalStorageContents;
                    let refuse = TerminalEffectRejection::new;
                    let TerminalEffect::BoundaryCall {
                        structural_arguments,
                        ..
                    } = effect
                    else {
                        return Err(refuse("provider selection requires a boundary call"));
                    };
                    let [value] = owned_binding_value(
                        structural_arguments,
                        storage_buffers,
                        *structural_type,
                    )?
                    else {
                        return Err(refuse("provider selection needs a nullary option case"));
                    };
                    let TerminalStorageContents::Case(id) = value.contents else {
                        return Err(refuse("provider selection has no active option case"));
                    };
                    let choice = cases
                        .iter()
                        .find(|(case, _)| *case == id && value.path.is_empty())
                        .map(|(_, choice)| *choice)
                        .ok_or_else(|| refuse("provider selection has an unknown option case"))?;
                    return self.commit_binding(effect, Some(choice), None);
                }
            }
        }
        if !storage_buffers.is_empty() || !byte_buffers.is_empty() {
            return Err(TerminalEffectRejection::new(
                "Build selection has unexpected storage operands",
            ));
        }
        self.commit_binding(effect, None, None)
    }

    fn poll_host_computation(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<bool, TerminalEffectRejection> {
        crate::build_execution::host::require_effect_owner(effect, &self.host.artifact)?;
        let TerminalEffect::BoundaryCall { .. } = effect else {
            return Err(TerminalEffectRejection::new("not a Build binding effect"));
        };
        let Some(query) = self
            .host
            .queries
            .iter()
            .find(|query| crate::build_execution::host::is_call_at(effect, query.site))
        else {
            return Ok(true);
        };
        self.host.poll_query(query, effect)
    }

    fn poll_effect_readiness(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<bool, TerminalEffectRejection> {
        crate::build_execution::host::require_effect_owner(effect, &self.host.artifact)?;
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        } = effect
        else {
            return Err(refuse("not a Build binding effect"));
        };
        if (!self.host.queries.is_empty() || !self.host.group_requests.is_empty())
            && self
                .host
                .queries
                .iter()
                .map(|query| query.site)
                .chain(self.host.group_requests.iter().map(|request| request.site))
                .any(|site| crate::build_execution::host::is_call_at(effect, site))
        {
            return Ok(true);
        }
        let call = self
            .host
            .call_at(effect)
            .ok_or_else(|| refuse("Build binding call has no source-issued designated operands"))?;
        if call.action != TerminalBuildBindingOperation::AwaitProvider {
            return Ok(true);
        }
        let BuildSelectionRequest::ProviderReadiness(request) = &call.request else {
            return Err(refuse(
                "Build provider readiness disagrees with its source-issued request",
            ));
        };
        let mut state = lock_state(&self.host.state).map_err(refuse)?;
        let (ticket, values) =
            activation_ticket(arguments, structural_arguments, &state, &call.request)?;
        if !values.is_empty() {
            return Err(refuse(
                "Build provider readiness has unexpected value operands",
            ));
        }
        if state.provider_is_installed(request) {
            return Ok(true);
        }
        if state
            .awaiting_provider
            .is_some_and(|pending| pending != ticket)
        {
            return Err(refuse(
                "Build activation already awaits another provider request",
            ));
        }
        state.awaiting_provider = Some(ticket);
        Ok(false)
    }
}

fn targeted_provider_composition_mode(
    tail: &[TerminalScalarValue],
    provider_option: Option<ProviderSelectionOption>,
    group: Option<usize>,
) -> Result<CompositionMode, TerminalEffectRejection> {
    match (tail, provider_option, group) {
        ([], Some(ProviderSelectionOption::Mode(mode)), None) => Ok(mode),
        // Two-argument select_provider(builder, target) lowers to a false sentinel.
        ([], None, Some(_))
        | (
            [
                TerminalScalarValue::UnsizedBoolean(false)
                | TerminalScalarValue::BooleanBits(false, _),
            ],
            None,
            None,
        ) => Ok(CompositionMode::Fused),
        _ => Err(TerminalEffectRejection::new(
            "targeted provider selection requires a composition mode or an issued test group",
        )),
    }
}

#[test]
fn targeted_provider_rejects_true_and_requires_an_explicit_independent_mode() {
    let boolean =
        |value| TerminalScalarValue::BooleanBits(value, semantic_vocabulary::BooleanWidth::BYTE);
    assert!(matches!(
        targeted_provider_composition_mode(&[boolean(false)], None, None),
        Ok(CompositionMode::Fused)
    ));
    assert!(targeted_provider_composition_mode(&[boolean(true)], None, None).is_err());
    assert!(matches!(
        targeted_provider_composition_mode(
            &[],
            Some(ProviderSelectionOption::Mode(CompositionMode::Independent)),
            None
        ),
        Ok(CompositionMode::Independent)
    ));
}

impl TerminalBuildBindingAdapter {
    fn commit_binding(
        &self,
        effect: &TerminalEffect,
        provider_option: Option<ProviderSelectionOption>,
        group: Option<usize>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        crate::build_execution::host::require_effect_owner(effect, &self.host.artifact)?;
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        } = effect
        else {
            return Err(refuse("not a Build binding effect"));
        };
        if let Some(query) = self
            .host
            .queries
            .iter()
            .find(|query| crate::build_execution::host::is_call_at(effect, query.site))
        {
            return self.host.complete_query(query, effect);
        }
        let call = self
            .host
            .call_at(effect)
            .ok_or_else(|| refuse("Build binding call has no source-issued designated operands"))?;
        let mut state = lock_state(&self.host.state).map_err(refuse)?;
        // Every selection is prepared on the original Build receiver; a test
        // group on that same Build's `tests` facet, never a copied value.
        let prepared_receiver = match call.action {
            TerminalBuildBindingOperation::Prepare => Some(&self.host.original),
            TerminalBuildBindingOperation::PrepareTests => self.host.tests_facet.as_ref(),
            TerminalBuildBindingOperation::AwaitProvider
            | TerminalBuildBindingOperation::DescribeService
            | TerminalBuildBindingOperation::EnableUnsafe
            | TerminalBuildBindingOperation::Bind
            | TerminalBuildBindingOperation::BindNative
            | TerminalBuildBindingOperation::ExportNative
            | TerminalBuildBindingOperation::Select
            | TerminalBuildBindingOperation::SelectProvider
            | TerminalBuildBindingOperation::SelectProviderOption
            | TerminalBuildBindingOperation::RegisterTestGroup
            | TerminalBuildBindingOperation::Exclude => None,
        };
        if matches!(
            call.action,
            TerminalBuildBindingOperation::Prepare | TerminalBuildBindingOperation::PrepareTests
        ) {
            if !arguments.is_empty()
                || prepared_receiver.is_none_or(|receiver| {
                    structural_arguments.as_slice() != std::slice::from_ref(receiver)
                })
            {
                return Err(refuse(
                    "root binding requires the original compiler-issued Build receiver",
                ));
            }
            let ticket = u64::try_from(state.pending.len())
                .map_err(|_| refuse("Build binding ticket storage is exhausted"))?;
            state
                .pending
                .try_reserve(1)
                .map_err(|_| refuse("cannot retain Build binding request"))?;
            state.pending.push(Some(call.request.clone()));
            return Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).map_err(|error| {
                    TerminalEffectRejection::new(format!(
                        "invalid Build ticket scalar type: {error:?}"
                    ))
                })?,
                value: IntegerValue::Unsigned(u128::from(ticket)),
            }));
        }

        let description = match &call.request {
            BuildSelectionRequest::Entry(binding)
                if binding.implementation == RootBindingOperand::Description =>
            {
                let [value] = structural_arguments.as_slice() else {
                    return Err(refuse("delegated root binding requires one description"));
                };
                Some(state.entry_description(value)?)
            }
            BuildSelectionRequest::ProviderReadiness(_)
            | BuildSelectionRequest::Service { .. }
            | BuildSelectionRequest::Entry(_)
            | BuildSelectionRequest::Declaration(_)
            | BuildSelectionRequest::Exclusion(_) => None,
        };
        let structural_operands =
            if description.is_some() || provider_option.is_some() || group.is_some() {
                &[][..]
            } else {
                structural_arguments.as_slice()
            };
        let (ticket, values) =
            activation_ticket(arguments, structural_operands, &state, &call.request)?;
        if call.action == TerminalBuildBindingOperation::RegisterTestGroup && values.is_empty() {
            let result = self.host.register_test_group(&mut state, call)?;
            state.pending[ticket] = None;
            return Ok(result);
        }
        if let (
            BuildSelectionRequest::Service {
                requirement,
                operation: BuildServiceOperation::Describe,
                ..
            },
            TerminalBuildBindingOperation::DescribeService,
            [],
        ) = (&call.request, call.action, values)
        {
            let TerminalEffect::BoundaryCall {
                result: terminal_psi::BoundaryMachineResult::Structural(result),
                ..
            } = effect
            else {
                return Err(refuse("service reflection requires its opaque result"));
            };
            let marker = self.host.reflected_services.issue(
                requirement.application,
                result.structural_type,
                self.host.account.as_ref(),
            )?;
            state.pending[ticket] = None;
            return Ok(TerminalEffectResult::Structural(marker));
        }
        if let (
            BuildSelectionRequest::Declaration(request),
            TerminalBuildBindingOperation::DescribeService,
            [],
        ) = (&call.request, call.action, values)
            && request.operation == BuildOperation::ServiceDescription
        {
            // The Build was not supplied the service's file: its reference
            // stays unresolved until the product's dependencies are admitted.
            let TerminalEffect::BoundaryCall {
                result: terminal_psi::BoundaryMachineResult::Structural(result),
                ..
            } = effect
            else {
                return Err(refuse("service reflection requires its opaque result"));
            };
            let [operand] = request.operands.as_ref() else {
                return Err(refuse(
                    "service reflection requires one declaration operand",
                ));
            };
            let marker = self.host.reflected_services.issue_deferred(
                &operand.path,
                result.structural_type,
                self.host.account.as_ref(),
            )?;
            state.pending[ticket] = None;
            return Ok(TerminalEffectResult::Structural(marker));
        }
        if let (
            BuildSelectionRequest::ProviderReadiness(request),
            TerminalBuildBindingOperation::AwaitProvider,
            [],
        ) = (&call.request, call.action, values)
        {
            if !state.provider_is_installed(request) {
                return Err(refuse(
                    "Build provider readiness requires completed component installation",
                ));
            }
            state.pending[ticket] = None;
            return Ok(TerminalEffectResult::Unit);
        }
        let selection = match (&call.request, call.action, values) {
            (
                BuildSelectionRequest::Service {
                    operation: BuildServiceOperation::EnableUnsafe(atom),
                    ..
                },
                TerminalBuildBindingOperation::EnableUnsafe,
                [],
            ) => ExecutedBuildSelection::EnableUnsafe(*atom),
            (BuildSelectionRequest::Entry(binding), TerminalBuildBindingOperation::Bind, []) => {
                let implementation = match (&binding.implementation, description) {
                    (RootBindingOperand::AuthoredPath(path), None) => {
                        RootBindingSelection::AuthoredPath(path.clone())
                    }
                    (RootBindingOperand::Description, Some(description)) => {
                        RootBindingSelection::Described(description)
                    }
                    _ => {
                        return Err(refuse(
                            "root binding operand is not a compiler-issued product entry description",
                        ));
                    }
                };
                ExecutedBuildSelection::Entry(ProductEntryBinding {
                    source_span: binding.source_span,
                    slot: binding.slot.clone(),
                    implementation,
                })
            }
            (BuildSelectionRequest::Declaration(request), action, values) => {
                use TerminalBuildBindingOperation as Action;
                let (target, composition) = match (request.operation, action, values) {
                    (BuildOperation::ProviderSelection, Action::Select, []) => {
                        (None, Some(CompositionMode::Fused))
                    }
                    (BuildOperation::ProviderSelection, Action::SelectProviderOption, []) => {
                        match provider_option
                            .ok_or_else(|| refuse("provider selection has no evaluated option"))?
                        {
                            ProviderSelectionOption::Target(target) => {
                                (Some(target), Some(CompositionMode::Fused))
                            }
                            ProviderSelectionOption::Mode(mode) => (None, Some(mode)),
                        }
                    }
                    (
                        BuildOperation::ProviderSelection,
                        Action::SelectProvider,
                        [
                            TerminalScalarValue::Integer {
                                value: IntegerValue::Unsigned(code),
                                ..
                            },
                            tail @ ..,
                        ],
                    ) => {
                        let target = u64::try_from(*code)
                            .ok()
                            .and_then(ProductTarget::from_code)
                            .ok_or_else(|| {
                                refuse("Product selection names an unknown catalog target")
                            })?;
                        let mode =
                            targeted_provider_composition_mode(tail, provider_option, group)?;
                        (Some(target), Some(mode))
                    }
                    (
                        BuildOperation::ProviderExport
                        | BuildOperation::RepresentationSelection
                        | BuildOperation::ServiceExclusion
                        | BuildOperation::ServiceAudit
                        | BuildOperation::BoundaryAcceptance
                        | BuildOperation::WireCompatibilityRequest
                        | BuildOperation::MathematicsExport,
                        Action::Select,
                        [],
                    ) => (None, None),
                    _ => {
                        return Err(refuse(
                            "Product selection disagrees with its operation or evaluated operands",
                        ));
                    }
                };
                if call.request.requires_lexical_subject() && call.selecting_machine.is_none() {
                    return Err(refuse(
                        "Build declaration selection lost its authored machine coordinate",
                    ));
                }
                ExecutedBuildSelection::Declaration(ExecutedProductSelection {
                    test_group: None,
                    static_environment: call.static_environment.clone(),
                    request: request.clone(),
                    selecting_machine: call.selecting_machine,
                    target,
                    composition,
                })
            }
            (
                BuildSelectionRequest::Exclusion(request),
                TerminalBuildBindingOperation::Exclude,
                [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(code),
                        ..
                    },
                ],
            ) => {
                let code = u64::try_from(*code).map_err(|_| {
                    refuse("internal compiler error: unknown behavior exclusion code")
                })?;
                if code >= request.vocabulary.cases().len() as u64 {
                    return Err(refuse(
                        "internal compiler error: unknown behavior exclusion code",
                    ));
                }
                ExecutedBuildSelection::Exclusion(
                    source_compiler::representations::declaration_selection::ExecutedEnumExclusion {
                        request: request.clone(),
                        code,
                        selecting_machine: call.selecting_machine.ok_or_else(|| {
                            refuse("behavior exclusion lost its authored machine coordinate")
                        })?,
                    },
                )
            }
            _ => {
                return Err(refuse(
                    "Build selection commit disagrees with its source-issued request",
                ));
            }
        };
        if let Some(group) = group {
            let ExecutedBuildSelection::Declaration(provider) = selection else {
                return Err(refuse("test group selection is not a provider"));
            };
            state.record_group_provider(group, provider)?;
            state.pending[ticket] = None;
            return Ok(TerminalEffectResult::Unit);
        }
        state
            .executed
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain executed Build selection"))?;
        state.pending[ticket] = None;
        state.executed.push(ActivationSelection::Final(selection));
        Ok(TerminalEffectResult::Unit)
    }
}

/// Read the owned snapshot from the one checked structural parameter of a Build operation.
fn owned_binding_value<'values>(
    arguments: &[TerminalStructuralValue],
    buffers: &'values [terminal_interpreter::TerminalBoundaryStorageBuffer],
    expected: semantic_vocabulary::StructuralTypeId,
) -> Result<&'values [terminal_interpreter::TerminalBoundaryStorageValue], TerminalEffectRejection>
{
    use terminal_interpreter::TerminalBoundaryStorageBuffer;
    let refuse = TerminalEffectRejection::new;
    let ([presentation], [TerminalBoundaryStorageBuffer::Structural(buffer)]) =
        (arguments, buffers)
    else {
        return Err(refuse("Build selection needs one complete owned operand"));
    };
    if buffer.argument_index() != 0
        || buffer.access() != terminal_psi::StructuralAccess::Owned
        || buffer.structural_type() != expected
        || presentation.structural_type != expected
    {
        return Err(refuse(
            "internal compiler error: Build selection operand does not match its checked type",
        ));
    }
    Ok(buffer.values())
}

fn activation_ticket<'values>(
    arguments: &'values [TerminalScalarValue],
    structural_arguments: &[TerminalStructuralValue],
    state: &BindingState,
    request: &source_compiler::publication::TerminalBuildSelectionRequest,
) -> Result<(usize, &'values [TerminalScalarValue]), TerminalEffectRejection> {
    let refuse = TerminalEffectRejection::new;
    let Some((
        TerminalScalarValue::Integer {
            value: semantic_vocabulary::IntegerValue::Unsigned(ticket),
            ..
        },
        values,
    )) = arguments.split_first()
    else {
        return Err(refuse("Build selection has no activation ticket"));
    };
    if !structural_arguments.is_empty() {
        return Err(refuse("Build selection has unexpected structural operands"));
    }
    let ticket = usize::try_from(*ticket)
        .map_err(|_| refuse("Build selection ticket is outside its activation"))?;
    if state.pending.get(ticket).and_then(Option::as_ref) != Some(request) {
        return Err(refuse(
            "Build selection ticket was consumed or belongs to another request",
        ));
    }
    Ok((ticket, values))
}
