// Support module recursively expanding reachable boundaries into classified,
// permission-adjudicated terminal-authority closure leaves.

use build_providers::plans::{ProviderBinding, ProviderPlanDigest, ServiceSchemaDigest};
use semantic_vocabulary::BoundaryMachineId;
use terminal_authority_receipts::{
    TerminalAuthorityClosureLeaf, TerminalAuthorityClosureLeafOrigin, TerminalMechanismIdentity,
};

use super::context::ReviewContext;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum LeafKey {
    SelectedRequirement(
        ServiceSchemaDigest,
        std::sync::Arc<str>,
        ProviderPlanDigest,
        TerminalAuthorityClosureLeafOrigin,
    ),
    NativeBinding(
        ServiceSchemaDigest,
        std::sync::Arc<str>,
        [u8; 32],
        TerminalAuthorityClosureLeafOrigin,
    ),
    ProgramRoot(TerminalAuthorityClosureLeafOrigin),
}

impl LeafKey {
    fn fnv_bytes(state: &mut u64, bytes: &[u8]) {
        for &byte in bytes {
            *state ^= u64::from(byte);
            *state = state.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }

    fn fnv_u64(state: &mut u64, value: u64) {
        Self::fnv_bytes(state, &value.to_le_bytes());
    }

    fn hash_origin(state: &mut u64, origin: TerminalAuthorityClosureLeafOrigin) {
        use semantic_vocabulary::InvocationSite;
        match origin {
            TerminalAuthorityClosureLeafOrigin::SelectedBoundary => Self::fnv_u64(state, 1),
            TerminalAuthorityClosureLeafOrigin::CheckedBoundary {
                machine,
                site,
                context,
            } => {
                Self::fnv_u64(state, 2);
                Self::fnv_u64(state, machine.get());
                match site {
                    InvocationSite::Operation(operation) => {
                        Self::fnv_u64(state, 1);
                        Self::fnv_u64(state, operation.get());
                    }
                    InvocationSite::InvokeNoNormal(edge) => {
                        Self::fnv_u64(state, 2);
                        Self::fnv_u64(state, edge.get());
                    }
                    InvocationSite::ExternalCompletion(edge) => {
                        Self::fnv_u64(state, 3);
                        Self::fnv_u64(state, edge.get());
                    }
                    InvocationSite::Cleanup {
                        edge,
                        action_ordinal,
                    } => {
                        Self::fnv_u64(state, 4);
                        Self::fnv_u64(state, edge.get());
                        Self::fnv_u64(state, u64::from(action_ordinal));
                    }
                }
                Self::fnv_bytes(state, &context);
            }
            TerminalAuthorityClosureLeafOrigin::CheckedPhysical { machine, operation } => {
                Self::fnv_u64(state, 3);
                Self::fnv_u64(state, machine.get());
                Self::fnv_u64(state, operation.get());
            }
            TerminalAuthorityClosureLeafOrigin::CheckedIntrinsic { machine, operation } => {
                Self::fnv_u64(state, 4);
                Self::fnv_u64(state, machine.get());
                Self::fnv_u64(state, operation.get());
            }
            TerminalAuthorityClosureLeafOrigin::CheckedTerminator { machine, edge } => {
                Self::fnv_u64(state, 5);
                Self::fnv_u64(state, machine.get());
                Self::fnv_u64(state, edge.get());
            }
        }
    }

    fn hash_value(&self) -> usize {
        let mut state: u64 = 0xcbf2_9ce4_8422_2325;
        match self {
            Self::SelectedRequirement(schema, requirement, digest, origin) => {
                Self::fnv_u64(&mut state, 1);
                Self::fnv_bytes(&mut state, schema.as_bytes());
                Self::fnv_bytes(&mut state, requirement.as_bytes());
                Self::fnv_bytes(&mut state, digest.as_bytes());
                Self::hash_origin(&mut state, *origin);
            }
            Self::NativeBinding(schema, requirement, digest, origin) => {
                Self::fnv_u64(&mut state, 2);
                Self::fnv_bytes(&mut state, schema.as_bytes());
                Self::fnv_bytes(&mut state, requirement.as_bytes());
                Self::fnv_bytes(&mut state, digest);
                Self::hash_origin(&mut state, *origin);
            }
            Self::ProgramRoot(origin) => {
                Self::fnv_u64(&mut state, 3);
                Self::hash_origin(&mut state, *origin);
            }
        }
        (state ^ (state >> 33)) as usize
    }
}

pub(super) struct Reviewer<'a> {
    context: ReviewContext<'a>,
    expanded: arena::IdSet<BoundaryMachineId>, // Prevents re-expanding shared or mutually recursive boundaries.
    leaves: Vec<(LeafKey, TerminalAuthorityClosureLeaf)>, // Stored in insertion order; stays sorted while `leaf_buckets` is empty.
    leaf_buckets: Vec<usize>, // Open-addressed FNV-1a table built lazily only when keys arrive out of order.
    identities: terminal_psi::TerminalIdentityTableBuilder, // Review-local table because provider-side requirement text can be absent from the plan's table.
}

impl<'a> Reviewer<'a> {
    const EMPTY_BUCKET: usize = usize::MAX;

    pub(super) fn new(context: ReviewContext<'a>) -> Self {
        Self {
            identities: context.input.plan().identities.clone().into_builder(),
            context,
            expanded: arena::IdSet::default(),
            leaves: Vec::new(),
            leaf_buckets: Vec::new(),
        }
    }

    fn rebuild_leaf_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(16);
        let mask = bucket_count - 1;
        self.leaf_buckets.clear();
        self.leaf_buckets.resize(bucket_count, Self::EMPTY_BUCKET);
        for (entry_index, (key, _)) in self.leaves.iter().enumerate() {
            let mut slot = key.hash_value() & mask;
            while self.leaf_buckets[slot] != Self::EMPTY_BUCKET {
                slot = (slot + 1) & mask;
            }
            self.leaf_buckets[slot] = entry_index;
        }
    }

    // Fast path: while leaves arrive in strictly ascending `LeafKey` order, we
    // append directly and avoid allocating `leaf_buckets`. On the first
    // out-of-order key we materialize the open-addressed hash table for O(1)
    // duplicate/conflict detection, then sort `leaves` once in `into_leaves`.
    fn insert_leaf(&mut self, key: LeafKey, leaf: TerminalAuthorityClosureLeaf) -> bool {
        if self.leaf_buckets.is_empty() {
            match self.leaves.last() {
                None => {
                    self.leaves.push((key, leaf));
                    return true;
                }
                Some((last_key, _)) if *last_key < key => {
                    self.leaves.push((key, leaf));
                    return true;
                }
                Some((last_key, last_leaf)) if *last_key == key => return *last_leaf == leaf,
                Some(_) => {
                    let target_buckets = self
                        .leaves
                        .capacity()
                        .max(self.leaves.len() + 1)
                        .saturating_mul(2);
                    self.rebuild_leaf_buckets(target_buckets);
                }
            }
        } else if (self.leaves.len() + 1).saturating_mul(2) > self.leaf_buckets.len() {
            self.rebuild_leaf_buckets(self.leaf_buckets.len().saturating_mul(2));
        }

        let mask = self.leaf_buckets.len() - 1;
        let mut slot = key.hash_value() & mask;
        loop {
            let existing_index = self.leaf_buckets[slot];
            if existing_index == Self::EMPTY_BUCKET {
                let entry_index = self.leaves.len();
                self.leaves.push((key, leaf));
                self.leaf_buckets[slot] = entry_index;
                return true;
            }
            if self.leaves[existing_index].0 == key {
                return self.leaves[existing_index].1 == leaf;
            }
            slot = (slot + 1) & mask;
        }
    }

    pub(super) fn into_leaves(
        mut self,
    ) -> (
        Vec<TerminalAuthorityClosureLeaf>,
        terminal_psi::TerminalIdentityTable,
        terminal_authority_receipts::TerminalAuthorityPolicyIdentity,
    ) {
        if !self.leaf_buckets.is_empty()
            && self.leaves.len() > 1
            && !self.leaves.is_sorted_by(|left, right| left.0 <= right.0)
        {
            self.leaves
                .sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        (
            self.leaves.into_iter().map(|(_, leaf)| leaf).collect(),
            self.identities.build(),
            self.context.physical_policy.identity(),
        )
    }

    pub(super) fn expand_boundaries<Workers: crate::AdmissionWorkers>(
        &mut self,
        boundaries: &[BoundaryMachineId],
    ) -> Result<(), String> {
        if boundaries.is_empty() {
            return Ok(());
        }
        // Resolve declarations and intrinsic demands independently. Apply them
        // depth-first so shared adapters retain first-visit and refusal order.
        let resolved = {
            let lookup = self.context.boundary_lookup();
            let module = self.context.input.module();
            let selected = self.context.selected;
            let resolve = |&boundary: &BoundaryMachineId| {
                let (declaration, lifecycle) = lookup(boundary)?;
                let intrinsic =
                    boundary_intrinsic(module, selected, boundary, declaration, lifecycle);
                Some((declaration, intrinsic))
            };
            crate::admission::ordered_ranges::<Workers, _>(boundaries.len(), |range| {
                boundaries[range].iter().map(resolve).collect::<Vec<_>>()
            })
        };
        for (&boundary, row) in boundaries.iter().zip(resolved.into_iter().flatten()) {
            if !self.expanded.insert(boundary) {
                continue;
            }
            let (declaration, intrinsic) =
                row.ok_or_else(|| format!("reachable boundary {boundary:?} has no declaration"))?;
            self.expand_boundary::<Workers>(boundary, declaration, intrinsic)?;
        }
        Ok(())
    }
    fn expand_boundary<Workers: crate::AdmissionWorkers>(
        &mut self,
        boundary: BoundaryMachineId,
        declaration: &'a terminal_psi::BoundaryMachineDeclaration,
        intrinsic: Option<native_intrinsics::CompilerIntrinsicExecutionIdentity>,
    ) -> Result<(), String> {
        if let Some(intrinsic) = intrinsic {
            let expected = TerminalMechanismIdentity::CompilerIntrinsic(intrinsic);
            if self.context.mechanism(boundary) != Some(&expected) {
                return Err(format!(
                    "private lifecycle {boundary:?} has no exact admitted execution"
                ));
            }
            let exercised = self
                .context
                .physical_policy
                .classify(expected)
                .map_err(|error| {
                    format!(
                        "private lifecycle {boundary:?} has no physical classification: {:?}",
                        error.mechanism()
                    )
                })?;
            if !exercised.classes().is_empty() {
                return Err(format!(
                    "private lifecycle {boundary:?} unexpectedly exercises host authority"
                ));
            }
            return Ok(());
        }
        if let Some((alpha_intrinsic, expected_class, expected_service)) =
            match declaration.declaration.as_ref().map(|row| row.execution) {
                Some(terminal_psi::CheckedBoundaryExecution::AlphaConsoleReadByte) => Some((
                    native_intrinsics::CompilerIntrinsicExecutionIdentity::AlphaConsoleReadByte,
                    semantic_vocabulary::TerminalAuthorityClass::ProcessInput,
                    "StandardInput",
                )),
                Some(terminal_psi::CheckedBoundaryExecution::AlphaConsoleWriteByte) => Some((
                    native_intrinsics::CompilerIntrinsicExecutionIdentity::AlphaConsoleWriteByte,
                    semantic_vocabulary::TerminalAuthorityClass::ProcessOutput,
                    "StandardOutput",
                )),
                _ => None,
            }
        {
            if self.context.target_profile != target::TargetProfile::AlphaBootstrap {
                return Err(format!(
                    "Alpha console primitive {boundary:?} requires target `alpha_bootstrap`"
                ));
            }
            let expected = TerminalMechanismIdentity::CompilerIntrinsic(alpha_intrinsic);
            if self.context.mechanism(boundary) != Some(&expected) {
                return Err(format!(
                    "Alpha console primitive {boundary:?} has no exact admitted execution"
                ));
            }
            let exercised = self
                .context
                .physical_policy
                .classify(expected)
                .map_err(|error| {
                    format!(
                        "Alpha console primitive {boundary:?} has no physical classification: {:?}",
                        error.mechanism()
                    )
                })?;
            if exercised.classes() != [expected_class] {
                return Err(format!(
                    "Alpha console primitive {boundary:?} exercised unexpected host authority"
                ));
            }
            if declaration.fixed_service_reach.is_empty()
                && declaration.published_service_ceiling.is_empty()
            {
                return Err(format!(
                    "Alpha console primitive {boundary:?} does not declare `{expected_service}` reach"
                ));
            }
            return Ok(());
        }
        if let Some(operation) = declaration
            .declaration
            .as_ref()
            .and_then(|row| row.execution.static_interrupt_operation())
        {
            let expected = TerminalMechanismIdentity::CompilerIntrinsic(
                native_intrinsics::CompilerIntrinsicExecutionIdentity::StaticInterrupt(operation),
            );
            if self.context.mechanism(boundary) != Some(&expected) {
                return Err(format!(
                    "static interrupt {boundary:?} has no exact admitted execution"
                ));
            }
            if operation == language_core::static_interrupts::StaticInterruptOperation::Install {
                if !self
                    .context
                    .installed_interrupts
                    .scopes()
                    .iter()
                    .any(|scope| scope.boundary() == boundary)
                {
                    return Err(format!(
                        "static interrupt {boundary:?} has no admitted Scope"
                    ));
                }
            } else {
                let exercised =
                    self.context
                        .physical_policy
                        .classify(expected)
                        .map_err(|error| {
                            format!(
                                "static interrupt helper has no physical classification: {:?}",
                                error.mechanism()
                            )
                        })?;
                if !exercised.classes().is_empty() {
                    return Err(format!(
                        "static interrupt helper {boundary:?} unexpectedly exercises host authority"
                    ));
                }
            }
            return Ok(());
        }
        if self.context.engine == crate::ExecutionEngine::Psi
            && self.context.permission_policy.is_none()
            && (terminal_semantics::hosted_program_launcher(
                self.context.input.module(),
                declaration,
            )
            .is_some()
                || terminal_semantics::hosted_compiler_invocation(
                    self.context.input.module(),
                    declaration,
                )
                .is_some()
                || terminal_semantics::hosted_provider_loader(
                    self.context.input.module(),
                    declaration,
                )
                .is_some())
        {
            return Ok(());
        }
        let requirement = self
            .context
            .input
            .plan()
            .identities
            .text(declaration.identity)
            .unwrap_or_default();
        if let Some((execution, schema)) = self.context.native_binding(boundary) {
            let declared = declaration
                .declaration
                .as_ref()
                .and_then(|row| {
                    self.context
                        .input
                        .module()
                        .identities
                        .text(row.source.callable)
                })
                .ok_or("native binding lost its exact declared requirement")?;
            let mechanism = self
                .context
                .mechanism(boundary)
                .ok_or("native binding has no admitted mechanism")?;
            self.admit_native_leaf(
                schema,
                requirement,
                declared,
                execution.receipt(),
                *mechanism,
                TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
            )?;
            return Ok(());
        }
        let (selected_plan, selected_row, _) = self.context.selected_requirement(requirement)?;
        let plan_index = self
            .context
            .selected
            .plan_index_of(selected_plan)
            .ok_or("reachable requirement lost its selected provider plan")?;
        let schema = self.context.selected.plan_schema_digests()[plan_index];
        let provider_plan = self.context.selected.plan_digests()[plan_index];
        if let Some(authority) = self.context.component_authority(boundary)? {
            for leaf in authority.review().leaves() {
                match leaf.custody() {
                    terminal_authority_receipts::TerminalAuthorityClosureCustody::SelectedRequirement {
                        service_schema,
                        requirement_identity,
                        declared_requirement_identity,
                        provider_plan,
                    } => {
                        let requirement = authority
                            .review()
                            .identities()
                            .text(requirement_identity)
                            .ok_or("component authority leaf lost its original identity table")?;
                        let declared = authority
                            .review()
                            .identities()
                            .text(declared_requirement_identity)
                            .ok_or("component authority leaf lost its declared method identity")?;
                        self.admit_leaf(
                            service_schema,
                            requirement,
                            declared,
                            provider_plan,
                            leaf.mechanism(),
                            leaf.origin(),
                        )?;
                    }
                    // A checked instruction the component executes directly
                    // lies in the closure of the requirement this consumer
                    // selected it for, exactly as a fused checked adapter's
                    // own instructions do. Its receiving subject is that
                    // selected requirement (permissions.md, "Two-axis
                    // containment"); it inherits no foreign or boundary
                    // permission and is classified and adjudicated afresh.
                    terminal_authority_receipts::TerminalAuthorityClosureCustody::NativeBinding {
                        service_schema,
                        requirement_identity,
                        declared_requirement_identity,
                        receipt,
                    } => {
                        let requirement = authority
                            .review()
                            .identities()
                            .text(requirement_identity)
                            .ok_or("component native binding lost its exact requirement")?;
                        let declared = authority
                            .review()
                            .identities()
                            .text(declared_requirement_identity)
                            .ok_or("component native binding lost its declared requirement")?;
                        self.admit_native_leaf(
                            service_schema,
                            requirement,
                            declared,
                            receipt,
                            leaf.mechanism(),
                            leaf.origin(),
                        )?;
                    }
                    terminal_authority_receipts::TerminalAuthorityClosureCustody::ProgramRoot { .. } => {
                        self.admit_leaf(
                            schema,
                            requirement,
                            selected_plan
                                .identities
                                .text(selected_row.declared_requirement_identity),
                            provider_plan,
                            leaf.mechanism(),
                            leaf.origin(),
                        )?;
                    }
                }
            }
            return Ok(());
        }
        match &selected_row.binding {
            ProviderBinding::CheckedAdapter { .. } => {
                let candidate = self.context.checked_adapter(requirement)?.ok_or_else(|| {
                    format!("checked adapter for `{requirement}` lost its selected role")
                })?;
                let nested = self
                    .context
                    .graph
                    .reachable_authority_edges::<Workers>(candidate.candidate)?;
                for mechanism in nested.checked_operations {
                    self.admit_leaf(
                        schema,
                        requirement,
                        selected_plan
                            .identities
                            .text(selected_row.declared_requirement_identity),
                        provider_plan,
                        mechanism.mechanism,
                        mechanism.origin,
                    )?;
                }
                self.expand_boundaries::<Workers>(&nested.boundaries)?;
            }
            ProviderBinding::CompilerIntrinsic { .. }
            | ProviderBinding::Import { .. }
            | ProviderBinding::Syscall { .. } => {
                let mechanism = self
                    .context
                    .exact_mechanism(boundary, &selected_row.binding)?;
                let requirement = selected_plan
                    .identities
                    .text(selected_row.requirement_identity);
                self.admit_leaf(
                    schema,
                    requirement,
                    selected_plan
                        .identities
                        .text(selected_row.declared_requirement_identity),
                    provider_plan,
                    mechanism,
                    TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
                )?;
            }
            ProviderBinding::FunctionField { .. } => {
                return Err(
                    "a Build-owned function table must retain its own binding receipt".into(),
                );
            }
        }
        Ok(())
    }

    pub(super) fn admit_program_roots<Workers: crate::AdmissionWorkers>(
        &mut self,
        instructions: &[super::reachability::ReachableCheckedOperation],
    ) -> Result<(), String> {
        if instructions.is_empty() {
            return Ok(());
        }
        let permission_required = self.context.permission_policy.is_some();
        let policy = self.context.physical_policy.as_ref();
        let input = self.context.input;
        // Service resolution and classification are read-only. Interning and
        // conflicting leaf detection must observe the original instruction order.
        let resolve = |instruction: &super::reachability::ReachableCheckedOperation| {
            if permission_required {
                return Err("direct checked instruction has no exact receiving-permission subject in this policy".into());
            }
            let exercised = policy.classify(instruction.mechanism).ok();
            let services = input.module().interfaces.services.as_slice();
            let probe = instruction.service.get().saturating_sub(1) as usize;
            let declaration = services
                .get(probe)
                .filter(|declaration| declaration.id == instruction.service)
                .or_else(|| {
                    let slot = services
                        .partition_point(|declaration| declaration.id < instruction.service);
                    services
                        .get(slot)
                        .filter(|declaration| declaration.id == instruction.service)
                })
                .ok_or_else(|| {
                    format!(
                        "direct checked instruction references absent service {:?}",
                        instruction.service
                    )
                })?;
            let identity = input
                .plan()
                .identities
                .text(declaration.identity)
                .ok_or_else(|| {
                    "direct checked instruction's service identity is absent".to_owned()
                })?;
            if !instruction.origin.is_checked_root() {
                return Err("direct checked instruction has no exact source operation".to_owned());
            }
            Ok::<_, String>((identity, exercised))
        };
        let results = crate::admission::ordered_ranges::<Workers, _>(instructions.len(), |range| {
            instructions[range].iter().map(resolve).collect::<Vec<_>>()
        });
        for (instruction, result) in instructions.iter().zip(results.into_iter().flatten()) {
            let (identity, exercised) = result?;
            let leaf = TerminalAuthorityClosureLeaf::program_root(
                self.identities.intern(identity),
                instruction.mechanism,
                instruction.origin,
                exercised,
            )
            .map_err(|error| {
                format!("direct checked instruction custody is inconsistent: {error:?}")
            })?;
            let key = LeafKey::ProgramRoot(instruction.origin);
            if !self.insert_leaf(key, leaf) {
                return Err(
                    "direct checked instruction repeats with a distinct mechanism or service"
                        .into(),
                );
            }
        }
        Ok(())
    }

    fn leaf_permission(
        &self,
        schema: ServiceSchemaDigest,
        requirement: &str,
        declared_requirement: &str,
        mechanism: TerminalMechanismIdentity,
    ) -> Result<
        (
            Option<semantic_vocabulary::TerminalAuthorityDisposition>,
            Option<semantic_vocabulary::TerminalAuthorityDisposition>,
        ),
        String,
    > {
        let exercised = match self.context.physical_policy.classify(mechanism) {
            Ok(exercised) => Some(exercised),
            Err(unclassified) if self.context.permission_policy.is_some() => {
                return Err(format!(
                    "receiving terminal-authority policy does not classify {:?} required by `{requirement}`",
                    unclassified.mechanism()
                ));
            }
            Err(_) => None,
        };
        ensure_target_admits_leaf(
            self.context.target_profile,
            requirement,
            mechanism,
            exercised.as_ref(),
        )?;
        let permitted = self
            .context
            .permission_policy
            .map(|policy| policy.permission_for(schema, declared_requirement))
            .transpose()
            .map_err(|_| {
                format!(
                    "receiving terminal-authority permission policy has no exact row for `{requirement}`"
                )
            })?;
        Ok((exercised, permitted))
    }

    fn admit_native_leaf(
        &mut self,
        schema: ServiceSchemaDigest,
        requirement: &str,
        declared_requirement: &str,
        receipt: [u8; 32],
        mechanism: TerminalMechanismIdentity,
        origin: TerminalAuthorityClosureLeafOrigin,
    ) -> Result<(), String> {
        let (exercised, permitted) =
            self.leaf_permission(schema, requirement, declared_requirement, mechanism)?;
        let leaf = TerminalAuthorityClosureLeaf::native_binding(
            schema,
            self.identities.intern(requirement),
            self.identities.intern(declared_requirement),
            receipt,
            mechanism,
            origin,
            exercised,
            permitted,
        )
        .map_err(|error| {
            format!("native binding exceeds its exact service permission: {error:?}")
        })?;
        let key =
            LeafKey::NativeBinding(schema, std::sync::Arc::from(requirement), receipt, origin);
        if !self.insert_leaf(key, leaf) {
            return Err("native binding repeats with a different terminal mechanism".into());
        }
        Ok(())
    }

    fn admit_leaf(
        &mut self,
        schema: ServiceSchemaDigest,
        requirement: &str,
        declared_requirement: &str,
        provider_plan: ProviderPlanDigest,
        mechanism: TerminalMechanismIdentity,
        origin: TerminalAuthorityClosureLeafOrigin,
    ) -> Result<(), String> {
        let (exercised, permitted) =
            self.leaf_permission(schema, requirement, declared_requirement, mechanism)?;
        let leaf = TerminalAuthorityClosureLeaf::new(
            schema,
            self.identities.intern(requirement),
            self.identities.intern(declared_requirement),
            provider_plan,
            mechanism,
            origin,
            exercised,
            permitted,
        )
        .map_err(|error| {
            format!(
                "terminal mechanism for `{requirement}` exceeds its exact service permission: {error:?}"
            )
        })?;
        let key = LeafKey::SelectedRequirement(
            schema,
            std::sync::Arc::from(requirement),
            provider_plan,
            origin,
        );
        if !self.insert_leaf(key, leaf) {
            return Err(format!(
                "selected provider closure repeats `{requirement}` with a distinct terminal mechanism"
            ));
        }
        Ok(())
    }
}

fn boundary_intrinsic(
    module: &terminal_psi::TerminalModule,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    boundary: BoundaryMachineId,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    lifecycle: Option<terminal_psi::TerminalAccessLifecycleOperation>,
) -> Option<native_intrinsics::CompilerIntrinsicExecutionIdentity> {
    match declaration.declaration.as_ref().map(|row| row.execution) {
        Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(operation)) => {
            Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::FixedActivation(operation))
        }
        Some(terminal_psi::CheckedBoundaryExecution::CoreResident(operation)) => {
            Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::CoreResident(operation))
        }
        Some(terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }) => {
            Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::CoreResidentPinnedFieldMut)
        }
        Some(terminal_psi::CheckedBoundaryExecution::CoreEach(operation)) => {
            Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::CoreEach(operation))
        }
        _ => lifecycle
            .map(native_intrinsics::CompilerIntrinsicExecutionIdentity::AccessLifecycle)
            .or_else(|| {
                if !crate::access_lifecycles::is_generated_accessor_boundary(module, boundary) {
                    return None;
                }
                let requirement = module.identities.text(declaration.identity);
                if requirement.is_some_and(|requirement| {
                    selected.selected_requirement_row(requirement).is_some()
                }) {
                    return None;
                }
                let demand = terminal_semantics::accessor_scalar_boundary_demand(
                    &module.types.structural_types,
                    &module.identities,
                    &module.access.access_view_plans,
                    &module.interfaces.boundary_machines,
                    boundary,
                )
                .ok()?;
                Some(
                    crate::access_lifecycles::generated_accessor_intrinsic(
                        module, boundary, &demand,
                    )
                    .1,
                )
            }),
    }
}

fn ensure_target_admits_leaf(
    target_profile: target::TargetProfile,
    requirement: &str,
    mechanism: TerminalMechanismIdentity,
    exercised: Option<&semantic_vocabulary::TerminalAuthorityDisposition>,
) -> Result<(), String> {
    if !target_profile.is_wasm() {
        return Ok(());
    }
    if matches!(
        mechanism,
        TerminalMechanismIdentity::Syscall(_) | TerminalMechanismIdentity::CheckedPhysical(_)
    ) {
        return Err(format!(
            "WebAssembly target `{}` does not support native physical mechanism for `{requirement}`",
            target_profile.target_name(),
        ));
    }
    if let Some(exercised) = exercised {
        for &class in exercised.classes() {
            if matches!(
                class,
                semantic_vocabulary::TerminalAuthorityClass::MachineControl
                    | semantic_vocabulary::TerminalAuthorityClass::PortIo
                    | semantic_vocabulary::TerminalAuthorityClass::InterruptControl
                    | semantic_vocabulary::TerminalAuthorityClass::InterruptEntry
                    | semantic_vocabulary::TerminalAuthorityClass::RootMemoryAccess
            ) {
                return Err(format!(
                    "WebAssembly target `{}` does not support privileged authority `{class:?}` required by `{requirement}`",
                    target_profile.target_name(),
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod wasm_admission_tests {
    use super::ensure_target_admits_leaf;
    use crate::authority::terminal_authority_policy::current_terminal_authority_policy;
    use language_core::BuiltinFunction;
    use native_intrinsics::CompilerIntrinsicExecutionIdentity;
    use target::TargetProfile;
    use terminal_authority_receipts::{
        CheckedPhysicalTerminalMechanismIdentity, CheckedSyscallArgumentContractIdentity,
        NormalizedForeignTerminalMechanismIdentity, SyscallTerminalMechanismIdentity,
        TerminalMechanismIdentity,
    };

    #[test]
    fn wasm_target_rejects_syscall_checked_physical_and_hardware_authority_while_admitting_portable()
     {
        let policy = current_terminal_authority_policy();
        let wasm = TargetProfile::Wasm32Wasi;

        // Syscall and checked physical operations are rejected on Wasm.
        let syscall = TerminalMechanismIdentity::Syscall(SyscallTerminalMechanismIdentity::new(
            TargetProfile::LinuxX64,
            60,
            CheckedSyscallArgumentContractIdentity::from_digest([1; 32]),
        ));
        assert!(
            ensure_target_admits_leaf(wasm, "Exit::exit", syscall, None)
                .unwrap_err()
                .contains("WebAssembly")
        );

        let physical = TerminalMechanismIdentity::CheckedPhysical(
            CheckedPhysicalTerminalMechanismIdentity::port_write(TargetProfile::LinuxX64, 0x3f8),
        );
        assert!(
            ensure_target_admits_leaf(wasm, "Io::out", physical, None)
                .unwrap_err()
                .contains("WebAssembly")
        );

        // Hardware-privileged builtins (PortIo, MachineControl, InterruptControl) are rejected.
        for builtin in [
            BuiltinFunction::AsmPortIn,
            BuiltinFunction::AsmReadCr3,
            BuiltinFunction::AsmDisableInterrupts,
        ] {
            let mech = TerminalMechanismIdentity::CompilerIntrinsic(
                CompilerIntrinsicExecutionIdentity::BuiltinFunction(builtin),
            );
            let exercised = policy.classify(mech).unwrap();
            assert!(
                ensure_target_admits_leaf(wasm, "Hw::op", mech, Some(&exercised))
                    .unwrap_err()
                    .contains("privileged authority"),
                "{builtin:?}"
            );
        }

        // Portable fence intrinsic and Wasm import mechanism are admitted.
        let fence = TerminalMechanismIdentity::CompilerIntrinsic(
            CompilerIntrinsicExecutionIdentity::BuiltinFunction(BuiltinFunction::AsmFullFence),
        );
        let fence_exercised = policy.classify(fence).unwrap();
        ensure_target_admits_leaf(wasm, "Sync::fence", fence, Some(&fence_exercised)).unwrap();

        let locator = target::normalize_foreign_locator(
            semantic_vocabulary::ForeignLocatorCandidate::WasmImport {
                module: b"wasi_snapshot_preview1".to_vec(),
                name: b"proc_exit".to_vec(),
            },
            wasm,
        )
        .unwrap();
        let wasm_import = TerminalMechanismIdentity::NormalizedForeign(
            NormalizedForeignTerminalMechanismIdentity::from_normalized_locator(
                &locator,
                build_providers::plans::BoundaryCallingPlanCommitment::from_digest([0; 32]),
            ),
        );
        ensure_target_admits_leaf(wasm, "ProcessExit::exit", wasm_import, None).unwrap();
    }
}
