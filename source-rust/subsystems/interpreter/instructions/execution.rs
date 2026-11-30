/*
    Resumable Terminal Psi execution state, step dispatch loop, capability
    preflight, atomic and scalar operations, and content transformations.

    We step through verified blocks and operations under the sponsor's work
    meter, enforce admitted projection capabilities, and evaluate integer,
    boolean, IEEE floating-point, and atomic operations.
*/

pub(crate) mod atomic_operations {
    use semantic_vocabulary::PlaceId;
    use terminal_psi::{
        AtomicAccessEvent, Operation, OperationResult, StructuralAccess, StructuralPathSegment,
    };

    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::TerminalScalarValue;
    use crate::engine::execution::TerminalExecution;
    use crate::storage::primitive_storage::{PrimitiveStorageWrites, scalar_field_projection};

    impl TerminalExecution<'_> {
        pub(crate) fn execute_atomic_access(
            &mut self,
            operation: &Operation,
            place: PlaceId,
            path: &[StructuralPathSegment],
            event: AtomicAccessEvent,
        ) -> Result<(), TerminalInterpretError> {
            let machine = self.program.verified_machine(self.current_machine)?;
            let root = self.structural_value(place)?;
            let access = terminal_semantics::arrival_parameter(machine, place)
                .filter(|parameter| parameter.structural_type == root.structural_type)
                .map(|parameter| parameter.access)
                .or_else(|| {
                    let (producer, structural_type) = machine.producing_operation(place)?;
                    let result = producer.result.structural()?;
                    (result.place == place
                        && result.structural_type == structural_type
                        && structural_type == root.structural_type)
                        .then_some(StructuralAccess::Owned)
                })
                .ok_or(malformed())?;
            if access == StructuralAccess::WriteOnlyBorrow || !event.ordering_is_legal() {
                return Err(malformed());
            }
            let (prefix, endpoint) = scalar_field_projection(path).unwrap_or((path, &[]));
            let (parent, view) =
                self.resolve_live_view_projection(place, prefix, StructuralAccess::SharedBorrow)?;
            let (storage, scalar_type) = self.atomic_cell_storage(&parent, view, endpoint)?;
            let operand = |value| {
                self.values
                    .get(&value)
                    .cloned()
                    .filter(|operand: &TerminalScalarValue| operand.scalar_type() == scalar_type)
                    .ok_or(TerminalInterpretError::VerifiedValueMissing(value))
            };
            let prior = if event.observes_resident() {
                let prior = self.read_primitive_storage(
                    place,
                    storage.clone(),
                    scalar_type,
                    scalar_type,
                    false,
                )?;
                Some(prior)
            } else {
                None
            };
            let replacement = match event {
                AtomicAccessEvent::Load { .. } => None,
                AtomicAccessEvent::Store { value, .. } | AtomicAccessEvent::Swap { value, .. } => {
                    Some(operand(value)?)
                }
                AtomicAccessEvent::ReadModifyWrite {
                    operation: arithmetic,
                    operand: value,
                    ..
                } => Some(
                    terminal_semantics::atomic_read_modify_write(
                        arithmetic,
                        prior.clone().ok_or(malformed())?,
                        operand(value)?,
                    )
                    .ok_or(malformed())?,
                ),
                AtomicAccessEvent::CompareExchange {
                    expected,
                    replacement,
                    ..
                }
                | AtomicAccessEvent::CompareExchangeOnce {
                    expected,
                    replacement,
                    ..
                } => {
                    let matched = prior.as_ref().ok_or(malformed())? == &operand(expected)?;
                    matched.then(|| operand(replacement)).transpose()?
                }
            };
            let proposed = match event {
                AtomicAccessEvent::CompareExchangeOnce { replacement, .. } => {
                    Some(operand(replacement)?)
                }
                _ => None,
            };
            let replaced = replacement.is_some();
            let mut writes = PrimitiveStorageWrites::default();
            if let Some(value) = replacement {
                writes.stage(self, place, storage, scalar_type, value)?;
            }
            match (prior, &operation.result) {
                (Some(prior), OperationResult::Structural(result))
                    if matches!(event, AtomicAccessEvent::CompareExchangeOnce { .. }) =>
                {
                    let custody = event.single_attempt_custody().ok_or(malformed())?;
                    if !terminal_psi::types::atomic_once_result_is_plain(result, custody) {
                        return Err(malformed());
                    }
                    let types = self.structural_types();
                    let cases = terminal_psi::types::atomic_once_outcome_cases(
                        types.declaration(&result.structural_type)?,
                        scalar_type,
                        custody,
                    )
                    .ok_or(malformed())?;
                    let index = usize::from(replaced);
                    let result_case = cases[index].id;
                    let fields = match custody.outcome_identity.cases()[index].payload {
                        None => Vec::new(),
                        Some(payload) => {
                            use language_core::atomic::AtomicCompareExchangeOutcomePayload;
                            let value = match payload {
                                AtomicCompareExchangeOutcomePayload::Observed
                                | AtomicCompareExchangeOutcomePayload::Displaced => prior,
                                AtomicCompareExchangeOutcomePayload::Proposed => {
                                    proposed.ok_or(malformed())?
                                }
                            };
                            vec![(
                                vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                                    cases[index].fields[0].id,
                                )],
                                value,
                            )]
                        }
                    };
                    let mut value = crate::boundary::values::TerminalAggregateValue::from_scalars(
                        result.structural_type,
                        Some(result_case),
                        fields,
                    );
                    value.set_declared_scalar_storage(
                        self.structural_declaration(result.structural_type)?,
                        |identity| self.structural_types().get(&identity),
                    )?;
                    self.publish_aggregate(result, value)?;
                }
                (Some(prior), OperationResult::Scalar(result))
                    if result.scalar_type == scalar_type =>
                {
                    if matches!(event, AtomicAccessEvent::CompareExchangeOnce { .. }) {
                        return Err(malformed());
                    }
                    self.values.insert(result.id, prior)?;
                }
                (None, OperationResult::Unit) => {}
                _ => return Err(malformed()),
            }
            writes.commit(self)?;
            Ok(())
        }
    }
}

pub(crate) mod capabilities {
    use crate::boundary::effects::{AdmittedBoundarySupply, TerminalRuntimeSupplies};
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::embedding::program::AdmittedTerminalProgram;
    use semantic_vocabulary::{BoundaryMachineId, ExternalCompletionKind, MachineId};
    use std::collections::BTreeSet;
    use terminal_psi::{BoundaryCompletion, OperationKind, Terminator};
    use terminal_semantics::callable_values::{
        BoundCallableValues, CallableValuePreparationError, CallableValueView,
    };
    use terminal_semantics::descriptor_results::terminal_access_origin_graph;
    use terminal_semantics::{AccessRamOriginAnalysis, ModuleAnalyses};

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum TerminalUnsupportedCapability {
        NativeAddressBorrow {
            machine: MachineId,
            operation: &'static str,
        },
        NativeCodeLayout {
            machine: semantic_vocabulary::MachineId,
        },
        RegisterAccess {
            operation: terminal_psi::RegisterOperation,
        },
        ExternalCompletionInvocation {
            boundary: BoundaryMachineId,
            kind: ExternalCompletionKind,
        },
    }

    pub(crate) fn native_address_borrow_error(
        program: &AdmittedTerminalProgram<'_>,
        machine: MachineId,
        operation: &terminal_psi::Operation,
    ) -> TerminalInterpretError {
        let Some(result) = operation.result.structural() else {
            return malformed();
        };
        let Ok(declaration) = program.structural_declaration(result.structural_type) else {
            return malformed();
        };
        let terminal_psi::StructuralTypeShape::Reference { access, .. } = declaration.shape else {
            return malformed();
        };
        let name = match access {
            terminal_psi::StructuralAccess::SharedBorrow => "borrow_at",
            terminal_psi::StructuralAccess::MutableBorrow => "borrow_mutable_at",
            _ => return malformed(),
        };
        TerminalInterpretError::UnsupportedCapability(
            TerminalUnsupportedCapability::NativeAddressBorrow {
                machine,
                operation: name,
            },
        )
    }

    /// One witness per reachable import, sharing caller prefixes from the
    /// capability walk. Only hosts that request diagnostics allocate this map.
    #[derive(Default)]
    pub struct TerminalImportPaths {
        // Indices are traversal ordinals, independent of module ID ranges.
        machines: Vec<(MachineId, Option<usize>)>,
        imports: Vec<(BoundaryMachineId, usize)>,
    }

    impl TerminalImportPaths {
        pub fn call_path(&self, boundary: BoundaryMachineId) -> Option<Vec<MachineId>> {
            let import = self
                .imports
                .binary_search_by_key(&boundary, |&(id, _)| id)
                .ok()?;
            let mut current = Some(self.imports[import].1);
            let mut path = Vec::new();
            while let Some(index) = current {
                let (machine, parent) = self.machines[index];
                path.push(machine);
                current = parent;
            }
            path.reverse();
            Some(path)
        }
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct TerminalExecutionRequirements {
        pub imports: Vec<BoundaryMachineId>,
        pub missing_providers: Vec<BoundaryMachineId>,
        pub external_completions: Vec<TerminalExternalCompletionDemand>,
        pub scalar_applications: Vec<semantic_vocabulary::ScalarApplicationId>,
        pub scalar_entry_conditions: Vec<semantic_vocabulary::ScalarApplicationId>,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    pub struct TerminalExternalCompletionDemand {
        pub boundary: BoundaryMachineId,
        pub kind: ExternalCompletionKind,
    }

    /// The whole-module analyses a capability check reads, for one provider
    /// selection.
    ///
    /// Projecting the module's callable values walks the storage flow of
    /// every machine, which dominates a capability check on a large program.
    /// A caller that checks or starts several entries of one program under
    /// the same providers, such as native preparation evaluating calling
    /// policies, builds this once and passes it to each check. The bundle
    /// projects the callable values on first use and keeps the result,
    /// failures included, so a check that reuses it refuses the same
    /// programs with the same errors as one that builds its own.
    pub struct TerminalCallableAnalysis<'program, 'artifact> {
        pub(crate) program: &'program crate::TerminalProgram<'artifact>,
        module: &'program terminal_psi::TerminalModule,
        analyses: Box<dyn PreparedAnalyses + 'program>,
        /// The installation's provider bodies, or `None` when they could not
        /// be read. Only this step depends on the installation, so a reusing
        /// check reads the providers again, which raises its own error, and
        /// confirms that they match before relying on the analyses.
        implementations:
            Option<Vec<terminal_semantics::callable_values::CallableBoundaryImplementation>>,
    }

    impl<'program, 'artifact> TerminalCallableAnalysis<'program, 'artifact> {
        pub(crate) fn new(
            program: &'program crate::TerminalProgram<'artifact>,
            installation: Option<&TerminalRuntimeSupplies>,
        ) -> Self {
            let module = program.program.catalogs.as_ref().as_ref();
            Self {
                program,
                module,
                analyses: Box::new(module_analyses(module)),
                implementations: boundary_implementations(&program.program, installation).ok(),
            }
        }

        /// The program this projection was built from.
        pub fn program(&self) -> &'program crate::TerminalProgram<'artifact> {
            self.program
        }
    }

    type CheckResult = Result<TerminalExecutionRequirements, TerminalInterpretError>;

    /// A module's analyses, or the refusal of a module that has none.
    type PreparedBundle<'module> = Result<ModuleAnalyses<'module>, TerminalInterpretError>;

    /// Lends a prepared `ModuleAnalyses` to one check without naming the
    /// bundle's module lifetime. The bundle is invariant in that lifetime,
    /// and callers rely on `TerminalCallableAnalysis` shortening its
    /// `'program` lifetime as the projection it replaced allowed.
    trait PreparedAnalyses: Send + Sync {
        fn check(&self, check: &mut dyn FnMut(&PreparedBundle<'_>) -> CheckResult) -> CheckResult;
    }

    impl PreparedAnalyses for PreparedBundle<'_> {
        fn check(&self, check: &mut dyn FnMut(&PreparedBundle<'_>) -> CheckResult) -> CheckResult {
            check(self)
        }
    }

    /// The analyses every check of `module` reads. A module that repeats a
    /// machine identity has no rows to project, so it is refused as the
    /// callable projection refuses it.
    fn module_analyses(module: &terminal_psi::TerminalModule) -> PreparedBundle<'_> {
        ModuleAnalyses::new(module).map_err(|error| {
            projection_error(module, CallableValuePreparationError::StorageFlow(error))
        })
    }

    fn project_callable_values<'analyses>(
        analyses: &'analyses ModuleAnalyses<'_>,
    ) -> Result<CallableValueView<'analyses>, TerminalInterpretError> {
        analyses
            .callable_values()
            .map_err(|error| projection_error(analyses.module(), error.clone()))
    }

    fn projection_error(
        module: &terminal_psi::TerminalModule,
        error: CallableValuePreparationError,
    ) -> TerminalInterpretError {
        if let Some(boundary) = error.missing_boundary(module) {
            TerminalInterpretError::VerifiedBoundaryMachineMissing(boundary)
        } else {
            TerminalInterpretError::ScalarApplicationEvaluation(error.in_module(module))
        }
    }

    fn boundary_implementations(
        program: &AdmittedTerminalProgram,
        installation: Option<&TerminalRuntimeSupplies>,
    ) -> Result<
        Vec<terminal_semantics::callable_values::CallableBoundaryImplementation>,
        TerminalInterpretError,
    > {
        let mut implementations = Vec::new();
        for (&boundary, supply) in installation.into_iter().flat_map(|value| &value.supplies) {
            let AdmittedBoundarySupply::CheckedProvider(machine) = *supply else {
                continue;
            };
            let declaration = program.verified_boundary_machine(&boundary)?;
            if !crate::embedding::program::interpreter_owns_boundary_execution(declaration) {
                implementations.push(
                    terminal_semantics::callable_values::CallableBoundaryImplementation {
                        boundary,
                        machine,
                    },
                );
            }
        }
        Ok(implementations)
    }

    /// The callable values with the installation's provider bodies applied
    /// as an overlay, refused as `with_boundary_implementations` refuses them.
    fn select_implementations<'values>(
        values: CallableValueView<'values>,
        implementations: &[terminal_semantics::callable_values::CallableBoundaryImplementation],
    ) -> Result<BoundCallableValues<'values>, TerminalInterpretError> {
        BoundCallableValues::new(values, implementations)
            .map_err(|reason| TerminalInterpretError::ScalarApplicationEvaluation(reason.into()))
    }

    pub(crate) fn check(
        program: &AdmittedTerminalProgram,
        installation: Option<&TerminalRuntimeSupplies>,
    ) -> Result<TerminalExecutionRequirements, TerminalInterpretError> {
        check_with_private_entry_ram(program, installation, &[], None, None)
    }

    pub(crate) fn check_with_private_entry_ram(
        program: &AdmittedTerminalProgram,
        installation: Option<&TerminalRuntimeSupplies>,
        private_entry_ram: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
        scalar_scope: Option<&psi_scalar_applications::ScalarScopeInputs>,
        analysis: Option<&TerminalCallableAnalysis<'_, '_>>,
    ) -> Result<TerminalExecutionRequirements, TerminalInterpretError> {
        check_with_import_paths(
            program,
            installation,
            private_entry_ram,
            scalar_scope,
            analysis,
            None,
        )
    }

    pub(crate) fn check_with_import_paths(
        program: &AdmittedTerminalProgram,
        installation: Option<&TerminalRuntimeSupplies>,
        private_entry_ram: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
        scalar_scope: Option<&psi_scalar_applications::ScalarScopeInputs>,
        analysis: Option<&TerminalCallableAnalysis<'_, '_>>,
        mut paths: Option<&mut TerminalImportPaths>,
    ) -> Result<TerminalExecutionRequirements, TerminalInterpretError> {
        let entry = program.resolve_entry(installation)?;
        if private_entry_ram.iter().any(|recipe| {
            installation
                .and_then(|supplies| supplies.target_layouts.as_deref())
                .is_none_or(|layouts| layouts != recipe.layouts())
                || program
                    .target_layouts
                    .as_deref()
                    .is_none_or(|layouts| layouts != recipe.layouts())
        }) {
            return Err(TerminalInterpretError::TargetLayoutSelectionIdentityMismatch);
        }
        if private_entry_ram.iter().any(|recipe| {
            recipe.terminal() != program.identity.semantic()
                || recipe.input().machine != entry
                || !program
                    .catalogs
                    .access
                    .access_view_inputs
                    .contains(recipe.input())
        }) {
            return Err(malformed());
        }
        let module = program.catalogs.as_ref().as_ref();
        match analysis {
            None => check_reach(
                program,
                installation,
                private_entry_ram,
                scalar_scope,
                entry,
                &module_analyses(module),
                None,
                paths,
            ),
            Some(analysis) => {
                if !std::ptr::eq(analysis.module, module) {
                    return Err(malformed());
                }
                analysis.analyses.check(&mut |analyses| {
                    check_reach(
                        program,
                        installation,
                        private_entry_ram,
                        scalar_scope,
                        entry,
                        analyses,
                        Some(&analysis.implementations),
                        paths.as_deref_mut(),
                    )
                })
            }
        }
    }

    /// Reached internal assembly returns use the installed target's ordinary calling
    /// convention. A boundary candidate must instead satisfy its own selected policy.
    fn check_assembly_return(
        program: &AdmittedTerminalProgram,
        machine: &terminal_psi::TerminalMachine,
        view: terminal_psi::AsmRegisterView,
        target: Option<&str>,
    ) -> Result<(), TerminalInterpretError> {
        use language_core::native_call::{NativeCallingConvention, target_platform};
        let reject = TerminalInterpretError::UnsupportedSemanticVariant;
        if !machine.structural_parameters.is_empty()
            || !machine.entry_claims.is_empty()
            || program
                .catalogs
                .interfaces
                .provider_candidates
                .iter()
                .any(|row| row.candidate == machine.id)
        {
            return Err(reject(
                "assembly return requires its selected boundary or structural calling plan",
            ));
        }
        let Some((architecture, format)) = target.and_then(target_platform) else {
            return Err(reject("assembly return requires a concrete native target"));
        };
        let convention = NativeCallingConvention::for_target(architecture, format);
        if !matches!(&machine.result, terminal_psi::TerminalMachineResult::Scalar(result)
            if matches!(result.scalar_type, semantic_vocabulary::ScalarType::Integer(integer)
                if !integer.is_address() && integer.bits() == Some(32)))
            || convention.integer_result_registers().first() != Some(&view.parent())
        {
            return Err(reject(
                "authored assembly register does not hold this calling convention's scalar result",
            ));
        }
        Ok(())
    }

    /// The requirements of everything `entry` reaches, read from the module's
    /// analyses. `prepared` holds the provider bodies a reused
    /// `TerminalCallableAnalysis` read for its own installation.
    fn check_reach(
        program: &AdmittedTerminalProgram,
        installation: Option<&TerminalRuntimeSupplies>,
        private_entry_ram: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
        scalar_scope: Option<&psi_scalar_applications::ScalarScopeInputs>,
        entry: semantic_vocabulary::MachineId,
        analyses: &PreparedBundle<'_>,
        prepared: Option<
            &Option<Vec<terminal_semantics::callable_values::CallableBoundaryImplementation>>,
        >,
        mut paths: Option<&mut TerminalImportPaths>,
    ) -> Result<TerminalExecutionRequirements, TerminalInterpretError> {
        let selected_target = installation
            .and_then(|supplies| supplies.target_machines.as_ref())
            .map(|selection| selection.target());
        let layout_target = program
            .target_layouts
            .as_ref()
            .map(|layouts| layouts.target());
        let target = selected_target.or(layout_target);
        let mut imports = BTreeSet::new();
        let mut missing_providers = BTreeSet::new();
        let mut installation_bound_call = false;
        let mut access_candidates = Vec::new();
        let mut external_completion = None;
        let mut external_demands = BTreeSet::new();
        let mut scalar_applications = BTreeSet::new();
        let declarations = program
            .structural_types()
            .values()
            .map(|declaration| (declaration.id, declaration))
            .collect::<std::collections::BTreeMap<_, _>>();
        let mut storage_roots = BTreeSet::new();
        // Refuse in the order a fresh projection fails: the module
        // projection, this installation's providers, then their application
        // to the projection.
        let analyses = analyses.as_ref().map_err(Clone::clone)?;
        let values = project_callable_values(analyses)?;
        let implementations = boundary_implementations(program, installation)?;
        if prepared.is_some_and(|prepared| prepared.as_ref() != Some(&implementations)) {
            return Err(malformed());
        }
        let bound = select_implementations(values, &implementations)?;
        let callable_values = bound.view();
        let mut callable_roots = BTreeSet::from([entry]);
        let mut callable_invocations = None;
        let mut pending = vec![entry];
        // Filled only while collecting witnesses. Each pending callee receives
        // the ordinal of the machine that scheduled it.
        let mut pending_parents = Vec::new();
        let mut visited = BTreeSet::new();
        while let Some(machine_id) = pending.pop() {
            let parent = pending_parents.pop();
            if !visited.insert(machine_id) {
                continue;
            }
            let ordinal = paths.as_deref_mut().map(|paths| {
                let index = paths.machines.len();
                paths.machines.push((machine_id, parent));
                index
            });
            let mut record_import = |boundary| {
                if imports.insert(boundary)
                    && let (Some(paths), Some(index)) = (paths.as_deref_mut(), ordinal)
                {
                    paths.imports.push((boundary, index));
                }
            };
            let machine = program.verified_machine(machine_id)?;
            if machine.declaration.is_some()
                && scalar_scope
                    .is_some_and(|scope| !scope.admits_machine(&program.catalogs, machine_id))
            {
                return Err(TerminalInterpretError::ScalarApplicationEvaluation(
                "execution reaches an authored body outside the completed scalar application closure".into(),
            ));
            }
            storage_roots.extend(
                machine
                    .structural_parameters
                    .iter()
                    .map(|parameter| parameter.structural_type),
            );
            let requirement = machine.assembly_target_requirement;
            if requirement != terminal_psi::RegisterTargetApplicability::Any
                && (selected_target
                    .zip(layout_target)
                    .is_some_and(|(a, b)| a != b)
                    || target.is_none_or(|target| !requirement.accepts_target_name(target)))
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "assembly catalog target requirement is not established by the target environment",
                ));
            }
            // `TerminalMachine::block` scans the machine's blocks, so this walk
            // over every reachable block finds each one through a sorted index.
            let mut block_positions = machine
                .blocks
                .iter()
                .enumerate()
                .map(|(position, block)| (block.id, position))
                .collect::<Vec<_>>();
            block_positions.sort_unstable();
            let mut blocks = vec![machine.entry];
            let mut visited_blocks = vec![false; machine.blocks.len()];
            while let Some(block_id) = blocks.pop() {
                // The first block with this id, as `TerminalMachine::block` finds it.
                let first = block_positions.partition_point(|(id, _)| *id < block_id);
                let position = block_positions
                    .get(first)
                    .filter(|(id, _)| *id == block_id)
                    .map(|(_, position)| *position)
                    .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
                if std::mem::replace(&mut visited_blocks[position], true) {
                    continue;
                }
                let block = &machine.blocks[position];
                if let Some(terminal_psi::AssemblyExitConstraint::ScalarReturn(view)) =
                    block.assembly_exit
                {
                    check_assembly_return(program, machine, view, target)?;
                }
                storage_roots.extend(
                    block
                        .structural_parameters
                        .iter()
                        .map(|parameter| parameter.structural_type),
                );
                for (operation_index, operation) in block.operations.iter().enumerate() {
                    storage_roots.extend(
                        operation
                            .result
                            .structural()
                            .map(|result| result.structural_type),
                    );
                    for (storage, _) in operation.kind.storage_uses() {
                        terminal_semantics::storage_operand_dependencies(
                            machine,
                            &declarations,
                            storage,
                            &mut storage_roots,
                            |_| true,
                        )
                        .map_err(TerminalInterpretError::ScalarApplicationEvaluation)?;
                    }
                    if let OperationKind::ReadScalarApplication { application } = operation.kind {
                        scalar_applications.insert(application);
                    }
                    let callee = match &operation.kind {
                        OperationKind::BorrowAt { .. } => {
                            return Err(native_address_borrow_error(
                                program, machine_id, operation,
                            ));
                        }
                        OperationKind::EstablishNativeCodeLayout { machine } => {
                            if installation
                                .and_then(|supplies| supplies.native_code_layouts.as_ref())
                                .and_then(|layouts| layouts.layout(*machine))
                                .is_none()
                            {
                                return Err(TerminalInterpretError::UnsupportedCapability(
                                    TerminalUnsupportedCapability::NativeCodeLayout {
                                        machine: *machine,
                                    },
                                ));
                            }
                            None
                        }
                        OperationKind::RegisterAccess {
                            service: Some(_),
                            event: terminal_psi::RegisterAccessEvent::PortWrite { .. },
                        } => None,
                        OperationKind::RegisterAccess {
                            event:
                                terminal_psi::RegisterAccessEvent::Read {
                                    register: terminal_psi::SystemRegister::Rflags,
                                }
                                | terminal_psi::RegisterAccessEvent::Write {
                                    register: terminal_psi::SystemRegister::Rflags,
                                    ..
                                },
                            ..
                        } if installation.is_some_and(|supplies| supplies.x86_flags.is_some()) => {
                            None
                        }
                        OperationKind::RegisterAccess {
                            event: terminal_psi::RegisterAccessEvent::MemoryFence { kind },
                            ..
                        } if installation
                            .and_then(|supplies| supplies.memory_ordering)
                            .is_some_and(|model| model.supports(*kind)) =>
                        {
                            None
                        }
                        OperationKind::RegisterAccess {
                            event: terminal_psi::RegisterAccessEvent::Read { register },
                            ..
                        } if installation
                            .and_then(|supplies| supplies.processor_state.as_ref())
                            .is_some_and(|model| model.supports_system_read(*register)) =>
                        {
                            None
                        }
                        OperationKind::RegisterAccess {
                            event: terminal_psi::RegisterAccessEvent::Write { register, .. },
                            ..
                        } if installation
                            .and_then(|supplies| supplies.processor_state.as_ref())
                            .is_some_and(|model| model.supports_system_write(*register)) =>
                        {
                            None
                        }
                        OperationKind::RegisterAccess {
                            event: terminal_psi::RegisterAccessEvent::InterruptControl { .. },
                            ..
                        } if installation.is_some_and(|supplies| {
                            supplies.x86_flags.is_some()
                                && supplies
                                    .processor_state
                                    .as_ref()
                                    .is_some_and(|model| model.supports_interrupt_control())
                        }) =>
                        {
                            None
                        }
                        OperationKind::RegisterAccess {
                            event:
                                terminal_psi::RegisterAccessEvent::ModelSpecificRead { .. }
                                | terminal_psi::RegisterAccessEvent::ModelSpecificWrite { .. },
                            ..
                        } if installation
                            .and_then(|supplies| supplies.processor_state.as_ref())
                            .is_some_and(|model| model.supports_msrs()) =>
                        {
                            None
                        }
                        OperationKind::RegisterAccess {
                            event: terminal_psi::RegisterAccessEvent::PortRead { .. },
                            ..
                        } if installation
                            .and_then(|supplies| supplies.processor_state.as_ref())
                            .is_some_and(|model| model.supports_port_read()) =>
                        {
                            None
                        }
                        OperationKind::ActivateTaskRegister { .. }
                            if installation.is_some_and(|supplies| {
                                supplies.x86_flags.is_some()
                                    && supplies
                                        .processor_state
                                        .as_ref()
                                        .is_some_and(|model| model.supports_descriptor_tables())
                            }) =>
                        {
                            None
                        }
                        OperationKind::ActivateTaskRegister { .. } => {
                            return Err(TerminalInterpretError::UnsupportedCapability(
                            crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                                operation: terminal_psi::RegisterOperation::TaskRegisterActivate,
                            },
                        ));
                        }
                        OperationKind::ReadTaskRegister { .. }
                            if installation
                                .and_then(|supplies| supplies.processor_state.as_ref())
                                .is_some_and(|model| model.supports_descriptor_tables()) =>
                        {
                            None
                        }
                        OperationKind::ReadTaskRegister { .. } => {
                            return Err(TerminalInterpretError::UnsupportedCapability(
                            crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                                operation: terminal_psi::RegisterOperation::TaskRegisterRead,
                            },
                        ));
                        }
                        OperationKind::ReloadSegmentDescriptors { kind, .. }
                            if installation.is_some_and(|supplies| {
                                supplies.x86_flags.is_some()
                                    && supplies.processor_state.as_ref().is_some_and(|model| {
                                        model.supports_descriptor_tables()
                                            && (*kind != terminal_psi::SegmentReload::Code
                                                || model.supports_system_read(
                                                    terminal_psi::SystemRegister::Control(
                                                        language_core::inline_assembly::AsmControlRegister::Cr4,
                                                    ),
                                                ))
                                    })
                            }) =>
                        {
                            None
                        }
                        OperationKind::ReloadSegmentDescriptors { kind, .. } => {
                            return Err(TerminalInterpretError::UnsupportedCapability(
                            crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess { operation: terminal_psi::RegisterOperation::SegmentReload(*kind) }));
                        }
                        OperationKind::ReadSegmentSelector { .. }
                            if installation
                                .and_then(|supplies| supplies.processor_state.as_ref())
                                .is_some_and(|model| model.supports_descriptor_tables()) =>
                        {
                            None
                        }
                        OperationKind::ReadSegmentSelector { register, .. } => {
                            return Err(TerminalInterpretError::UnsupportedCapability(
                            crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess { operation: terminal_psi::RegisterOperation::SegmentRead(*register) }));
                        }
                        OperationKind::GlobalDescriptorTable { .. }
                            if installation
                                .and_then(|supplies| supplies.processor_state.as_ref())
                                .is_some_and(|model| model.supports_descriptor_tables()) =>
                        {
                            None
                        }
                        OperationKind::GlobalDescriptorTable { operation, .. } => {
                            return Err(TerminalInterpretError::UnsupportedCapability(
                            crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                                operation: terminal_psi::RegisterOperation::GlobalDescriptorTable(*operation),
                            },
                        ));
                        }
                        OperationKind::RegisterAccess { event, .. } => {
                            return Err(TerminalInterpretError::UnsupportedCapability(
                                TerminalUnsupportedCapability::RegisterAccess {
                                    operation: event.operation(),
                                },
                            ));
                        }
                        OperationKind::CallMachine { .. } => {
                            if callable_invocations.is_none() {
                                callable_invocations = Some(
                                    terminal_semantics::callable_values::reachable_callable_invocations(
                                        callable_values, callable_roots.iter().copied(),
                                    ).map_err(|reason| TerminalInterpretError::ScalarApplicationEvaluation(reason.into()))?,
                                );
                            }
                            let Some(invocation) = callable_values
                                .checked_operation(
                                    callable_invocations.as_ref().ok_or_else(malformed)?,
                                    machine_id,
                                    operation.id,
                                )
                                .map_err(|reason| {
                                    TerminalInterpretError::ScalarApplicationEvaluation(
                                        reason.into(),
                                    )
                                })?
                            else {
                                continue;
                            };
                            let terminal_semantics::callable_values::ReachedCallableTarget::Callable(values) = &invocation.target else {
                                return Err(malformed());
                            };
                            if !values.is_resolved() {
                                return Err(TerminalInterpretError::ScalarApplicationEvaluation(
                                    "execution capabilities require the actual callable inputs for this entry".into(),
                                ));
                            }
                            for descriptor in &values.descriptors {
                                let selected = program
                                    .catalogs
                                    .execution
                                    .callables
                                    .descriptor(*descriptor)
                                    .ok_or_else(malformed)?;
                                pending.push(selected.machine);
                            }
                            None
                        }
                        OperationKind::CallDynamic {
                            interface, slot, ..
                        } => {
                            let catalog = &program.catalogs.execution.dynamic_dispatch;
                            let slot_index = usize::try_from(*slot).map_err(|_| malformed())?;
                            if catalog
                                .interface(*interface)
                                .and_then(|interface| interface.slots.get(slot_index))
                                .is_none()
                            {
                                return Err(malformed());
                            }
                            for table in &catalog.tables {
                                if table.interface == *interface {
                                    let row = table.rows.get(slot_index).ok_or_else(malformed)?;
                                    if let Some(target) = row {
                                        if callable_roots.insert(*target) {
                                            callable_invocations = None;
                                        }
                                        pending.push(*target);
                                    }
                                }
                            }
                            None
                        }
                        OperationKind::BoundaryCall { boundary, .. } => {
                            let declaration = program.verified_boundary_machine(boundary)?;
                            installation_bound_call |=
                                declaration.service_reach_is_installation_bound;
                            if crate::embedding::program::interpreter_owns_boundary_execution(
                                declaration,
                            ) {
                                continue;
                            }
                            if let BoundaryCompletion::External(kind) = declaration.completion {
                                if external_completion.is_none_or(|(found, _)| *boundary < found) {
                                    external_completion = Some((*boundary, kind));
                                }
                                continue;
                            }
                            if installation
                                .and_then(|installation| installation.supplies.get(boundary))
                                .is_none()
                                && let OperationKind::BoundaryCall {
                                    structural_arguments,
                                    ..
                                } = &operation.kind
                            {
                                access_candidates.push((
                                    machine_id,
                                    (
                                        block.id,
                                        u32::try_from(operation_index)
                                            .map_err(|_| crate::boundary::errors::malformed())?,
                                    ),
                                    *boundary,
                                    structural_arguments.clone(),
                                ));
                            }
                            match installation
                                .and_then(|installation| installation.supplies.get(boundary))
                            {
                                Some(AdmittedBoundarySupply::ExternalCompletion) => {
                                    return Err(malformed());
                                }
                                Some(AdmittedBoundarySupply::CheckedProvider(selected)) => {
                                    Some(*selected)
                                }
                                Some(
                                    AdmittedBoundarySupply::HostImport
                                    | AdmittedBoundarySupply::DeferredComponent
                                    | AdmittedBoundarySupply::ComponentProvider { .. },
                                ) => {
                                    record_import(*boundary);
                                    None
                                }
                                None if declaration.service_reach_is_installation_bound
                                    || program.has_provider(boundary) =>
                                {
                                    missing_providers.insert(*boundary);
                                    None
                                }
                                None => {
                                    record_import(*boundary);
                                    None
                                }
                            }
                        }
                        kind => kind.direct_callee(),
                    };
                    if let Some(callee) = callee {
                        pending.push(callee);
                    }
                }
                for storage in block.terminator.storage_uses() {
                    terminal_semantics::storage_operand_dependencies(
                        machine,
                        &declarations,
                        storage.into(),
                        &mut storage_roots,
                        |_| true,
                    )
                    .map_err(TerminalInterpretError::ScalarApplicationEvaluation)?;
                }
                match &block.terminator {
                    Terminator::InvokeNoNormal { callee, .. } => pending.push(*callee),
                    Terminator::ExternalCompletion { boundary, kind, .. } => {
                        let callee = crate::engine::calls::boundary_calls::completion_callee(
                            program,
                            installation
                                .and_then(|row| row.supplies.get(boundary))
                                .copied(),
                            *boundary,
                        )?;
                        if let Some(callee) = callee {
                            pending.push(callee);
                        } else {
                            external_demands.insert(TerminalExternalCompletionDemand {
                                boundary: program
                                    .verified_boundary_machine(boundary)?
                                    .external_completion_requirement(),
                                kind: *kind,
                            });
                        }
                    }
                    Terminator::Jump { target, .. } => blocks.push(*target),
                    Terminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        blocks.extend([when_true.target, when_false.target]);
                    }
                    Terminator::StructuralCase { cases, .. } => {
                        blocks.extend(cases.iter().map(|edge| edge.target))
                    }
                    _ => {}
                }
                pending.extend(
                    block
                        .terminator
                        .cleanup_rosters()
                        .flat_map(|(_, actions)| actions)
                        .filter_map(|action| action.invoked_machine()),
                );
            }
            if let Some(index) = ordinal {
                pending_parents.resize(pending.len(), index);
            }
        }
        if let Some(paths) = paths {
            paths
                .imports
                .sort_unstable_by_key(|&(boundary, _)| boundary);
        }
        if !access_candidates.is_empty() {
            let selected_calls: Vec<_> = installation
                .into_iter()
                .flat_map(|row| row.supplies.iter())
                .filter_map(|(&boundary, supply)| match supply {
                    AdmittedBoundarySupply::CheckedProvider(machine) => Some((boundary, *machine)),
                    _ => None,
                })
                .collect();
            let graph = terminal_access_origin_graph(&program.catalogs, &selected_calls);
            if let Some(graph) = graph {
                let mut origins =
                    AccessRamOriginAnalysis::new(&program.catalogs, &graph, &visited, entry)
                        .with_private_entry_roots(
                            private_entry_ram
                                .iter()
                                .map(|recipe| recipe.input().clone()),
                        );
                let mut internally_bound = BTreeSet::new();
                let mut unresolved = BTreeSet::new();
                for (machine, position, boundary, arguments) in access_candidates {
                    let formations =
                        origins.boundary_formations(machine, position, boundary, &arguments);
                    if formations.is_some() {
                        internally_bound.insert(boundary);
                    } else {
                        unresolved.insert(boundary);
                    }
                }
                for boundary in internally_bound.difference(&unresolved) {
                    missing_providers.remove(boundary);
                    imports.remove(boundary);
                }
            }
        }
        if let Some((boundary, kind)) = external_completion {
            return Err(TerminalInterpretError::UnsupportedCapability(
                TerminalUnsupportedCapability::ExternalCompletionInvocation { boundary, kind },
            ));
        }
        scalar_applications.extend(
            terminal_semantics::inline_storage_extent_dependencies(storage_roots, &declarations)
                .map_err(TerminalInterpretError::ScalarApplicationEvaluation)?,
        );
        let catalog = &program.catalogs.scalars.scalar_applications;
        let mut scalar_entry_conditions = Vec::new();
        for (position, declaration) in catalog.declarations().iter().enumerate() {
            let terminal_psi::ScalarApplication::Evaluate { entry, .. } = declaration else {
                continue;
            };
            let terminal_psi::TargetMachineCallable::Machine(machine) = entry else {
                continue;
            };
            if !visited.contains(machine) {
                continue;
            }
            let application = u64::try_from(position)
                .ok()
                .and_then(|position| position.checked_add(1))
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or(malformed())?;
            let subject = terminal_psi::ScalarConditionSubject::Application(application);
            if catalog.conditions.contains_subject(subject) {
                scalar_entry_conditions.push(application);
            }
        }
        if installation_bound_call && missing_providers.is_empty() {
            let calls = installation
                .into_iter()
                .flat_map(|installation| &installation.supplies)
                .filter_map(|(&boundary, supply)| match supply {
                    AdmittedBoundarySupply::CheckedProvider(machine) => Some((boundary, *machine)),
                    _ => None,
                });
            analyses
                .calls()
                .with_boundary_calls(calls)
                .and_then(|graph| graph.validate_installed_service_reach(entry))
                .map_err(TerminalInterpretError::InstallationServiceReach)?;
        }
        Ok(TerminalExecutionRequirements {
            imports: imports.into_iter().collect(),
            missing_providers: missing_providers.into_iter().collect(),
            external_completions: external_demands.into_iter().collect(),
            scalar_applications: scalar_applications.into_iter().collect(),
            scalar_entry_conditions,
        })
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use semantic_vocabulary::{
            BlockId, EdgeId, MachineId, OperationId, PlaceId, StructuralTypeId,
        };
        use std::collections::BTreeMap;
        use terminal_psi::{
            Block, BoundaryCompletion, MachineContract, NominalDeclarationIdentity, Operation,
            OperationResult, OwnedCleanupInvocation, StructuralAccess, StructuralArgument,
            StructuralMultiplicity, StructuralReferenceResultSource, StructuralResultDeclaration,
            TerminalAffineCleanupAction, TerminalDynamicSlot, TerminalMachine,
            TerminalMachineResult, TerminalModule,
        };
        fn machine(selected_origins: usize, operations: Vec<OperationKind>) -> TerminalMachine {
            let result = if selected_origins == 0 {
                TerminalMachineResult::Unit
            } else {
                TerminalMachineResult::Structural(StructuralResultDeclaration {
                    place: PlaceId::new(1).unwrap(),
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    multiplicity: StructuralMultiplicity::Affine,
                    qualifications: Default::default(),
                    projected_qualifications: Vec::new(),
                    reference_sources: vec![StructuralReferenceResultSource {
                        path: Vec::new(),
                        sources: (1..=selected_origins)
                            .map(|index| StructuralArgument {
                                place: PlaceId::new(index as u64).unwrap(),
                                path: Vec::new(),
                                access: StructuralAccess::MutableBorrow,
                            })
                            .map(Into::into)
                            .collect(),
                    }],
                })
            };
            let block_id = BlockId::new(1).unwrap();
            let block = Block {
                assembly_exit: None,
                id: block_id,
                parameters: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations: operations
                    .into_iter()
                    .enumerate()
                    .map(|(index, kind)| Operation {
                        static_reach_binding: None,
                        required_contract: None,
                        suspension_crossing: None,
                        id: OperationId::new(index as u64 + 1).unwrap(),
                        result: OperationResult::Unit,
                        kind,
                    })
                    .collect(),
                terminator: if selected_origins > 0 {
                    Terminator::ReturnStructural {
                        edge: EdgeId::new(1).unwrap(),
                        source: PlaceId::new(1).unwrap(),
                        returned_claims: Vec::new(),
                        cleanup_actions: Vec::new(),
                    }
                } else {
                    Terminator::ReturnUnit {
                        edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    }
                },
            };
            TerminalMachine {
                assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
                id: MachineId::new(1).unwrap(),
                attachment: None,
                structural_places: if selected_origins > 0 {
                    vec![terminal_psi::StructuralPlaceDeclaration {
                        id: PlaceId::new(1).unwrap(),
                        kind: semantic_vocabulary::StructuralPlaceKind::Result,
                    }]
                } else {
                    Vec::new()
                },
                call_formations: Vec::new(),
                block_entry_claims: Vec::new(),
                loan_completions: Vec::new(),
                entry: block_id,
                blocks: vec![block],
                ranked_scc: None,
                content_identity_reshuffles: Vec::new(),
                content_partition_compositions: Vec::new(),
                contract: terminal_psi::MachineContract {
                    selected_application: None,
                    declaration: None,
                    parameters: Vec::new(),
                    parameter_order: Vec::new(),
                    structural_parameters: Vec::new(),
                    entry_claims: Vec::new(),
                    content_entry_claims: Vec::new(),
                    result,
                    declared_service_reach: None,
                    closed_reach_application: None,
                    published_synchronous_entries: Vec::new(),
                    published_service_ceiling: Vec::new(),
                    ..MachineContract::empty(semantic_vocabulary::ContractId::new(1).unwrap())
                },
            }
        }

        fn program() -> AdmittedTerminalProgram<'static> {
            let entry = MachineId::new(1).unwrap();
            let mut module = TerminalModule::for_entry(entry);
            let declaration = |id, shape| terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id: StructuralTypeId::new(id).unwrap(),
                identity: terminal_psi::TerminalIdentityIndex(0),
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                nominal_cleanup: None,
                shape,
                scalar_restriction: None,
            };
            module.types.structural_types = vec![
                declaration(
                    1,
                    terminal_psi::StructuralTypeShape::Reference {
                        referent: StructuralTypeId::new(2).unwrap(),
                        access: StructuralAccess::MutableBorrow,
                    },
                ),
                declaration(
                    2,
                    terminal_psi::StructuralTypeShape::PrimitiveScalar(
                        semantic_vocabulary::ScalarType::Boolean,
                    ),
                ),
            ];
            module.machines.push(machine(0, Vec::new()));
            let identity = terminal_codec::terminal_psi_identity(&module).unwrap();
            let mut program = AdmittedTerminalProgram::new(
                terminal_codec::TerminalExecutionIdentity::portable(identity),
                std::sync::Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
                None,
                None,
            );
            set_machine(&mut program, entry, machine(1, Vec::new()));
            let boundary = BoundaryMachineId::new(1).unwrap();
            let catalogs = program.fixture_module_mut();
            let declaration = boundary_declaration(catalogs, boundary);
            catalogs.interfaces.boundary_machines.push(declaration);
            program
        }

        fn set_machine(
            program: &mut AdmittedTerminalProgram<'_>,
            identity: MachineId,
            mut machine: TerminalMachine,
        ) {
            machine.id = identity;
            let machines = &mut program.fixture_module_mut().machines;
            match machines.binary_search_by_key(&identity, |machine| machine.id) {
                Ok(position) => machines[position] = machine,
                Err(position) => machines.insert(position, machine),
            }
        }

        macro_rules! set {
            ($program:expr => $identity:expr => $machine:expr) => {
                set_machine($program, $identity, $machine)
            };
        }

        fn intern_identity(
            catalogs: &mut terminal_psi::TerminalModule,
            text: &str,
        ) -> terminal_psi::TerminalIdentityIndex {
            let mut builder = std::mem::take(&mut catalogs.identities).into_builder();
            let index = builder.intern(text);
            catalogs.identities = builder.snapshot();
            index
        }

        #[test]
        fn rflags_write_requires_a_present_unsigned_64_bit_image() {
            use crate::engine::execution::TerminalExecution;
            use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ValueId};

            struct NoEffects;
            impl crate::TerminalEffectHandler for NoEffects {
                fn handle_effect(
                    &mut self,
                    _: &crate::TerminalEffect,
                ) -> Result<(), crate::TerminalEffectRejection> {
                    panic!("register writes do not call a host effect")
                }
            }

            let operand = ValueId::new(1).unwrap();
            let uint = |width| IntegerType::new(IntegerSign::Unsigned, width).unwrap();
            let integer = |width, value| crate::TerminalScalarValue::Integer {
                scalar_type: uint(width),
                value: IntegerValue::Unsigned(value),
            };
            let mut program = program();
            let write = OperationKind::RegisterAccess {
                service: Some(semantic_vocabulary::ServiceId::new(1).unwrap()),
                event: terminal_psi::RegisterAccessEvent::Write {
                    register: terminal_psi::SystemRegister::Rflags,
                    value: operand,
                },
            };
            set_machine(
                &mut program,
                MachineId::new(1).unwrap(),
                machine(0, vec![write]),
            );
            let program = std::sync::Arc::new(program);
            for (input, expected) in [
                (Some(integer(64, 1)), Some(0x203)),
                (Some(integer(64, 0)), Some(0x202)),
                (None, None),
                (Some(crate::TerminalScalarValue::Boolean(true)), None),
                (Some(integer(32, 1)), None),
                (Some(integer(64, 1u128 << 64)), None),
            ] {
                let mut execution = TerminalExecution::start_with_program(
                    program.clone(),
                    &[],
                    Default::default(),
                    None,
                    None,
                )
                .unwrap();
                execution.x86_flags = Some(crate::TerminalX86FlagsEnvironment::new(0x202).unwrap());
                if let Some(input) = input.clone() {
                    execution.values.insert(operand, input).unwrap();
                }
                let result = execution.resume(
                    &mut terminal_work::WorkMeter::with_budget(100),
                    &mut NoEffects,
                );
                assert_eq!(
                    result.is_ok(),
                    expected.is_some(),
                    "input {input:?}, result {result:?}"
                );
                assert_eq!(
                    execution.x86_flags.unwrap().snapshot(),
                    expected.unwrap_or(0x202)
                );
            }
        }

        #[test]
        fn processor_state_serves_system_control_registers_msrs_ports_and_interrupt_control() {
            use crate::engine::execution::TerminalExecution;
            use language_core::inline_assembly::{AsmControlRegister, AsmInterruptControlKind};
            use semantic_vocabulary::{
                IntegerSign, IntegerType, IntegerValue, OperationId, ScalarType, ValueId,
            };
            use terminal_psi::{Operation, OperationResult, RegisterAccessEvent, SystemRegister};

            struct NoEffects;
            impl crate::TerminalEffectHandler for NoEffects {
                fn handle_effect(
                    &mut self,
                    _: &crate::TerminalEffect,
                ) -> Result<(), crate::TerminalEffectRejection> {
                    Ok(())
                }
            }

            let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
            let u16_ty = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
            let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
            let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
            let service = Some(semantic_vocabulary::ServiceId::new(1).unwrap());

            // Target-mismatch & RFLAGS rejection on environment construction.
            assert!(
                crate::TerminalProcessorStateEnvironment::x86_64()
                    .with_system_register(SystemRegister::SctlrEl1, 0)
                    .is_err()
            );
            assert!(
                crate::TerminalProcessorStateEnvironment::x86_64()
                    .with_system_register(SystemRegister::Rflags, 0x202)
                    .is_err()
            );
            assert!(
                crate::TerminalProcessorStateEnvironment::aarch64()
                    .with_system_register(SystemRegister::Control(AsmControlRegister::Cr0), 0)
                    .is_err()
            );
            assert!(
                crate::TerminalProcessorStateEnvironment::aarch64()
                    .with_descriptor_tables(crate::TerminalDescriptorTableState::default())
                    .is_err()
            );

            // Build a small x86-64 program exercising CR0 read/write, CR2 read,
            // MSR read/write, port read, and cli/sti.
            let v_cr0_before = ValueId::new(1).unwrap();
            let v_cr0_new = ValueId::new(2).unwrap();
            let v_cr2 = ValueId::new(3).unwrap();
            let v_msr_idx = ValueId::new(4).unwrap();
            let v_msr_before = ValueId::new(5).unwrap();
            let v_msr_new = ValueId::new(6).unwrap();
            let v_port = ValueId::new(7).unwrap();
            let v_port_byte = ValueId::new(8).unwrap();

            let scalar_op = |id, kind, result_id, ty| Operation {
                id: OperationId::new(id).unwrap(),
                kind,
                result: OperationResult::Scalar(terminal_psi::ValueDeclaration {
                    id: result_id,
                    scalar_type: ScalarType::Integer(ty),
                    qualifications: Default::default(),
                }),
                required_contract: None,
                static_reach_binding: None,
                suspension_crossing: None,
            };
            let unit_op = |id, kind| Operation {
                id: OperationId::new(id).unwrap(),
                kind,
                result: OperationResult::Unit,
                required_contract: None,
                static_reach_binding: None,
                suspension_crossing: None,
            };

            let ops = vec![
                scalar_op(
                    1,
                    OperationKind::RegisterAccess {
                        service,
                        event: RegisterAccessEvent::Read {
                            register: SystemRegister::Control(AsmControlRegister::Cr0),
                        },
                    },
                    v_cr0_before,
                    u64_ty,
                ),
                unit_op(
                    2,
                    OperationKind::RegisterAccess {
                        service,
                        event: RegisterAccessEvent::Write {
                            register: SystemRegister::Control(AsmControlRegister::Cr0),
                            value: v_cr0_new,
                        },
                    },
                ),
                scalar_op(
                    3,
                    OperationKind::RegisterAccess {
                        service,
                        event: RegisterAccessEvent::Read {
                            register: SystemRegister::Control(AsmControlRegister::Cr2),
                        },
                    },
                    v_cr2,
                    u64_ty,
                ),
                scalar_op(
                    4,
                    OperationKind::RegisterAccess {
                        service,
                        event: RegisterAccessEvent::ModelSpecificRead { index: v_msr_idx },
                    },
                    v_msr_before,
                    u64_ty,
                ),
                unit_op(
                    5,
                    OperationKind::RegisterAccess {
                        service,
                        event: RegisterAccessEvent::ModelSpecificWrite {
                            index: v_msr_idx,
                            value: v_msr_new,
                        },
                    },
                ),
                scalar_op(
                    6,
                    OperationKind::RegisterAccess {
                        service,
                        event: RegisterAccessEvent::PortRead { port: v_port },
                    },
                    v_port_byte,
                    u8_ty,
                ),
                unit_op(
                    7,
                    OperationKind::RegisterAccess {
                        service,
                        event: RegisterAccessEvent::InterruptControl {
                            kind: AsmInterruptControlKind::Disable,
                        },
                    },
                ),
            ];

            let mut prog = program();
            let mut m = machine(0, Vec::new());
            m.blocks[0].operations = ops;
            set_machine(&mut prog, MachineId::new(1).unwrap(), m);

            // Without processor_state, preflight explicitly rejects.
            assert!(matches!(
                check(&prog, None),
                Err(TerminalInterpretError::UnsupportedCapability(
                    TerminalUnsupportedCapability::RegisterAccess {
                        operation: terminal_psi::RegisterOperation::SystemRead(
                            SystemRegister::Control(AsmControlRegister::Cr0)
                        )
                    }
                ))
            ));

            // With processor_state missing Cr2, preflight explicitly rejects Cr2 (no fabricated zero).
            let partial_state = crate::TerminalProcessorStateEnvironment::x86_64()
                .with_system_register(
                    SystemRegister::Control(AsmControlRegister::Cr0),
                    0x8005_0033,
                )
                .unwrap();
            let partial_supplies = TerminalRuntimeSupplies {
                provider_selections: None,
                x86_flags: Some(crate::TerminalX86FlagsEnvironment::new(0x202).unwrap()),
                memory_ordering: None,
                processor_state: Some(partial_state),
                code_identity: prog.identity.clone(),
                entry: None,
                supplies: BTreeMap::new(),
                folded_constant_target: None,
                target_machines: None,
                target_layouts: None,
                native_code_layouts: None,
            };
            assert!(matches!(
                check(&prog, Some(&partial_supplies)),
                Err(TerminalInterpretError::UnsupportedCapability(
                    TerminalUnsupportedCapability::RegisterAccess {
                        operation: terminal_psi::RegisterOperation::SystemRead(
                            SystemRegister::Control(AsmControlRegister::Cr2)
                        )
                    }
                ))
            ));

            // Full modeled state admits and executes all operations cleanly.
            let full_state = crate::TerminalProcessorStateEnvironment::x86_64()
                .with_system_register(
                    SystemRegister::Control(AsmControlRegister::Cr0),
                    0x8005_0033,
                )
                .unwrap()
                .with_system_register(
                    SystemRegister::Control(AsmControlRegister::Cr2),
                    0xdead_beef,
                )
                .unwrap()
                .with_model_specific_register(0xc000_0080, 0x0501)
                .unwrap()
                .with_port_input(0x64, 0x1c)
                .unwrap()
                .with_interrupt_control()
                .unwrap();
            let full_supplies = TerminalRuntimeSupplies {
                provider_selections: None,
                x86_flags: Some(crate::TerminalX86FlagsEnvironment::new(0x202).unwrap()),
                memory_ordering: None,
                processor_state: Some(full_state),
                code_identity: prog.identity.clone(),
                entry: None,
                supplies: BTreeMap::new(),
                folded_constant_target: None,
                target_machines: None,
                target_layouts: None,
                native_code_layouts: None,
            };
            check(&prog, Some(&full_supplies)).unwrap();

            let prog = std::sync::Arc::new(prog);
            let mut execution = TerminalExecution::start_with_program(
                prog,
                &[],
                Default::default(),
                Some(&full_supplies),
                None,
            )
            .unwrap();
            execution
                .values
                .insert(
                    v_cr0_new,
                    crate::TerminalScalarValue::Integer {
                        scalar_type: u64_ty,
                        value: IntegerValue::Unsigned(0x8005_003b),
                    },
                )
                .unwrap();
            execution
                .values
                .insert(
                    v_msr_idx,
                    crate::TerminalScalarValue::Integer {
                        scalar_type: u32_ty,
                        value: IntegerValue::Unsigned(0xc000_0080),
                    },
                )
                .unwrap();
            execution
                .values
                .insert(
                    v_msr_new,
                    crate::TerminalScalarValue::Integer {
                        scalar_type: u64_ty,
                        value: IntegerValue::Unsigned(0x0d01),
                    },
                )
                .unwrap();
            execution
                .values
                .insert(
                    v_port,
                    crate::TerminalScalarValue::Integer {
                        scalar_type: u16_ty,
                        value: IntegerValue::Unsigned(0x64),
                    },
                )
                .unwrap();
            let status = execution
                .resume(
                    &mut terminal_work::WorkMeter::with_budget(100),
                    &mut NoEffects,
                )
                .unwrap();
            assert!(matches!(
                status,
                crate::TerminalExecutionStatus::Complete(_)
            ));
            let state = execution.processor_state().unwrap();
            assert_eq!(
                state.system_register(SystemRegister::Control(AsmControlRegister::Cr0)),
                Some(0x8005_003b)
            );
            assert_eq!(
                state.system_register(SystemRegister::Control(AsmControlRegister::Cr2)),
                Some(0xdead_beef)
            );
            assert_eq!(state.model_specific_register(0xc000_0080), Some(0x0d01));
            // `cli` cleared IF (0x200) from 0x202 -> 0x002.
            assert_eq!(execution.x86_flags().unwrap().snapshot(), 0x002);
        }

        #[test]
        fn processor_state_serves_descriptor_tables_segments_and_task_register() {
            use crate::engine::execution::TerminalExecution;
            use language_core::inline_assembly::AsmControlRegister;
            use semantic_vocabulary::{
                IntegerSign, IntegerType, IntegerValue, OperationId, ScalarType, ValueId,
            };
            use terminal_psi::{
                GlobalDescriptorTableOperation, Operation, OperationResult, SegmentRegister,
                SegmentReload, SystemRegister,
            };

            struct NoEffects;
            impl crate::TerminalEffectHandler for NoEffects {
                fn handle_effect(
                    &mut self,
                    _: &crate::TerminalEffect,
                ) -> Result<(), crate::TerminalEffectRejection> {
                    Ok(())
                }
            }

            let u16_ty = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
            let service = semantic_vocabulary::ServiceId::new(1).unwrap();
            let v_tr = ValueId::new(1).unwrap();
            let v_cs = ValueId::new(2).unwrap();
            let v_ds = ValueId::new(3).unwrap();

            let scalar_op = |id, kind, result_id| Operation {
                id: OperationId::new(id).unwrap(),
                kind,
                result: OperationResult::Scalar(terminal_psi::ValueDeclaration {
                    id: result_id,
                    scalar_type: ScalarType::Integer(u16_ty),
                    qualifications: Default::default(),
                }),
                required_contract: None,
                static_reach_binding: None,
                suspension_crossing: None,
            };

            let mut prog = program();
            let mut m = machine(0, Vec::new());
            m.blocks[0].operations = vec![
                scalar_op(1, OperationKind::ReadTaskRegister { service }, v_tr),
                scalar_op(
                    2,
                    OperationKind::ReadSegmentSelector {
                        service,
                        register: SegmentRegister::Code,
                    },
                    v_cs,
                ),
                scalar_op(
                    3,
                    OperationKind::ReadSegmentSelector {
                        service,
                        register: SegmentRegister::Data,
                    },
                    v_ds,
                ),
            ];
            set_machine(&mut prog, MachineId::new(1).unwrap(), m);

            assert!(matches!(
                check(&prog, None),
                Err(TerminalInterpretError::UnsupportedCapability(
                    TerminalUnsupportedCapability::RegisterAccess {
                        operation: terminal_psi::RegisterOperation::TaskRegisterRead
                    }
                ))
            ));

            let tables = crate::TerminalDescriptorTableState {
                gdtr_limit: 0x27,
                gdtr_base: 0x1000_0000,
                task_register: 0x28,
                code_segment: 0x08,
                data_segment: 0x10,
                extra_segment: 0x10,
                stack_segment: 0x10,
                fs_segment: 0,
                gs_segment: 0,
            };
            let state = crate::TerminalProcessorStateEnvironment::x86_64()
                .with_system_register(SystemRegister::Control(AsmControlRegister::Cr4), 0)
                .unwrap()
                .with_descriptor_tables(tables)
                .unwrap();
            let supplies = TerminalRuntimeSupplies {
                provider_selections: None,
                x86_flags: Some(crate::TerminalX86FlagsEnvironment::new(0x002).unwrap()),
                memory_ordering: None,
                processor_state: Some(state),
                code_identity: prog.identity.clone(),
                entry: None,
                supplies: BTreeMap::new(),
                folded_constant_target: None,
                target_machines: None,
                target_layouts: None,
                native_code_layouts: None,
            };
            check(&prog, Some(&supplies)).unwrap();

            let prog = std::sync::Arc::new(prog);
            let mut execution = TerminalExecution::start_with_program(
                prog,
                &[],
                Default::default(),
                Some(&supplies),
                None,
            )
            .unwrap();
            let status = execution
                .resume(
                    &mut terminal_work::WorkMeter::with_budget(100),
                    &mut NoEffects,
                )
                .unwrap();
            assert!(matches!(
                status,
                crate::TerminalExecutionStatus::Complete(_)
            ));
            assert_eq!(
                execution.values.get(&v_tr),
                Some(&crate::TerminalScalarValue::Integer {
                    scalar_type: u16_ty,
                    value: IntegerValue::Unsigned(0x28),
                })
            );
            assert_eq!(
                execution.values.get(&v_cs),
                Some(&crate::TerminalScalarValue::Integer {
                    scalar_type: u16_ty,
                    value: IntegerValue::Unsigned(0x08),
                })
            );
            assert_eq!(
                execution.values.get(&v_ds),
                Some(&crate::TerminalScalarValue::Integer {
                    scalar_type: u16_ty,
                    value: IntegerValue::Unsigned(0x10),
                })
            );
            // Verify GDTR byte encoding/decoding roundtrip and Code reload requires CR4.
            let mut roundtrip = crate::TerminalDescriptorTableState::default();
            roundtrip.load_gdtr_bytes(tables.gdtr_bytes());
            assert_eq!(roundtrip.gdtr_limit, 0x27);
            assert_eq!(roundtrip.gdtr_base, 0x1000_0000);
            let _ = (GlobalDescriptorTableOperation::Store, SegmentReload::Code);
        }

        fn add_provider(program: &mut AdmittedTerminalProgram<'_>, boundary: BoundaryMachineId) {
            let catalogs = program.fixture_module_mut();
            let requirement_identity = intern_identity(catalogs, "graph boundary");
            let provider_identity = intern_identity(catalogs, "graph provider");
            let candidate_identity = intern_identity(catalogs, "graph candidate");
            catalogs.interfaces.provider_candidates.push(
                terminal_psi::ProviderCandidateConformance {
                    boundary,
                    requirement_identity,
                    source_requirement_identity: requirement_identity,
                    declaration_application: terminal_psi::TerminalIdentityIndex::default(),
                    receiving_application: terminal_psi::TerminalIdentityIndex::default(),
                    receiving_region_arguments: Vec::new(),
                    provider_identity,
                    provider_declaration: NominalDeclarationIdentity::new(provider_identity),
                    candidate_identity,
                    source_candidate_identity: candidate_identity,
                    source_candidate_package_identity: None,
                    candidate: MachineId::new(2).unwrap(),
                    signature: terminal_psi::ProviderSignature::empty(),
                    refinement: terminal_psi::ProviderRefinement::empty(),
                },
            );
        }

        fn boundary_declaration(
            catalogs: &mut terminal_psi::TerminalModule,
            boundary: BoundaryMachineId,
        ) -> terminal_psi::BoundaryMachineDeclaration {
            terminal_psi::BoundaryMachineDeclaration {
                id: boundary,
                identity: intern_identity(catalogs, "graph boundary"),
                owner: NominalDeclarationIdentity::new(intern_identity(catalogs, "graph schema")),
                ..crate::boundary::effects::boundary_predicates::tests::idle_boundary()
            }
        }

        #[test]
        fn component_bindings_own_their_independently_supplied_allocations() {
            use crate::{
                TerminalComponentBinding, TerminalProgram, TerminalProviderBacking,
                TerminalProviderStorageResolver,
            };
            use psi_provider_selections::{
                ProviderInstallationSelection, admit_component_provider,
            };
            use std::rc::Rc;

            struct Store(TerminalProviderBacking);
            impl TerminalProviderStorageResolver for Store {
                fn resolve(
                    &self,
                    _: &crate::TerminalProviderStorageRequest,
                ) -> Result<
                    Option<crate::TerminalProviderStorageSupply>,
                    crate::TerminalEffectRejection,
                > {
                    Ok(None)
                }
            }
            let slot = BoundaryMachineId::new(1).unwrap();
            let candidate = MachineId::new(2).unwrap();
            let mut fixture = crate::engine::calls::frames::tests::empty_program();
            let fixture = std::sync::Arc::get_mut(&mut fixture).unwrap();
            set_machine(fixture, candidate, machine(0, Vec::new()));
            add_provider(fixture, slot);
            let module = fixture.fixture_module_mut();
            let mut declaration = boundary_declaration(module, slot);
            let name = declaration.identity;
            let nominal = declaration.owner.clone();
            declaration.declaration = Some(terminal_psi::CheckedBoundaryCallable {
                service_declaration: [1; 32],
                execution: terminal_psi::CheckedBoundaryExecution::Provider,
                method_arguments: Vec::new(),
                source: terminal_psi::CheckedMachineDeclaration {
                    machine: nominal.clone(),
                    state: nominal,
                    semantic_declaration: name,
                    callable: name,
                    result_type: name,
                    parameter_types: Vec::new(),
                    contract: [1; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
            });
            module.interfaces.boundary_machines.push(declaration);
            let code = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
            let identity = code.identity();
            let record = terminal_codec::PsiOptimizationExecutionRecord::new(
                Default::default(),
                identity,
                identity,
            )
            .unwrap();
            let artifact =
                terminal_codec::CanonicalTerminalArtifact::from_closed_parts(code, record, None)
                    .unwrap();
            let selected = admit_component_provider(
                artifact.view(),
                slot,
                artifact.view(),
                &ProviderInstallationSelection {
                    boundary: slot,
                    candidate,
                    provider_identity: "graph provider".into(),
                    provider_declaration: "graph provider".into(),
                },
            )
            .unwrap();
            let program = TerminalProgram::retain(artifact.retain_code()).unwrap();
            let bind = |store: Rc<Store>| {
                let mut supplies = TerminalRuntimeSupplies::from(selected.selection());
                supplies.entry = Some(terminal_psi::TargetMachineCallable::Machine(candidate));
                let mut binding = TerminalComponentBinding::new(
                    selected.clone(),
                    program.clone(),
                    supplies,
                    None,
                )
                .unwrap();
                binding.bind_storage_resolver(store).unwrap();
                binding
            };
            let original = Rc::new(Store(TerminalProviderBacking::new(vec![7, 11, 13, 17])));
            original.0.lock().unwrap()[2] = 23;
            let live = Rc::downgrade(&original);
            let replacement = Rc::new(Store(TerminalProviderBacking::new(vec![7, 11, 13, 17])));
            let fresh = Rc::downgrade(&replacement);
            let first_binding = bind(original);
            let second_binding = bind(replacement);
            assert_eq!(
                fresh.upgrade().unwrap().0.retire().unwrap(),
                [7, 11, 13, 17]
            );
            drop(second_binding);
            assert!(fresh.upgrade().is_none());
            assert_eq!(live.upgrade().unwrap().0.retire().unwrap(), [7, 11, 23, 17]);
            drop(first_binding);
            assert!(live.upgrade().is_none());
        }

        // A consumer paused inside a component invocation, whose provider
        // instance waits on a host operation, is discarded mid-call. The
        // discard reaches the provider's adapter, keeps the call in custody
        // until that adapter settles, and the consumer never resumes.
        #[test]
        fn discarding_a_consumer_mid_call_settles_its_component_providers_host_operation() {
            use crate::{
                TerminalAbandonedEffect, TerminalComponentBinding, TerminalDiscardStatus,
                TerminalEffect, TerminalEffectRejection, TerminalExecutionStatus,
                TerminalImportAdapter, TerminalImportSignature, TerminalInstanceError,
                TerminalProgram,
            };
            use psi_provider_selections::{
                ProviderInstallationSelection, admit_component_provider,
            };
            use std::cell::Cell;
            use std::rc::Rc;

            #[derive(Default)]
            struct Log {
                polls: Cell<u32>,
                cancellations: Cell<u32>,
                settlements: Cell<u32>,
                finished: Cell<bool>,
            }
            // A host operation that never completes on its own: it settles
            // only once the test lets it finish after cancellation.
            struct Parked {
                signature: TerminalImportSignature,
                log: Rc<Log>,
            }
            impl crate::TerminalEffectHandler for Parked {
                fn handle_effect(
                    &mut self,
                    _: &TerminalEffect,
                ) -> Result<(), TerminalEffectRejection> {
                    panic!("a discarded guest's host operation is never handled")
                }
                fn poll_host_computation(
                    &mut self,
                    _: &TerminalEffect,
                ) -> Result<bool, TerminalEffectRejection> {
                    self.log.polls.set(self.log.polls.get() + 1);
                    Ok(false)
                }
                fn request_effect_cancellation(
                    &mut self,
                    _: &TerminalEffect,
                ) -> Result<TerminalAbandonedEffect, TerminalEffectRejection> {
                    self.log.cancellations.set(self.log.cancellations.get() + 1);
                    Ok(TerminalAbandonedEffect::Outstanding { retained_bytes: 0 })
                }
                fn settle_abandoned_effect(
                    &mut self,
                    _: &TerminalEffect,
                ) -> Result<TerminalAbandonedEffect, TerminalEffectRejection> {
                    self.log.settlements.set(self.log.settlements.get() + 1);
                    Ok(if self.log.finished.get() {
                        TerminalAbandonedEffect::Settled
                    } else {
                        TerminalAbandonedEffect::Outstanding { retained_bytes: 0 }
                    })
                }
            }
            impl TerminalImportAdapter for Parked {
                fn implemented_signature(&self) -> TerminalImportSignature {
                    self.signature.clone()
                }
            }

            let entry = MachineId::new(1).unwrap();
            let candidate = MachineId::new(2).unwrap();
            let slot = BoundaryMachineId::new(1).unwrap();
            let host = BoundaryMachineId::new(3).unwrap();
            let call = |boundary| OperationKind::BoundaryCall {
                boundary,
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                completion_receipts: Vec::new(),
                requirement_obligations: Vec::new(),
            };
            let mut fixture = crate::engine::calls::frames::tests::empty_program();
            let fixture = std::sync::Arc::get_mut(&mut fixture).unwrap();
            set_machine(fixture, entry, machine(0, vec![call(slot)]));
            set_machine(fixture, candidate, machine(0, vec![call(host)]));
            add_provider(fixture, slot);
            let module = fixture.fixture_module_mut();
            let mut declaration = boundary_declaration(module, slot);
            let name = declaration.identity;
            let nominal = declaration.owner.clone();
            declaration.declaration = Some(terminal_psi::CheckedBoundaryCallable {
                service_declaration: [1; 32],
                execution: terminal_psi::CheckedBoundaryExecution::Provider,
                method_arguments: Vec::new(),
                source: terminal_psi::CheckedMachineDeclaration {
                    machine: nominal.clone(),
                    state: nominal,
                    semantic_declaration: name,
                    callable: name,
                    result_type: name,
                    parameter_types: Vec::new(),
                    contract: [1; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
            });
            module.interfaces.boundary_machines.push(declaration);
            let host_declaration = terminal_psi::BoundaryMachineDeclaration {
                id: host,
                identity: intern_identity(module, "parked host operation"),
                owner: NominalDeclarationIdentity::new(intern_identity(module, "parked host")),
                ..crate::boundary::effects::boundary_predicates::tests::idle_boundary()
            };
            let signature = TerminalImportSignature::from(&host_declaration);
            module.interfaces.boundary_machines.push(host_declaration);
            let code = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
            let identity = code.identity();
            let record = terminal_codec::PsiOptimizationExecutionRecord::new(
                Default::default(),
                identity,
                identity,
            )
            .unwrap();
            let artifact =
                terminal_codec::CanonicalTerminalArtifact::from_closed_parts(code, record, None)
                    .unwrap();
            let selected = admit_component_provider(
                artifact.view(),
                slot,
                artifact.view(),
                &ProviderInstallationSelection {
                    boundary: slot,
                    candidate,
                    provider_identity: "graph provider".into(),
                    provider_declaration: "graph provider".into(),
                },
            )
            .unwrap();
            let program = TerminalProgram::retain(artifact.retain_code()).unwrap();

            let log = Rc::new(Log::default());
            let mut provider_supplies = TerminalRuntimeSupplies::from(selected.selection());
            provider_supplies.entry = Some(terminal_psi::TargetMachineCallable::Machine(candidate));
            let mut binding = TerminalComponentBinding::new(
                selected.clone(),
                program.clone(),
                provider_supplies,
                None,
            )
            .unwrap();
            binding
                .bind_import(
                    host,
                    Parked {
                        signature,
                        log: Rc::clone(&log),
                    },
                )
                .unwrap();
            // The candidate lives in the same artifact, so the receiver's own
            // selection names it as a checked provider; this consumer takes it
            // as a separately instantiated component instead.
            let mut consumer_supplies = TerminalRuntimeSupplies::from(selected.selection());
            consumer_supplies.supplies.remove(&slot);
            let mut consumer_supplies = consumer_supplies
                .with_component_provider(&selected)
                .unwrap();
            consumer_supplies.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
            let mut consumer = program
                .instantiate(crate::TerminalInstantiation {
                    installation: Some(&consumer_supplies),
                    ..Default::default()
                })
                .unwrap();
            consumer.bind_component(binding).unwrap();

            let mut meter = terminal_work::WorkMeter::with_budget(1_000);
            assert!(matches!(
                consumer.invoke(&mut meter),
                Ok(TerminalExecutionStatus::HostComputationPending(_))
            ));
            assert_eq!(consumer.active_component_invocation_count(), 1);
            assert_eq!(log.polls.get(), 1);

            let TerminalDiscardStatus::Outstanding(custody) = consumer.discard() else {
                panic!("the provider still holds its host operation")
            };
            assert_eq!(custody.provider_operations, 1);
            assert_eq!(log.cancellations.get(), 1);
            assert!(matches!(
                consumer.invoke(&mut meter),
                Err(TerminalInstanceError::Discarded)
            ));
            assert_eq!(log.polls.get(), 1, "a discarded consumer never polls again");
            assert!(consumer.close().is_err());

            // A late completion settles through the adapter, not through
            // resumption, and only then does the consumer close.
            assert!(matches!(
                consumer.discard(),
                TerminalDiscardStatus::Outstanding(_)
            ));
            log.finished.set(true);
            assert_eq!(consumer.discard(), TerminalDiscardStatus::Settled);
            assert_eq!(log.cancellations.get(), 1);
            assert!(log.settlements.get() >= 2);
            assert_eq!(consumer.close(), Ok(()));
        }

        #[test]
        fn opaque_inputs_retain_write_only_authority_through_stored_descriptors() {
            let mut program = program();
            let catalogs = program.fixture_module_mut();
            let mut boundary = boundary_declaration(catalogs, BoundaryMachineId::new(2).unwrap());
            let scalar = StructuralTypeId::new(1).unwrap();
            let descriptor = StructuralTypeId::new(2).unwrap();
            let array = StructuralTypeId::new(3).unwrap();
            let borrowed = StructuralTypeId::new(4).unwrap();
            let declaration = |id, shape| terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id,
                identity: terminal_psi::TerminalIdentityIndex(0),
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                nominal_cleanup: None,
                shape,
                scalar_restriction: None,
            };
            catalogs.types.structural_types = vec![
                declaration(
                    scalar,
                    terminal_psi::StructuralTypeShape::PrimitiveScalar(
                        semantic_vocabulary::ScalarType::Boolean,
                    ),
                ),
                declaration(
                    descriptor,
                    terminal_psi::StructuralTypeShape::Reference {
                        referent: scalar,
                        access: StructuralAccess::WriteOnlyBorrow,
                    },
                ),
                declaration(
                    array,
                    terminal_psi::StructuralTypeShape::FixedArray {
                        element: descriptor,
                        length: terminal_psi::ArrayExtent::Literal(0),
                    },
                ),
                declaration(
                    borrowed,
                    terminal_psi::StructuralTypeShape::Reference {
                        referent: descriptor,
                        access: StructuralAccess::SharedBorrow,
                    },
                ),
            ];
            boundary
                .structural_parameters
                .push(terminal_psi::StructuralParameterDeclaration {
                    place: PlaceId::new(1).unwrap(),
                    position: 0,
                    structural_type: scalar,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::WriteOnlyBorrow,
                    qualifications: Default::default(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                });
            assert!(boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
            boundary.structural_parameters[0].access = StructuralAccess::SharedBorrow;
            assert!(!boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
            boundary.structural_parameters[0].access = StructuralAccess::Owned;
            boundary.structural_parameters[0].structural_type = array;
            assert!(!boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
            catalogs.types.structural_types[2].shape =
                terminal_psi::StructuralTypeShape::FixedArray {
                    element: descriptor,
                    length: terminal_psi::ArrayExtent::Literal(1),
                };
            assert!(boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
            boundary.structural_parameters[0].structural_type = borrowed;
            assert!(boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
            catalogs.types.structural_types[1].shape =
                terminal_psi::StructuralTypeShape::Reference {
                    referent: borrowed,
                    access: StructuralAccess::SharedBorrow,
                };
            assert!(!boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
        }

        fn install_process_exit_caller(
            program: &mut AdmittedTerminalProgram<'_>,
            caller: u64,
        ) -> BoundaryMachineId {
            let boundary = BoundaryMachineId::new(1).unwrap();
            mark_boundary_external_completion(
                program,
                boundary,
                ExternalCompletionKind::ProcessExit,
            );
            set_machine(
                program,
                MachineId::new(caller).unwrap(),
                machine(0, vec![boundary_call(boundary)]),
            );
            boundary
        }

        fn mark_boundary_external_completion(
            program: &mut AdmittedTerminalProgram<'_>,
            boundary: BoundaryMachineId,
            kind: ExternalCompletionKind,
        ) {
            program
                .fixture_module_mut()
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|declaration| declaration.id == boundary)
                .unwrap()
                .completion = BoundaryCompletion::External(kind);
        }

        fn boundary_call(boundary: BoundaryMachineId) -> OperationKind {
            OperationKind::BoundaryCall {
                boundary,
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                completion_receipts: Vec::new(),
                requirement_obligations: Vec::new(),
            }
        }

        #[test]
        fn installation_bound_calls_require_a_selected_row_within_the_bound() {
            let mut program = program();
            let boundary = BoundaryMachineId::new(1).unwrap();
            let selected = MachineId::new(2).unwrap();
            let service = semantic_vocabulary::ServiceId::new(1).unwrap();
            set_machine(
                &mut program,
                MachineId::new(1).unwrap(),
                machine(0, vec![boundary_call(boundary)]),
            );
            set_machine(&mut program, selected, machine(0, Vec::new()));
            let catalogs = program.fixture_module_mut();
            catalogs.interfaces.boundary_machines[0].kind =
                semantic_vocabulary::BoundaryRequirementKind::Trait;
            catalogs.interfaces.boundary_machines[0].service_reach_is_installation_bound = true;
            let identity = intern_identity(catalogs, "X");
            catalogs
                .interfaces
                .services
                .push(terminal_psi::ServiceDeclaration {
                    id: service,
                    identity,
                    parents: Vec::new(),
                });
            // Even without a catalog candidate, an abstract requirement is
            // an unresolved installation obligation, never an implicit import.
            assert_eq!(check(&program, None).unwrap().missing_providers, [boundary]);
            let installation = TerminalRuntimeSupplies {
                provider_selections: None,
                x86_flags: None,
                memory_ordering: None,
                processor_state: None,
                code_identity: program.identity.clone(),
                entry: None,
                supplies: BTreeMap::from([(
                    boundary,
                    AdmittedBoundarySupply::CheckedProvider(selected),
                )]),
                folded_constant_target: None,
                target_machines: None,
                target_layouts: None,
                native_code_layouts: None,
            };
            check(&program, Some(&installation)).expect("the selected empty row fits");
            let body = &mut program.fixture_module_mut().machines[1];
            body.contract.declared_service_reach = Some(vec![service]);
            body.contract.published_service_ceiling = vec![service];
            assert!(
                matches!(check(&program, Some(&installation)), Err(TerminalInterpretError::InstallationServiceReach(reason)) if reason.contains("exceeds its published upper bound"))
            );
            program.fixture_module_mut().interfaces.boundary_machines[0]
                .published_service_ceiling = vec![service];
            check(&program, Some(&installation))
                .expect("the same selected row fits the wider bound");
        }

        #[test]
        fn ordinary_assembly_plan_cannot_admit_a_boundary_candidate() {
            let mut program = program();
            use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
            let candidate = MachineId::new(2).unwrap();
            let mut body = machine(0, Vec::new());
            body.contract.result = TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                id: ValueId::new(1).unwrap(),
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                ),
                qualifications: Default::default(),
            });
            let view = terminal_psi::AsmRegisterView::from_scratch_slot(0).unwrap();
            let target = Some("linux_x86_64");
            set_machine(&mut program, candidate, body);
            check_assembly_return(
                &program,
                program.verified_machine(candidate).unwrap(),
                view,
                target,
            )
            .unwrap();
            add_provider(&mut program, BoundaryMachineId::new(1).unwrap());
            assert!(matches!(
                check_assembly_return(
                    &program,
                    program.verified_machine(candidate).unwrap(),
                    view,
                    target,
                ),
                Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "assembly return requires its selected boundary or structural calling plan"
                ))
            ));
        }

        #[test]
        fn capability_graph_requires_environment_for_reachable_catalog_target() {
            let mut program = program();
            let mut demanding = machine(1, Vec::new());
            demanding.assembly_target_requirement =
                terminal_psi::RegisterTargetApplicability::X86_64;
            set_machine(&mut program, MachineId::new(1).unwrap(), demanding);
            assert!(matches!(
                check(&program, None),
                Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "assembly catalog target requirement is not established by the target environment"
                ))
            ));
        }

        #[test]
        fn capability_graph_unreachable_catalog_target_adds_no_demand() {
            let mut program = program();
            let mut demanding = machine(0, Vec::new());
            demanding.assembly_target_requirement =
                terminal_psi::RegisterTargetApplicability::Aarch64;
            let catalogs = program.fixture_module_mut();
            demanding.id = MachineId::new(2).unwrap();
            catalogs.machines.push(demanding);
            assert!(check(&program, None).is_ok());
        }

        #[test]
        fn capability_graph_refuses_external_completion_before_provider_dispatch() {
            let mut program = program();
            let boundary = install_process_exit_caller(&mut program, 1);
            add_provider(&mut program, boundary);
            assert_eq!(
                check(&program, None),
                Err(TerminalInterpretError::UnsupportedCapability(
                    TerminalUnsupportedCapability::ExternalCompletionInvocation {
                        boundary,
                        kind: ExternalCompletionKind::ProcessExit,
                    },
                ))
            );
        }

        #[test]
        fn native_address_formation_is_refused_only_when_reachable() {
            let mut program = program();
            let entry = MachineId::new(1).unwrap();
            let helper = MachineId::new(2).unwrap();
            let operand = semantic_vocabulary::ValueId::new(1).unwrap();
            let reference = PlaceId::new(1).unwrap();
            let reference_type = StructuralTypeId::new(1).unwrap();
            let mut forming = machine(
                0,
                vec![
                    OperationKind::IntegerConstant {
                        value: semantic_vocabulary::IntegerValue::Unsigned(0),
                    },
                    OperationKind::BorrowAt { address: operand },
                    OperationKind::ReleaseReference {
                        source: reference,
                        path: Vec::new(),
                    },
                ],
            );
            forming
                .structural_places
                .push(terminal_psi::StructuralPlaceDeclaration {
                    id: reference,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(2).unwrap(),
                        structural_type: reference_type,
                    },
                });
            forming.blocks[0].operations[0].result =
                OperationResult::Scalar(terminal_psi::ValueDeclaration {
                    id: operand,
                    scalar_type: semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::address(64).unwrap(),
                    ),
                    qualifications: Default::default(),
                });
            forming.blocks[0].operations[1].result =
                OperationResult::Structural(terminal_psi::StructuralOperationResult {
                    place: PlaceId::new(1).unwrap(),
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    multiplicity: StructuralMultiplicity::Affine,
                    qualifications: Default::default(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                });
            set_machine(&mut program, entry, machine(0, Vec::new()));
            set_machine(&mut program, helper, forming.clone());
            check(&program, None).expect("the reachable entry is empty");

            let boundary = BoundaryMachineId::new(1).unwrap();
            add_provider(&mut program, boundary);
            let installation = TerminalRuntimeSupplies {
                provider_selections: None,
                x86_flags: None,
                memory_ordering: None,
                processor_state: None,
                code_identity: program.identity.clone(),
                entry: None,
                supplies: BTreeMap::from([(
                    boundary,
                    AdmittedBoundarySupply::CheckedProvider(helper),
                )]),
                folded_constant_target: None,
                target_machines: None,
                target_layouts: None,
                native_code_layouts: None,
            };
            for (entry_body, refused, supplies) in [
                (machine(0, vec![unit_call(helper)]), helper, None),
                (
                    machine(0, vec![boundary_call(boundary)]),
                    helper,
                    Some(&installation),
                ),
                (forming, entry, None),
            ] {
                set_machine(&mut program, entry, entry_body);
                for (access, operation) in [
                    (StructuralAccess::SharedBorrow, "borrow_at"),
                    (StructuralAccess::MutableBorrow, "borrow_mutable_at"),
                ] {
                    program.fixture_module_mut().types.structural_types[0].shape =
                        terminal_psi::StructuralTypeShape::Reference {
                            referent: StructuralTypeId::new(2).unwrap(),
                            access,
                        };
                    assert_eq!(
                        check(&program, supplies),
                        Err(TerminalInterpretError::UnsupportedCapability(
                            TerminalUnsupportedCapability::NativeAddressBorrow {
                                machine: refused,
                                operation
                            }
                        ))
                    );
                }
            }
        }

        #[test]
        fn capability_graph_ignores_unreachable_external_completion() {
            let mut program = program();
            install_process_exit_caller(&mut program, 2);
            assert!(check(&program, None).unwrap().imports.is_empty());
        }

        #[test]
        fn capability_graph_missing_declaration_remains_malformed() {
            let mut program = program();
            let boundary = BoundaryMachineId::new(2).unwrap();
            set_machine(
                &mut program,
                MachineId::new(1).unwrap(),
                machine(0, vec![boundary_call(boundary)]),
            );
            assert_eq!(
                check(&program, None),
                Err(TerminalInterpretError::VerifiedBoundaryMachineMissing(
                    boundary
                ))
            );
        }

        #[test]
        fn capability_graph_selected_backing_keeps_external_completion_demand() {
            let mut program = program();
            let boundary = BoundaryMachineId::new(1).unwrap();
            let selected = MachineId::new(2).unwrap();
            mark_boundary_external_completion(
                &mut program,
                boundary,
                ExternalCompletionKind::ProcessExit,
            );
            set_machine(
                &mut program,
                MachineId::new(1).unwrap(),
                machine(0, vec![boundary_call(boundary), unit_call(selected)]),
            );
            set_machine(&mut program, selected, machine(2, Vec::new()));
            assert!(
                matches!(check(&program, None), Err(TerminalInterpretError::UnsupportedCapability(
            TerminalUnsupportedCapability::ExternalCompletionInvocation { boundary: demanded, .. }
        )) if demanded == boundary)
            );
        }

        #[test]
        fn capability_graph_external_completion_does_not_hide_malformed_closure() {
            let mut program = program();
            let external = BoundaryMachineId::new(1).unwrap();
            let missing = BoundaryMachineId::new(2).unwrap();
            program
                .fixture_module_mut()
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|declaration| declaration.id == external)
                .unwrap()
                .completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
            set_machine(
                &mut program,
                MachineId::new(1).unwrap(),
                machine(0, vec![boundary_call(external), boundary_call(missing)]),
            );
            assert_eq!(
                check(&program, None),
                Err(TerminalInterpretError::VerifiedBoundaryMachineMissing(
                    missing
                ))
            );
        }

        fn unit_call(callee: MachineId) -> OperationKind {
            OperationKind::CallUnit {
                callee,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            }
        }

        #[test]
        fn capability_graph_collects_scalar_jobs_only_from_reached_execution() {
            use semantic_vocabulary::ScalarApplicationId;
            let read = |value| OperationKind::ReadScalarApplication {
                application: ScalarApplicationId::new(value).unwrap(),
            };
            let mut program = program();
            let mut root = machine(0, vec![read(1), unit_call(MachineId::new(2).unwrap())]);
            let mut disconnected = machine(0, vec![read(4)]).blocks.remove(0);
            disconnected.id = BlockId::new(2).unwrap();
            disconnected.terminator = Terminator::ReturnUnit {
                edge: EdgeId::new(2).unwrap(),
                cleanup_actions: Vec::new(),
            };
            root.blocks.push(disconnected);
            set_machine(&mut program, MachineId::new(1).unwrap(), root);
            set_machine(
                &mut program,
                MachineId::new(2).unwrap(),
                machine(0, vec![read(3), read(1)]),
            );
            set_machine(
                &mut program,
                MachineId::new(3).unwrap(),
                machine(0, vec![read(5)]),
            );
            assert_eq!(
                check(&program, None).unwrap().scalar_applications,
                vec![
                    ScalarApplicationId::new(1).unwrap(),
                    ScalarApplicationId::new(3).unwrap()
                ]
            );
        }

        fn dynamic_call(interface: u32, slot: u32) -> OperationKind {
            OperationKind::CallDynamic {
                selector: semantic_vocabulary::ValueId::new(1).unwrap(),
                interface,
                slot,
                arguments: Vec::new(),
                family_actuals: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            }
        }

        fn dynamic_program() -> AdmittedTerminalProgram<'static> {
            let mut program = program();
            let catalogs = program.fixture_module_mut();
            let declaration = boundary_declaration(catalogs, BoundaryMachineId::new(2).unwrap());
            catalogs.interfaces.boundary_machines.push(declaration);
            let slot = |catalogs: &mut terminal_psi::TerminalModule, slot| TerminalDynamicSlot {
                slot,
                declaring_trait_identity: intern_identity(catalogs, "graph interface"),
                requirement_identity: intern_identity(catalogs, &format!("requirement {slot}")),
                family_tuple: Vec::new(),
                scalar_parameters: Vec::new(),
                structural_parameters: Vec::new(),
                entry_claim_paths: Vec::new(),
                result: terminal_psi::BoundaryMachineResult::Unit,
                result_claim_paths: Vec::new(),
                result_reference_regions: Vec::new(),
            };
            catalogs.execution.dynamic_dispatch.interfaces = (0..2)
                .map(|id| terminal_psi::TerminalDynamicInterface {
                    id,
                    identity: intern_identity(catalogs, &format!("interface {id}")),
                    slots: vec![slot(catalogs, 0), slot(catalogs, 1)],
                })
                .collect();
            catalogs.execution.dynamic_dispatch.tables = vec![
                terminal_psi::TerminalDynamicTable {
                    id: 0,
                    interface: 0,
                    implementation_identity: intern_identity(catalogs, "first implementation"),
                    rows: vec![None, Some(MachineId::new(3).unwrap())],
                },
                terminal_psi::TerminalDynamicTable {
                    id: 1,
                    interface: 0,
                    implementation_identity: intern_identity(catalogs, "second implementation"),
                    rows: vec![Some(MachineId::new(2).unwrap()), None],
                },
                terminal_psi::TerminalDynamicTable {
                    id: 2,
                    interface: 1,
                    implementation_identity: intern_identity(catalogs, "unrelated implementation"),
                    rows: vec![Some(MachineId::new(3).unwrap()), None],
                },
            ];
            set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![dynamic_call(0, 0)]));
            set!(&mut program => MachineId::new(2).unwrap() => machine(0, vec![dynamic_call(0, 0)]));
            set_machine(
                &mut program,
                MachineId::new(3).unwrap(),
                machine(0, vec![boundary_call(BoundaryMachineId::new(2).unwrap())]),
            );
            program
        }

        #[test]
        fn implementation_selection_requires_a_fixed_u64_result_and_existing_table() {
            use crate::engine::execution::TerminalExecution;
            use semantic_vocabulary::{
                IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId,
            };

            let selector = ValueId::new(1).unwrap();
            let unsigned = |bits| IntegerType::new(IntegerSign::Unsigned, bits).unwrap();
            let carrier = unsigned(64);
            for (table, scalar_type, valid) in [
                (2, carrier, true),
                (2, unsigned(1), false),
                (2, unsigned(32), false),
                (2, IntegerType::new(IntegerSign::Signed, 64).unwrap(), false),
                (2, IntegerType::address(64).unwrap(), false),
                (3, carrier, false),
            ] {
                let mut program = dynamic_program();
                let mut entry = machine(0, vec![OperationKind::SelectImplementation { table }]);
                let operation = &mut entry.blocks[0].operations[0];
                operation.result =
                    terminal_psi::OperationResult::Scalar(terminal_psi::ValueDeclaration {
                        id: selector,
                        scalar_type: ScalarType::Integer(scalar_type),
                        qualifications: Default::default(),
                    });
                let operation = operation.clone();
                set_machine(&mut program, MachineId::new(1).unwrap(), entry);
                let program = std::sync::Arc::new(program);
                let mut execution = TerminalExecution::start_with_program(
                    program.clone(),
                    &[],
                    Default::default(),
                    None,
                    None,
                )
                .unwrap();
                let result = execution.execute_select_implementation(&operation, table, &program);
                if valid {
                    assert!(result.is_ok());
                    assert_eq!(
                        execution.scalar_value(selector).unwrap(),
                        crate::TerminalScalarValue::Integer {
                            scalar_type: carrier,
                            value: IntegerValue::Unsigned(u128::from(table)),
                        }
                    );
                } else {
                    assert!(
                        matches!(
                            result,
                            Err(crate::TerminalInterpretError::VerifiedOperationMalformed { .. })
                        ),
                        "accepted table {table} with {scalar_type:?}"
                    );
                    assert!(execution.scalar_value(selector).is_err());
                }
            }
        }

        #[test]
        fn capability_graph_dynamic_call_demands_exact_slot_imports_and_providers() {
            let mut program = dynamic_program();
            let boundary = BoundaryMachineId::new(1).unwrap();
            set_machine(
                &mut program,
                MachineId::new(2).unwrap(),
                machine(0, vec![dynamic_call(0, 0), boundary_call(boundary)]),
            );
            assert_eq!(check(&program, None).unwrap().imports, vec![boundary]);
            add_provider(&mut program, boundary);
            assert_eq!(
                check(&program, None).unwrap().missing_providers,
                vec![boundary]
            );
            let provider = MachineId::new(4).unwrap();
            let provider_import = BoundaryMachineId::new(2).unwrap();
            set!(&mut program => provider => machine(0, vec![boundary_call(provider_import)]));
            let installation = TerminalRuntimeSupplies {
                provider_selections: None,
                x86_flags: None,
                memory_ordering: None,
                processor_state: None,
                code_identity: program.identity.clone(),
                entry: None,
                supplies: BTreeMap::from([(
                    boundary,
                    AdmittedBoundarySupply::CheckedProvider(provider),
                )]),
                folded_constant_target: None,
                target_machines: None,
                target_layouts: None,
                native_code_layouts: None,
            };
            assert_eq!(
                check(&program, Some(&installation)),
                Ok(TerminalExecutionRequirements {
                    imports: vec![provider_import],
                    missing_providers: Vec::new(),
                    external_completions: Vec::new(),
                    scalar_applications: Vec::new(),
                    scalar_entry_conditions: Vec::new(),
                })
            );
        }

        #[test]
        fn capability_graph_dynamic_call_refuses_external_completion_in_later_table() {
            let mut program = dynamic_program();
            program
                .fixture_module_mut()
                .execution
                .dynamic_dispatch
                .tables[0]
                .rows[0] = Some(program.resolve_entry(None).unwrap());
            let boundary = install_process_exit_caller(&mut program, 2);
            assert_eq!(
                check(&program, None),
                Err(TerminalInterpretError::UnsupportedCapability(
                    TerminalUnsupportedCapability::ExternalCompletionInvocation {
                        boundary,
                        kind: ExternalCompletionKind::ProcessExit,
                    },
                ))
            );
        }

        #[test]
        fn capability_graph_dynamic_call_demands_closed_external_completion_in_later_table() {
            let mut program = dynamic_program();
            let boundary = BoundaryMachineId::new(1).unwrap();
            let kind = ExternalCompletionKind::ProcessExit;
            program
                .fixture_module_mut()
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|declaration| declaration.id == boundary)
                .unwrap()
                .completion = BoundaryCompletion::External(kind);
            let mut external = machine(0, Vec::new());
            external.blocks.first_mut().unwrap().terminator = Terminator::ExternalCompletion {
                edge: EdgeId::new(2).unwrap(),
                boundary,
                kind,
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                frontier_lower_bound: Vec::new(),
            };
            set_machine(&mut program, MachineId::new(2).unwrap(), external);
            assert_eq!(
                check(&program, None),
                Ok(TerminalExecutionRequirements {
                    imports: Vec::new(),
                    missing_providers: Vec::new(),
                    external_completions: vec![TerminalExternalCompletionDemand { boundary, kind }],
                    scalar_applications: Vec::new(),
                    scalar_entry_conditions: Vec::new(),
                })
            );
        }

        #[test]
        fn selected_external_exit_still_demands_process_domain_admission() {
            let mut source = program();
            let boundary = BoundaryMachineId::new(1).unwrap();
            let kind = ExternalCompletionKind::ProcessExit;
            mark_boundary_external_completion(&mut source, boundary, kind);
            add_provider(&mut source, boundary);
            let mut caller = machine(0, Vec::new());
            caller.blocks[0].terminator = Terminator::ExternalCompletion {
                edge: EdgeId::new(2).unwrap(),
                boundary,
                kind,
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                frontier_lower_bound: Vec::new(),
            };
            set_machine(&mut source, MachineId::new(1).unwrap(), caller);
            let program = crate::TerminalProgram::from_admitted(source);
            assert_eq!(
                program.execution_requirements(None),
                Err(TerminalInterpretError::ProviderInstallationMissing(
                    boundary
                ))
            );
            let request = crate::TerminalRuntimeSupplyRequest {
                entry: None,
                installation: None,
                host_imports: &[],
                external_completions: &[boundary],
                native_code_layouts: None,
                x86_flags: None,
                memory_ordering: None,
                target_machines: None,
                target_layouts: None,
            };
            assert!(
                program
                    .admit_runtime_supplies(crate::TerminalRuntimeSupplyRequest {
                        host_imports: &[boundary],
                        external_completions: &[],
                        ..request
                    })
                    .is_err()
            );
            assert!(
                program
                    .admit_runtime_supplies(crate::TerminalRuntimeSupplyRequest {
                        external_completions: &[boundary, boundary],
                        ..request
                    })
                    .is_err()
            );
            let supplies = program.admit_runtime_supplies(request).unwrap();
            let requirements = program.execution_requirements(Some(&supplies)).unwrap();
            assert!(requirements.imports.is_empty());
            assert_eq!(
                requirements.external_completions,
                [TerminalExternalCompletionDemand { boundary, kind }]
            );
        }

        #[test]
        fn capability_graph_dynamic_call_ignores_trap_and_unreachable_rows() {
            let program = dynamic_program();
            assert_eq!(
                check(&program, None),
                Ok(TerminalExecutionRequirements {
                    imports: Vec::new(),
                    missing_providers: Vec::new(),
                    external_completions: Vec::new(),
                    scalar_applications: Vec::new(),
                    scalar_entry_conditions: Vec::new(),
                })
            );
        }

        fn import_cleanup_program() -> (
            AdmittedTerminalProgram<'static>,
            TerminalAffineCleanupAction,
        ) {
            let mut program = program();
            let cleanup_machine = MachineId::new(2).unwrap();
            let structural_type = StructuralTypeId::new(3).unwrap();
            let place = PlaceId::new(1).unwrap();
            let subject = StructuralArgument::whole(place, StructuralAccess::Owned);
            let catalogs = program.fixture_module_mut();
            let identity = intern_identity(catalogs, "graph cleanup carrier");
            catalogs
                .types
                .structural_types
                .push(terminal_psi::StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    id: structural_type,
                    identity,
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Affine,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    nominal_cleanup: Some(terminal_psi::NominalCleanupSelection {
                        declaration: NominalDeclarationIdentity::new(identity),
                        cleanup_machine,
                    }),
                    shape: terminal_psi::StructuralTypeShape::Record {
                        fields: Vec::new(),
                        storage: terminal_psi::StructuralRecordStorage::Packed,
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                });

            // Each test keeps construction on the same block as the cleanup.
            // The unreachable control must not create debt on its live path.
            let mut entry = machine(0, Vec::new());
            let producer = OperationId::new(1).unwrap();
            entry
                .structural_places
                .push(terminal_psi::StructuralPlaceDeclaration {
                    id: place,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer,
                        structural_type,
                    },
                });
            entry.blocks[0].operations.push(Operation::unsuspended(
                producer,
                OperationResult::Structural(terminal_psi::StructuralOperationResult {
                    place,
                    structural_type,
                    multiplicity: StructuralMultiplicity::Affine,
                    qualifications: Default::default(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                }),
                OperationKind::EstablishRecord { fields: Vec::new() },
            ));
            set_machine(&mut program, MachineId::new(1).unwrap(), entry);

            let mut consumer = machine(
                0,
                vec![
                    OperationKind::DecomposeStructuralValue {
                        subject: subject.clone(),
                    },
                    boundary_call(BoundaryMachineId::new(1).unwrap()),
                ],
            );
            consumer.parameter_order = vec![terminal_psi::BoundaryParameterKind::Structural];
            consumer.structural_parameters = vec![terminal_psi::StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type,
                multiplicity: StructuralMultiplicity::Affine,
                access: StructuralAccess::Owned,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            }];
            consumer.structural_places = vec![terminal_psi::StructuralPlaceDeclaration {
                id: place,
                kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
            }];
            consumer.blocks[0].terminator = Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: vec![TerminalAffineCleanupAction::RetireHome(place)],
            };
            set_machine(&mut program, cleanup_machine, consumer);
            let action = TerminalAffineCleanupAction::InvokeOwned(OwnedCleanupInvocation {
                subject,
                structural_type,
                cleanup_machine,
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
            });
            (program, action)
        }

        #[test]
        fn import_witnesses_from_recursive_helpers_remain_rooted_and_deterministic() {
            let mut program = program();
            let [entry, left, right, shared] = [1, 2, 3, 4].map(|id| MachineId::new(id).unwrap());
            let boundary = BoundaryMachineId::new(1).unwrap();
            for (caller, operations) in [
                (entry, vec![unit_call(left), unit_call(right)]),
                (left, vec![unit_call(shared)]),
                (right, vec![unit_call(shared)]),
                (
                    shared,
                    vec![unit_call(entry), unit_call(right), boundary_call(boundary)],
                ),
            ] {
                set_machine(&mut program, caller, machine(0, operations));
            }

            let witness = || {
                let mut paths = TerminalImportPaths::default();
                let requirements =
                    check_with_import_paths(&program, None, &[], None, None, Some(&mut paths))
                        .unwrap();
                assert_eq!(requirements.imports, vec![boundary]);
                assert_eq!(paths.machines.len(), 4);
                assert_eq!(paths.machines[0], (entry, None));
                for (index, (_, parent)) in paths.machines.iter().enumerate().skip(1) {
                    assert!(parent.is_some_and(|parent| parent < index));
                }
                paths.call_path(boundary).unwrap()
            };
            let path = witness();
            assert_eq!(path.len(), 3);
            assert_eq!(path.first(), Some(&entry));
            assert_eq!(path.last(), Some(&shared));
            assert_eq!(path, witness());
        }

        #[test]
        fn capability_graph_demands_successor_cleanup_import() {
            let (mut program, action) = import_cleanup_program();
            let entry = program.fixture_module_mut().machines.first_mut().unwrap();
            let entry_id = entry.id;
            let successor = BlockId::new(2).unwrap();
            let mut destination = entry.blocks[0].clone();
            destination.id = successor;
            destination.operations.clear();
            destination.terminator = Terminator::ReturnUnit {
                edge: EdgeId::new(2).unwrap(),
                cleanup_actions: Vec::new(),
            };
            entry.blocks.push(destination);
            entry.blocks.first_mut().unwrap().terminator = Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target: successor,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: vec![action],
            };
            let mut paths = TerminalImportPaths::default();
            let requirements =
                check_with_import_paths(&program, None, &[], None, None, Some(&mut paths)).unwrap();
            let imported = BoundaryMachineId::new(1).unwrap();
            assert_eq!(requirements.imports, vec![imported]);
            assert_eq!(
                paths.call_path(imported),
                Some(vec![entry_id, MachineId::new(2).unwrap()])
            );
        }

        #[test]
        fn capability_graph_ignores_unreachable_cleanup_import() {
            let (mut program, action) = import_cleanup_program();
            let entry = program.fixture_module_mut().machines.first_mut().unwrap();
            let mut unreachable = entry.blocks[0].clone();
            unreachable.id = BlockId::new(2).unwrap();
            unreachable.terminator = Terminator::ReturnUnit {
                edge: EdgeId::new(2).unwrap(),
                cleanup_actions: vec![action],
            };
            entry.blocks.first_mut().unwrap().operations.clear();
            entry.blocks.push(unreachable);
            assert!(check(&program, None).unwrap().imports.is_empty());
        }

        #[test]
        fn capability_graph_ignores_unused_selected_result() {
            let mut program = program();
            set!(&mut program => MachineId::new(2).unwrap() => machine(2, Vec::new()));
            assert_eq!(check(&program, None).unwrap().imports, Vec::new());
        }

        #[test]
        fn capability_graph_reaches_called_selected_result() {
            let mut program = program();
            let selected = MachineId::new(2).unwrap();
            set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![unit_call(selected)]));
            set_machine(&mut program, selected, machine(2, Vec::new()));
            assert_eq!(check(&program, None).unwrap().imports, Vec::new());
        }

        #[test]
        fn capability_graph_does_not_demand_a_crashed_result() {
            let mut program = program();
            let selected = MachineId::new(2).unwrap();
            set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![unit_call(selected)]));
            let mut never_returns = machine(2, Vec::new());
            never_returns.blocks.first_mut().unwrap().terminator = Terminator::Crash {
                edge: EdgeId::new(1).unwrap(),
                cause: terminal_psi::CrashCause::Trap,
                site_guard: Vec::new(),
                frontier_lower_bound: Vec::new(),
            };
            set_machine(&mut program, selected, never_returns);
            assert!(check(&program, None).is_ok());
        }

        #[test]
        fn capability_graph_separates_imports_and_provider_installations() {
            let mut program = program();
            let boundary = BoundaryMachineId::new(1).unwrap();
            let target = MachineId::new(2).unwrap();
            let kind = OperationKind::BoundaryCall {
                boundary,
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                completion_receipts: Vec::new(),
                requirement_obligations: Vec::new(),
            };
            set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![kind]));
            assert_eq!(check(&program, None).unwrap().imports, vec![boundary]);
            add_provider(&mut program, boundary);
            let requirements = check(&program, None).unwrap();
            assert!(requirements.imports.is_empty());
            assert_eq!(requirements.missing_providers, vec![boundary]);
            set_machine(&mut program, target, machine(2, Vec::new()));
            let mut installation = TerminalRuntimeSupplies {
                provider_selections: None,
                x86_flags: None,
                memory_ordering: None,
                processor_state: None,
                code_identity: program.identity.clone(),
                entry: None,
                supplies: BTreeMap::from([(
                    boundary,
                    AdmittedBoundarySupply::CheckedProvider(target),
                )]),
                folded_constant_target: None,
                target_machines: None,
                target_layouts: None,
                native_code_layouts: None,
            };
            assert_eq!(
                check(&program, Some(&installation)).unwrap(),
                TerminalExecutionRequirements {
                    imports: Vec::new(),
                    missing_providers: Vec::new(),
                    external_completions: Vec::new(),
                    scalar_applications: Vec::new(),
                    scalar_entry_conditions: Vec::new(),
                }
            );
            let mut wrong_identity = installation.code_identity.semantic();
            wrong_identity.program_fingerprint =
                terminal_psi::SemanticFingerprint::from_bytes([1; 32]);
            installation.code_identity =
                terminal_codec::TerminalExecutionIdentity::portable(wrong_identity);
            assert_eq!(
                check(&program, Some(&installation)),
                Err(TerminalInterpretError::ProviderInstallationIdentityMismatch)
            );
        }

        /// Native preparation builds one callable analysis per program and
        /// provider selection and passes it to every calling-policy check.
        /// Such a check must answer exactly as a check that builds its own
        /// projection, including refusing a malformed machine the entry never
        /// reaches, and must refuse an analysis built for another module or
        /// another provider selection.
        #[test]
        fn capability_check_over_a_prepared_callable_analysis_answers_as_a_fresh_one() {
            let boundary = BoundaryMachineId::new(1).unwrap();
            let provider_program = || {
                let mut program = program();
                set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![boundary_call(boundary)]));
                add_provider(&mut program, boundary);
                set_machine(
                    &mut program,
                    MachineId::new(2).unwrap(),
                    machine(2, Vec::new()),
                );
                program
            };
            let supplies = |program: &AdmittedTerminalProgram<'_>, provided: BoundaryMachineId| {
                TerminalRuntimeSupplies {
                    provider_selections: None,
                    x86_flags: None,
                    memory_ordering: None,
                    processor_state: None,
                    code_identity: program.identity.clone(),
                    entry: None,
                    supplies: BTreeMap::from([(
                        provided,
                        AdmittedBoundarySupply::CheckedProvider(MachineId::new(2).unwrap()),
                    )]),
                    folded_constant_target: None,
                    target_machines: None,
                    target_layouts: None,
                    native_code_layouts: None,
                }
            };
            let reused = |terminal: &crate::TerminalProgram<'_>,
                          analysis: &TerminalCallableAnalysis<'_, '_>,
                          installation: Option<&TerminalRuntimeSupplies>| {
                check_with_private_entry_ram(
                    &terminal.program,
                    installation,
                    &[],
                    None,
                    Some(analysis),
                )
            };
            let agrees = |terminal: &crate::TerminalProgram<'_>,
                          installation: Option<&TerminalRuntimeSupplies>| {
                let fresh = check(&terminal.program, installation);
                let analysis = TerminalCallableAnalysis::new(terminal, installation);
                for _ in 0..2 {
                    assert_eq!(reused(terminal, &analysis, installation), fresh);
                }
                fresh
            };
            let is_malformed = |result: Result<TerminalExecutionRequirements, _>| {
                matches!(
                    result,
                    Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
                )
            };

            let terminal = crate::TerminalProgram::from_admitted(provider_program());
            let installation = supplies(&terminal.program, boundary);
            assert!(
                agrees(&terminal, Some(&installation))
                    .unwrap()
                    .missing_providers
                    .is_empty()
            );
            assert_eq!(
                agrees(&terminal, None).unwrap().missing_providers,
                vec![boundary]
            );

            // A provider the module never declares fails while the
            // installation's providers are read, after the projection.
            let undeclared = BoundaryMachineId::new(9).unwrap();
            let unknown = supplies(&terminal.program, undeclared);
            assert_eq!(
                agrees(&terminal, Some(&unknown)),
                Err(TerminalInterpretError::VerifiedBoundaryMachineMissing(
                    undeclared
                ))
            );

            // An analysis prepared for other providers, or for another module
            // with the same rows, cannot stand in for this check's own.
            let unselected = TerminalCallableAnalysis::new(&terminal, None);
            assert!(is_malformed(reused(
                &terminal,
                &unselected,
                Some(&installation)
            )));
            let failed_selection = TerminalCallableAnalysis::new(&terminal, Some(&unknown));
            assert!(is_malformed(reused(
                &terminal,
                &failed_selection,
                Some(&installation)
            )));
            let twin = crate::TerminalProgram::from_admitted(provider_program());
            let foreign = TerminalCallableAnalysis::new(&twin, Some(&installation));
            assert!(is_malformed(reused(
                &terminal,
                &foreign,
                Some(&installation)
            )));

            // The projection covers every machine, so a call to an undeclared
            // boundary is refused whether or not the entry reaches it.
            for caller in [1, 3] {
                let mut program = program();
                let missing = BoundaryMachineId::new(2).unwrap();
                set_machine(
                    &mut program,
                    MachineId::new(caller).unwrap(),
                    machine(0, vec![boundary_call(missing)]),
                );
                let terminal = crate::TerminalProgram::from_admitted(program);
                assert_eq!(
                    agrees(&terminal, None),
                    Err(TerminalInterpretError::VerifiedBoundaryMachineMissing(
                        missing
                    )),
                    "caller {caller}"
                );
            }
        }
    }
}

pub(crate) mod content_transformations {
    use crate::boundary::errors::TerminalInterpretError;
    use crate::engine::execution::TerminalExecution;
    use crate::storage::record::storage::ConstructorValue;
    use semantic_vocabulary::ClaimId;
    use terminal_psi::{ContentTransformationDerivation, StructuralArgument};
    use terminal_semantics::structural_paths_may_overlap;

    impl TerminalExecution<'_> {
        pub(crate) fn content_parent_claims(
            &self,
            parents: &[StructuralArgument],
            derivations: &[ContentTransformationDerivation],
        ) -> Result<Vec<ClaimId>, TerminalInterpretError> {
            let invalid = || TerminalInterpretError::ClaimTransferMismatch;
            if parents.is_empty() && derivations.is_empty() {
                return Ok(Vec::new());
            }
            if parents.is_empty() || derivations.is_empty() {
                return Err(invalid());
            }
            let module = &self.program.catalogs;
            let mut expected = Vec::new();
            for derived in derivations {
                for input in &derived.inputs {
                    let root = self
                        .structural_values
                        .get(&input.subject.root)
                        .ok_or_else(invalid)?;
                    let path = terminal_semantics::content_transformations::structural_path(
                        module.types.structural_types.iter(),
                        &module.identities,
                        root.structural_type,
                        &input.subject.segments,
                    )
                    .ok_or_else(invalid)?;
                    let claim = self.live_claims.get(&input.claim).ok_or_else(invalid)?;
                    if claim.place != Some(input.subject.root)
                        || claim.path != path
                        || !parents.iter().any(|parent| {
                            parent.place == input.subject.root && path.starts_with(&parent.path)
                        })
                    {
                        return Err(invalid());
                    }
                    if !expected.contains(&input.claim) {
                        expected.push(input.claim);
                    }
                }
            }
            let mut actual = Vec::new();
            let types = module
                .types
                .structural_types
                .iter()
                .map(|declaration| (declaration.id, declaration))
                .collect::<std::collections::BTreeMap<_, _>>();
            let boundaries = module
                .types
                .structural_types
                .iter()
                .filter_map(|declaration| declaration.owns_linear_claim.then_some(declaration.id))
                .chain(
                    module
                        .types
                        .structural_types
                        .iter()
                        .filter_map(|declaration| {
                            declaration.nominal_cleanup.as_ref().map(|_| declaration.id)
                        }),
                )
                .collect::<std::collections::BTreeSet<_>>();
            for parent in parents {
                if parent.access != terminal_psi::StructuralAccess::Owned {
                    return Err(invalid());
                }
                let selected = ConstructorValue::resolve(self, parent)?;
                if let ConstructorValue::Access(value) = &selected
                    && (crate::engine::custody::has_live_loan(
                        self.reference_referents.as_map(),
                        value,
                    ) || self.reference_referents.keys().any(|carrier| {
                        carrier.opaque_identity == value.opaque_identity
                            && structural_paths_may_overlap(&carrier.path, &value.path)
                    }))
                {
                    return Err(TerminalInterpretError::ContentTransformationMismatch(
                        "content parent retains a live loan or resident reference descriptor",
                    ));
                }
                let claims =
                    crate::engine::custody::projected_ownership_claims(&self.live_claims, parent)?;
                if claims.is_empty() {
                    return Err(invalid());
                }
                let root = self
                    .structural_values
                    .get(&parent.place)
                    .ok_or_else(invalid)?;
                let accounted = expected
                    .iter()
                    .filter_map(|identity| self.live_claims.get(identity))
                    .filter(|claim| claim.place == Some(parent.place))
                    .map(|claim| claim.path.clone())
                    .collect::<Vec<_>>();
                terminal_semantics::owned_structure::validate_accounted_descendants(
                &types,
                &boundaries,
                selected.structural_type(),
                &parent.path,
                &accounted,
                &|path, case| {
                    crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
                        &self.structural_types(),
                        root,
                        &self.array_initialization.cases(&self.structural_cases),
                        path,
                    ) == Some(case)
                },
            )
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
                for (identity, _) in &claims {
                    if actual.contains(identity) {
                        return Err(invalid());
                    }
                    actual.push(*identity);
                }
                if self.live_affine_frontier.iter().any(|entry| {
                    entry.place == parent.place
                        && structural_paths_may_overlap(&entry.path, &parent.path)
                }) {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
                let (whole, projected) = selected.memberships();
                let root = self
                    .structural_values
                    .get(&parent.place)
                    .ok_or_else(invalid)?;
                terminal_semantics::content_transformations::validate_parent_memberships(
                &module.types.structural_types,
                &module.types.structural_domains,
                &module.identities,
                root.structural_type,
                parent,
                derivations,
                whole,
                projected,
                &|relative| {
                    let mut path = parent.path.clone();
                    for segment in relative {
                        if let terminal_psi::StructuralPathSegment::Case(case) = segment
                            && crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
                                &self.structural_types(),
                                root,
                                &self.array_initialization.cases(&self.structural_cases),
                                &path,
                            )
                            .is_some_and(|selected| selected != *case)
                        {
                            return true;
                        }
                        path.push(segment.clone());
                    }
                    false
                },
            )
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
            }
            expected.sort();
            actual.sort();
            if expected != actual {
                return Err(invalid());
            }
            Ok(expected)
        }
    }
}

pub(crate) mod execution {
    use crate::boundary::effects::original_storage::{OriginalByteCell, OriginalStorageAllocation};
    use crate::boundary::effects::{
        TerminalEffect, TerminalEffectHandler, TerminalRuntimeSupplies,
    };
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::results::meter_status;
    use crate::boundary::results::{
        TerminalCrash, TerminalExecutionResult, TerminalExecutionStatus,
    };
    use crate::boundary::structural_inputs::access_views::{
        AccessViewOccurrence, establish_access_view_inputs,
    };
    use crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage;
    use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
    use crate::boundary::structural_inputs::{TerminalEstablishedErasedField, scalar_fields};
    use crate::boundary::values::{
        StructuralByteSequenceRuntimeField, StructuralRuntimePlace, StructuralScalarRuntimeField,
    };
    use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
    use crate::embedding::instance::{ComponentBindings, TerminalProcessExitAdmission};
    use crate::embedding::program::ProgramDeclarations;
    use crate::engine::custody::{
        bind_affine_frontier, bind_arguments, bind_entry_claims, bind_structural_arguments,
        bind_structural_primitive_values, verified_structural_place,
    };
    use crate::storage::activation_storage::RuntimeActivationStorage;
    use crate::storage::byte_sequences::binding::ByteSequenceBinding;
    use crate::storage::provider_storage::RuntimeProviderStorage;
    use crate::storage::reference::{AggregateBacking, ReferenceReferent};
    use crate::storage::runtime_rows::RuntimeRows;
    use crate::storage::scalar_array::initialization::ArrayInitialization;
    use crate::storage::scalar_storage::ScalarStorageRows;
    use crate::storage::structural_identities::LocalStructuralIdentities;
    use crate::storage::structural_storage::HostStructuralPayload;
    use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, ClaimId, EdgeId, IntegerType, IntegerValue, MachineId, PlaceId,
        StructuralTypeId, ValueId,
    };
    use std::collections::{BTreeMap, BTreeSet};
    use terminal_psi::{
        OperationKind, StructuralAffineDiscard, StructuralMultiplicity, StructuralOperationResult,
        StructuralPathSegment, StructuralTypeDeclaration, TerminalAccessViewInput, Terminator,
    };
    use terminal_semantics::validate_empty_erased_invocation_inputs;
    use terminal_work::ExecutionMeter;

    pub(crate) enum TerminatorFlow {
        Continue,
        Yield(TerminalExecutionStatus),
    }

    pub(crate) enum OperationFlow {
        Advance,
        Redispatch,
        Yield(TerminalExecutionStatus),
    }

    pub struct TerminalExecution<'artifact> {
        pub(crate) float_evaluation: crate::float_result_policy::FloatEvaluation,
        pub(crate) issued_layout_target: Option<Box<crate::layout_target::IssuedLayoutTarget>>,
        /// Concrete reference types at the checked call's exact argument storage homes.
        /// Used only while preparing that call, before the callee starts.
        pub(crate) opened_call_references: RuntimeRows<StructuralRuntimePlace, StructuralTypeId>,
        pub(crate) call_observations: Option<Box<crate::call_observations::CallObservations>>,
        pub(crate) scalar_applications: Option<psi_scalar_applications::ScalarApplicationValues>,
        pub(crate) scalar_entry_checks: Option<psi_scalar_applications::ScalarEntryChecks>,
        pub(crate) entry_results: Option<crate::boundary::entry_results::EntryResults>,
        pub(crate) account: Option<EvaluationInvocationAccount>,
        pub(crate) failure: Option<TerminalInterpretError>,
        pub(crate) provider_storage: RuntimeProviderStorage,
        pub(crate) entry_storage_open: bool,
        pub(crate) entry_reference_backings:
            Option<crate::storage::reference::EntryReferenceBackings>,
        pub(crate) activation_storage: RuntimeActivationStorage,
        pub(crate) program:
            std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
        pub(crate) x86_flags: Option<crate::boundary::effects::TerminalX86FlagsEnvironment>,
        pub(crate) memory_ordering: Option<crate::TerminalMemoryOrderingEnvironment>,
        pub(crate) processor_state: Option<crate::TerminalProcessorStateEnvironment>,
        pub(crate) boundary_supplies:
            BTreeMap<BoundaryMachineId, crate::boundary::effects::AdmittedBoundarySupply>,
        pub(crate) native_code_layouts:
            Option<std::sync::Arc<crate::TerminalNativeCodeLayoutEnvironment>>,
        pub(crate) values: RuntimeRows<ValueId, TerminalScalarValue>,
        pub(crate) structural_values: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) linear_homes: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) borrowed_entry_storage: Vec<(u32, PlaceId, TerminalStructuralValue)>,
        pub(crate) private_entry_ram:
            Vec<crate::storage::reference::placed::PrivateEntryRamAllocation>,
        pub(crate) aggregate_argument_backings: RuntimeRows<PlaceId, AggregateBacking>,
        pub(crate) original_storage_roots:
            RuntimeRows<StructuralRuntimePlace, OriginalStorageAllocation>,
        pub(crate) original_byte_cells: RuntimeRows<(u64, usize), OriginalByteCell>,
        pub(crate) reference_referents: RuntimeRows<StructuralRuntimePlace, ReferenceReferent>,
        pub(crate) retired_descriptor_homes: Vec<StructuralRuntimePlace>,
        pub(crate) retired_structural_homes:
            Vec<(PlaceId, TerminalStructuralValue, Option<ReferenceReferent>)>,
        pub(crate) structural_primitive_storage: ScalarStorageRows<StructuralRuntimePlace>,
        pub(crate) structural_primitive_entry_places: RuntimeRows<u32, StructuralRuntimePlace>,
        pub(crate) local_structural_identities: LocalStructuralIdentities,
        pub(crate) next_scalar_collection_identity: u64,
        pub(crate) structural_scalar_fields: ScalarStorageRows<StructuralScalarRuntimeField>,
        pub(crate) structural_byte_sequence_fields:
            RuntimeRows<StructuralByteSequenceRuntimeField, ByteSequenceBinding>,
        pub(crate) structural_element_view_fields:
            RuntimeRows<StructuralRuntimePlace, crate::storage::element_views::ElementView>,
        pub(crate) structural_byte_descriptors:
            RuntimeRows<StructuralRuntimePlace, ByteSequenceBinding>,
        pub(crate) structural_byte_storage:
            RuntimeRows<StructuralRuntimePlace, StructuralByteArrayStorage>,
        pub(crate) array_initialization: ArrayInitialization,
        pub(crate) structural_cases: RuntimeRows<StructuralRuntimePlace, StructuralCaseContents>,
        /// Concrete record storage installed at an authenticated package field.
        pub(crate) package_owner_storage:
            RuntimeRows<StructuralRuntimePlace, semantic_vocabulary::StructuralTypeId>,
        pub(crate) structural_host_atoms:
            RuntimeRows<StructuralRuntimePlace, HostStructuralPayload>,
        pub(crate) component_byte_arrays:
            RuntimeRows<StructuralRuntimePlace, crate::component_byte_loans::ComponentByteArray>,
        pub(crate) component_lent_host_atoms: RuntimeRows<StructuralRuntimePlace, ()>,
        pub(crate) component_borrowed_addresses: RuntimeRows<
            crate::storage::storage_addresses::ScalarStorageAddressKey,
            crate::storage::storage_addresses::ScalarStorageAddress,
        >,
        pub(crate) next_host_atom_collection_size: usize,
        pub(crate) scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings,
        pub(crate) byte_sequence_values: RuntimeRows<PlaceId, ByteSequenceBinding>,
        pub(crate) primitive_loan_values:
            RuntimeRows<PlaceId, crate::storage::primitive_storage::PrimitiveLoan>,
        pub(crate) element_view_values:
            RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
        pub(crate) live_affine_frontier: BTreeSet<StructuralAffineDiscard>,
        pub(crate) access_view_occurrences: BTreeMap<TerminalAccessViewInput, AccessViewOccurrence>,
        pub(crate) live_claims: BTreeMap<ClaimId, LiveClaim>,
        pub(crate) current_machine: MachineId,
        pub(crate) current: BlockId,
        pub(crate) next_operation: usize,
        pub(crate) call_stack: crate::frame_store::Frames<SuspendedCall>,
        pub(crate) awaiting_effect: Option<Box<crate::engine::calls::PendingBoundaryCall>>,
        pub(crate) last_park: u64,
        // A prepared child keeps its own control across steps. A caller cannot
        // supply another producer's pending answer at the same instruction.
        pub(crate) owned_activations: crate::activation::OwnedActivations,
        pub(crate) owned_step: Option<crate::activation::StepControl>,
        pub(crate) result: Option<TerminalExecutionResult>,
        pub(crate) returned_byte_sequence: Option<ByteSequenceBinding>,
        pub(crate) returned_element_view: Option<crate::storage::element_views::ElementView>,
        pub(crate) returned_claims: Vec<terminal_psi::StructuralResultClaimBinding>,
        pub(crate) crash: Option<TerminalCrash>,
        pub(crate) external_completion:
            Option<crate::boundary::results::TerminalExternalCompletion>,
        pub(crate) external_demands:
            Vec<crate::engine::capabilities::TerminalExternalCompletionDemand>,
        pub(crate) external_bindings: BTreeMap<BoundaryMachineId, TerminalProcessExitAdmission>,
        pub(crate) process_domain:
            Option<std::sync::Arc<crate::embedding::instance::SimulatedProcessDomain>>,
        pub(crate) established_erased_fields: Vec<TerminalEstablishedErasedField>,
        pub(crate) effects: Vec<TerminalEffect>,
        pub(crate) failed_call_result: Option<SuspendedCallResult>,
        pub(crate) failed_return: Option<FailedReturn>,
        _frame_storage: Option<EvaluationStorageLease>,
    }

    pub(crate) struct SuspendedCall {
        // A retired producer only witnesses a return made by this call.
        pub(crate) retired_structural_homes:
            Vec<(PlaceId, TerminalStructuralValue, Option<ReferenceReferent>)>,
        pub(crate) access_view_occurrences: BTreeMap<TerminalAccessViewInput, AccessViewOccurrence>,
        pub(crate) loan_completions: Vec<terminal_psi::LoanCompletion>,
        pub(crate) values: RuntimeRows<ValueId, TerminalScalarValue>,
        pub(crate) structural_values: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) linear_homes: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) aggregate_argument_backings: RuntimeRows<PlaceId, AggregateBacking>,
        pub(crate) scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings,
        pub(crate) byte_sequence_values: RuntimeRows<PlaceId, ByteSequenceBinding>,
        pub(crate) primitive_loan_values:
            RuntimeRows<PlaceId, crate::storage::primitive_storage::PrimitiveLoan>,
        pub(crate) element_view_values:
            RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
        pub(crate) live_affine_frontier: BTreeSet<StructuralAffineDiscard>,
        pub(crate) live_claims: BTreeMap<ClaimId, LiveClaim>,
        pub(crate) current_machine: MachineId,
        pub(crate) current: BlockId,
        pub(crate) next_operation: usize,
        pub(crate) result: SuspendedCallResult,
        pub(crate) _frame_storage: Option<EvaluationStorageLease>,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(crate) struct LiveClaim {
        pub(crate) place: Option<PlaceId>,
        pub(crate) path: Vec<StructuralPathSegment>,
        pub(crate) multiplicity: Option<StructuralMultiplicity>,
    }

    impl LiveClaim {
        pub(crate) fn path_multiplicity(
            path: &[StructuralPathSegment],
            declared: StructuralMultiplicity,
        ) -> StructuralMultiplicity {
            if path.is_empty() {
                declared
            } else {
                StructuralMultiplicity::Linear
            }
        }

        pub(crate) fn at(
            place: PlaceId,
            path: Vec<StructuralPathSegment>,
            declared: StructuralMultiplicity,
        ) -> Self {
            let multiplicity = Self::path_multiplicity(&path, declared);
            Self {
                place: Some(place),
                path,
                multiplicity: Some(multiplicity),
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum ResultClaimOrigin {
        CalleeReturn,
        CheckedProvider,
    }

    impl ResultClaimOrigin {
        pub(crate) fn result_qualifications_match(
            self,
            result: &terminal_psi::StructuralOperationResult,
            declared: &[semantic_vocabulary::StructuralDomainId],
        ) -> bool {
            let mut expected = declared.to_vec();
            if self == Self::CheckedProvider {
                for establishment in &result.qualification_establishments {
                    if !expected.contains(&establishment.domain) {
                        expected.push(establishment.domain);
                    }
                }
                expected.sort();
            }
            result.qualifications == expected
        }

        pub(crate) fn result_projected_qualifications_match(
            self,
            result: &terminal_psi::StructuralOperationResult,
            declared: &[terminal_psi::StructuralPathQualification],
            preserved: &[terminal_psi::StructuralPathQualification],
        ) -> bool {
            if self != Self::CalleeReturn && !preserved.is_empty() {
                return false;
            }
            if self == Self::CheckedProvider {
                result
                    .projected_qualifications
                    .iter()
                    .all(|row| declared.contains(row))
            } else {
                let mut expected = declared.to_vec();
                expected.extend_from_slice(preserved);
                expected.sort();
                expected.dedup();
                result.projected_qualifications == expected
            }
        }
    }

    pub(crate) enum SuspendedCallResult {
        Scalar(ValueId),
        Unit,
        NoNormal {
            callee: MachineId,
            edge: EdgeId,
        },
        ExternalCompletion {
            boundary: semantic_vocabulary::BoundaryMachineId,
            edge: EdgeId,
        },
        Structural {
            result: StructuralOperationResult,
            opened_owner: Option<semantic_vocabulary::CallableContractId>,
            claim_origin: ResultClaimOrigin,
            expected_reference_backings: Vec<Vec<crate::storage::reference::ReferenceBacking>>,
            preserved_projected_qualifications: Vec<terminal_psi::StructuralPathQualification>,
            profile_completion:
                Option<crate::storage::provider_storage::profiles::PendingResourceProfile>,
        },
        OwnedCleanups {
            remaining: std::vec::IntoIter<terminal_psi::TerminalAffineCleanupAction>,
            continuation: CleanupContinuation,
        },
    }

    pub(crate) enum CleanupContinuation {
        Return(CompletedReturn),
        Successor {
            target: BlockId,
            bindings: crate::engine::terminators::block_bindings::BlockBindings,
        },
    }

    pub(crate) struct CompletedReturn {
        pub(crate) value: TerminalExecutionResult,
        pub(crate) returned_claims: Vec<terminal_psi::StructuralResultClaimBinding>,
        pub(crate) destination: Option<StructuralOperationResult>,
        pub(crate) rebound_claims: Option<BTreeMap<ClaimId, LiveClaim>>,
        pub(crate) byte_sequence: Option<ByteSequenceBinding>,
        pub(crate) element_view: Option<crate::storage::element_views::ElementView>,
    }

    impl CompletedReturn {
        pub(crate) fn plain(value: TerminalExecutionResult) -> Self {
            Self {
                value,
                returned_claims: Vec::new(),
                destination: None,
                rebound_claims: None,
                byte_sequence: None,
                element_view: None,
            }
        }
    }

    pub(crate) struct FailedReturn {
        pub(crate) _completed: CompletedReturn,
        pub(crate) _expected: Option<SuspendedCallResult>,
        pub(crate) _loan_completions: Vec<terminal_psi::LoanCompletion>,
    }

    macro_rules! dispatch_operations {
    (
        $receiver:ident, $operation:ident, $kind:expr;
        literal { $( $pat:pat => $body:block )* }
        dispatch { $( $($variant:ident)|+ => $tail:ident $method:ident ),* $(,)? }
    ) => {
        match $kind {
            $( $pat => $body )*
            $(
                $( OperationKind::$variant { .. } )|+ => {
                    dispatch_operations!(@body $receiver, $operation, $tail, $method)
                }
            )*
        }
    };
    ( @body $receiver:ident, $operation:ident, advance, $method:ident ) => {
        {
            $receiver.$method($operation)?;
            OperationFlow::Advance
        }
    };
    ( @body $receiver:ident, $operation:ident, flow, $method:ident ) => {
        {
            $receiver.$method($operation)?
        }
    };
}

    macro_rules! operation_kind {
    ($operation:expr => $variant:ident $($fields:tt)*) => {
        let OperationKind::$variant $($fields)* = &$operation.kind else {
            return Err($crate::boundary::errors::malformed());
        };
    };
}

    pub(crate) use operation_kind;

    macro_rules! dispatched_operation {
    ($operation:expr => $variant:ident $($fields:tt)*) => {
        let OperationKind::$variant $($fields)* = $operation.kind else {
            unreachable!(
                "dispatched operation kind mismatch: {}",
                stringify!($variant)
            )
        };
    };
}

    pub(crate) use dispatched_operation;

    macro_rules! frame_field_mut {
        ($execution:ident, $depth:expr, $field:ident) => {
            if $depth == $execution.call_stack.current() {
                &mut $execution.$field
            } else {
                &mut $execution
                    .call_stack
                    .get_mut($depth)
                    .ok_or($crate::boundary::errors::malformed())?
                    .$field
            }
        };
    }

    pub(crate) use frame_field_mut;

    impl<'artifact> TerminalExecution<'artifact> {
        fn trace_scalar_state(&self, event: std::fmt::Arguments<'_>) {
            static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            if !*ENABLED.get_or_init(|| std::env::var_os("OMEGA_TERMINAL_TRACE").is_some()) {
                return;
            }
            eprintln!(
                "Terminal trace machine={:?} block={:?} {event} scalar_values(first 128)={:?}",
                self.current_machine,
                self.current,
                self.values.iter().take(128).collect::<Vec<_>>(),
            );
        }

        /// Runtime geometry uses the descriptors retained by this execution's publication.
        pub(crate) fn closed_scalar(
            &self,
            scalar: semantic_vocabulary::ScalarType,
        ) -> Result<semantic_vocabulary::ClosedScalarType, TerminalInterpretError> {
            #[cfg(test)]
            if matches!(
                self.program.catalogs.as_ref(),
                crate::embedding::program::ProgramStorage::Fixture(_)
            ) {
                // Unsealed engine fixtures have no publication owner and never
                // enter production. They still must use a concrete descriptor.
                return semantic_vocabulary::ClosedScalarType::try_from(scalar)
                    .map_err(|_| crate::boundary::errors::malformed());
            }
            self.program
                .catalogs
                .closed_types()?
                .scalar(scalar)
                .map_err(
                    |cause| TerminalInterpretError::ScalarDescriptorNotRetained {
                        scalar_type: scalar,
                        cause,
                    },
                )
        }

        pub(crate) fn closed_integer(
            &self,
            integer: semantic_vocabulary::IntegerType,
        ) -> Result<semantic_vocabulary::ClosedIntegerType, TerminalInterpretError> {
            let semantic_vocabulary::ClosedScalarType::Integer(integer) =
                self.closed_scalar(semantic_vocabulary::ScalarType::Integer(integer))?
            else {
                return Err(crate::boundary::errors::malformed());
            };
            Ok(integer)
        }

        pub(crate) fn structural_types(
            &self,
        ) -> ProgramDeclarations<'_, StructuralTypeDeclaration> {
            self.program.structural_types()
        }

        pub(crate) fn structural_declaration(
            &self,
            structural_type: StructuralTypeId,
        ) -> Result<&StructuralTypeDeclaration, TerminalInterpretError> {
            self.program.structural_declaration(structural_type)
        }

        pub(crate) fn start_with_program(
            program: std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
            scalar_arguments: &[TerminalScalarValue],
            inputs: crate::boundary::structural_inputs::TerminalStructuralInputs<'_>,
            installation: Option<&TerminalRuntimeSupplies>,
            account: Option<EvaluationInvocationAccount>,
        ) -> Result<Self, TerminalInterpretError> {
            let current_machine = program.resolve_entry(installation)?;
            validate_empty_erased_invocation_inputs(&program.catalogs, current_machine).map_err(
                |reason| TerminalInterpretError::UnsuppliedErasedEntryInputs {
                    machine: current_machine,
                    reason,
                },
            )?;
            let frame_storage = account
                .as_ref()
                .map(|account| account.reserve_storage(1, 0))
                .transpose()
                .map_err(TerminalInterpretError::Storage)?;
            let access_view_occurrences = establish_access_view_inputs(
                &program.catalogs,
                current_machine,
                inputs.access_view_establishments,
                inputs.arguments,
            )?;
            let identity_roots = inputs
                .arguments
                .iter()
                .chain(
                    inputs
                        .access_view_establishments
                        .iter()
                        .map(|establishment| &establishment.referent),
                )
                .cloned()
                .collect::<Vec<_>>();
            let mut local_structural_identities = LocalStructuralIdentities::new(
                program
                    .machines()
                    .values()
                    .flat_map(|machine| machine.structural_places.iter()),
                &identity_roots,
            );
            Self::reserve_projected_host_identities(
                &program,
                inputs.projected_host_atoms,
                &mut local_structural_identities,
            )?;
            let machine = program
                .machines()
                .get(&current_machine)
                .ok_or(TerminalInterpretError::VerifiedEntryMachineMissing)?;
            let current = machine.entry;
            if machine
                .parameters
                .iter()
                .any(|parameter| !parameter.qualifications.is_empty())
            {
                return Err(TerminalInterpretError::ScalarEntryQualificationUnsupported);
            }
            let values = bind_arguments(&machine.parameters, scalar_arguments, account.as_ref())?;
            let structural_values = bind_structural_arguments(
                &machine.structural_parameters,
                inputs.arguments,
                account.as_ref(),
            )?;
            let live_affine_frontier = bind_affine_frontier(
                &machine.structural_parameters,
                &structural_values,
                &program.structural_types(),
            )?;
            let live_claims = bind_entry_claims(
                &machine.entry_claims,
                &machine.content_entry_claims,
                &machine.structural_parameters,
                &structural_values,
            )?;
            let mut borrowed_entry_storage = Vec::new();
            for (index, (parameter, value)) in machine
                .structural_parameters
                .iter()
                .zip(inputs.arguments)
                .enumerate()
            {
                if parameter.access == terminal_psi::StructuralAccess::Owned {
                    continue;
                }
                let argument_index = u32::try_from(index).map_err(|_| malformed())?;
                borrowed_entry_storage.push((argument_index, parameter.place, value.clone()));
            }
            let mut execution = Self {
                failure: None,
                x86_flags: installation.and_then(|supplies| supplies.x86_flags),
                memory_ordering: installation.and_then(|supplies| supplies.memory_ordering),
                processor_state: installation.and_then(|supplies| supplies.processor_state.clone()),
                activation_storage: RuntimeActivationStorage::new(account.as_ref()),
                program: std::sync::Arc::clone(&program),
                boundary_supplies: installation
                    .map(|installation| installation.supplies.clone())
                    .unwrap_or_default(),
                native_code_layouts: installation
                    .and_then(|supplies| supplies.native_code_layouts.clone()),
                values,
                borrowed_entry_storage,
                structural_values,
                linear_homes: RuntimeRows::new(account.as_ref()),
                aggregate_argument_backings: RuntimeRows::new(account.as_ref()),
                original_storage_roots: RuntimeRows::new(account.as_ref()),
                original_byte_cells: RuntimeRows::new(account.as_ref()),
                reference_referents: RuntimeRows::new(account.as_ref()),
                structural_element_view_fields: RuntimeRows::new(account.as_ref()),
                structural_byte_descriptors: RuntimeRows::new(account.as_ref()),
                structural_primitive_storage: ScalarStorageRows::new(account.as_ref()),
                structural_primitive_entry_places: RuntimeRows::new(account.as_ref()),
                local_structural_identities,
                next_scalar_collection_identity: 1024,
                retired_descriptor_homes: Vec::new(),
                retired_structural_homes: Vec::new(),
                structural_scalar_fields: ScalarStorageRows::new(account.as_ref()),
                private_entry_ram: Vec::new(),
                provider_storage: RuntimeProviderStorage::new(account.as_ref()),
                entry_storage_open: true,
                entry_reference_backings: None,
                structural_byte_sequence_fields: RuntimeRows::new(account.as_ref()),
                structural_byte_storage: RuntimeRows::new(account.as_ref()),
                array_initialization: ArrayInitialization::new(account.as_ref()),
                structural_cases: RuntimeRows::new(account.as_ref()),
                package_owner_storage: RuntimeRows::new(account.as_ref()),
                structural_host_atoms: RuntimeRows::new(account.as_ref()),
                component_byte_arrays: RuntimeRows::new(account.as_ref()),
                component_lent_host_atoms: RuntimeRows::new(account.as_ref()),
                component_borrowed_addresses: RuntimeRows::new(account.as_ref()),
                next_host_atom_collection_size: 1024,
                scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings::new(
                    account.as_ref(),
                ),
                byte_sequence_values: RuntimeRows::new(account.as_ref()),
                primitive_loan_values: RuntimeRows::new(account.as_ref()),
                element_view_values: RuntimeRows::new(account.as_ref()),
                live_affine_frontier,
                live_claims,
                access_view_occurrences,
                current_machine,
                current,
                opened_call_references: RuntimeRows::new(account.as_ref()),
                next_operation: 0,
                entry_results: None,
                scalar_applications: None,
                scalar_entry_checks: None,
                call_stack: crate::frame_store::Frames::new(),
                awaiting_effect: None,
                last_park: 0,
                owned_activations: crate::activation::OwnedActivations::new(account.as_ref()),
                owned_step: None,
                result: None,
                returned_byte_sequence: None,
                returned_element_view: None,
                returned_claims: Vec::new(),
                crash: None,
                external_completion: None,
                external_demands: Vec::new(),
                external_bindings: BTreeMap::new(),
                process_domain: None,
                established_erased_fields: inputs.established_erased_fields.to_vec(),
                effects: Vec::new(),
                call_observations: None,
                float_evaluation: Default::default(),
                issued_layout_target: None,
                failed_call_result: None,
                failed_return: None,
                _frame_storage: frame_storage,
                account,
            };
            for argument_index in inputs.zero_initialized_arguments {
                let parameter = machine
                    .structural_parameters
                    .get(*argument_index as usize)
                    .ok_or(TerminalInterpretError::ZeroInitializedArgumentInvalid {
                        argument_index: *argument_index,
                    })?;
                let value =
                    verified_structural_place(&execution.structural_values, parameter.place)
                        .cloned()?;
                let identities = &program.catalogs.identities;
                let established_fields = inputs
                    .established_erased_fields
                    .iter()
                    .filter(|field| field.argument_index == *argument_index)
                    .map(|field| -> Result<_, TerminalInterpretError> {
                        let field_path = field
                            .field_path
                            .iter()
                            .map(|segment| identities.index_of(segment))
                            .collect::<Option<Vec<_>>>()
                            .ok_or(malformed())?;
                        let carrier_type_identity = identities
                            .index_of(&field.carrier_type_identity)
                            .ok_or(malformed())?;
                        Ok(terminal_semantics::EstablishedErasedStructuralField {
                            field_path,
                            carrier_type_identity,
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                execution.materialize_zeroed_structural_storage_with_established_fields(
                    parameter.place,
                    &value,
                    &established_fields,
                )?;
            }
            if !inputs.zero_initialized_scalar_overrides.is_empty() {
                scalar_fields::apply_zero_initialized_overrides(
                    machine,
                    &program.structural_types(),
                    &execution.structural_values,
                    inputs.zero_initialized_scalar_overrides,
                    &mut execution.structural_scalar_fields,
                    inputs.zero_initialized_arguments,
                )?;
            }
            execution.bind_structural_contents(inputs.contents)?;
            let initialized_arguments = inputs
                .zero_initialized_arguments
                .iter()
                .copied()
                .chain(
                    inputs
                        .contents
                        .iter()
                        .map(|contents| contents.argument_index),
                )
                .collect::<Vec<_>>();
            let primitive_storage = execution.structural_primitive_storage.take();
            let (storage, entry_places) = bind_structural_primitive_values(
                machine,
                &program.structural_types(),
                &execution.structural_values,
                inputs.primitive_values,
                primitive_storage,
                &initialized_arguments,
                execution.account.as_ref(),
            )?;
            execution.structural_primitive_storage = storage;
            execution.structural_primitive_entry_places = entry_places;
            let scalar_fields = execution.structural_scalar_fields.take();
            execution.structural_scalar_fields = scalar_fields::bind(
                machine,
                &program.structural_types(),
                &execution.structural_values,
                inputs.scalar_fields,
                scalar_fields,
                &initialized_arguments,
            )?;
            execution.establish_private_entry_ram(
                inputs.private_entry_ram,
                inputs.access_view_establishments,
            )?;
            execution.bind_projected_host_atoms(machine, inputs.projected_host_atoms)?;
            // The static claims protected argument storage while it was being
            // installed. Only claims under its selected cases enter execution.
            for entry in &machine.entry_claims {
                if !crate::boundary::structural_inputs::case_membership::case_projection_is_active(
                    &program.structural_types(),
                    &execution.structural_values,
                    &execution
                        .array_initialization
                        .cases(&execution.structural_cases),
                    entry.input,
                    &entry.path,
                )? {
                    execution.live_claims.remove(&entry.claim);
                }
            }
            Ok(execution)
        }

        /// Resolve an empty inline record without lending authority from a
        /// descriptor crossing, active case or unproved runtime coordinate.
        pub(crate) fn projected_empty_host_value(
            &self,
            root: &TerminalStructuralValue,
            path: &[StructuralPathSegment],
        ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
            if path
                .iter()
                .any(|step| !matches!(step, StructuralPathSegment::Field(_)))
            {
                return Err(malformed());
            }
            self.inline_empty_host_value(root, path)
        }

        /// The caller establishes every active case before reading a projected host value.
        pub(crate) fn inline_empty_host_value(
            &self,
            root: &TerminalStructuralValue,
            path: &[StructuralPathSegment],
        ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
            if !terminal_semantics::projection_stays_in_inline_storage(
                self.structural_types().values(),
                root.structural_type,
                path,
            ) {
                return Err(malformed());
            }
            let structural_type = crate::engine::custody::resolve_structural_path_type(
                &self.structural_types(),
                root.structural_type,
                path,
            )?;
            let declaration = self.structural_declaration(structural_type)?;
            if !matches!(
                &declaration.shape,
                terminal_psi::StructuralTypeShape::Record {
                    fields,
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                } if fields.is_empty()
            ) || !declaration.no_code_affine_cleanup
                || declaration.owns_linear_claim
                || declaration.nominal_cleanup.is_some()
            {
                return Err(malformed());
            }
            let (qualifications, projected_qualifications) =
                terminal_psi::StructuralPathQualification::select(
                    &root.qualifications,
                    &root.projected_qualifications,
                    path,
                );
            let mut selected = TerminalStructuralValue {
                opaque_identity: root.opaque_identity,
                structural_type,
                qualifications,
                projected_qualifications,
                path: root.path.clone(),
            };
            selected.path.extend_from_slice(path);
            let described = crate::storage::structural_storage::contents::describe(
                self,
                &selected,
                terminal_psi::StructuralAccess::SharedBorrow,
                None,
            )?;
            if !described.leaves.is_empty()
                || described.requires_atomic_storage
                || described.requires_erased_establishment
            {
                return Err(malformed());
            }
            Ok(selected)
        }

        fn reserve_projected_host_identities(
            program: &crate::embedding::program::AdmittedTerminalProgram<'_>,
            atoms: &[crate::TerminalProjectedHostAtom],
            identities: &mut LocalStructuralIdentities,
        ) -> Result<(), TerminalInterpretError> {
            // A single token or a list already in strictly increasing order needs no scratch.
            if atoms
                .windows(2)
                .all(|pair| pair[0].value.opaque_identity < pair[1].value.opaque_identity)
            {
                for atom in atoms {
                    identities.reserve_projected_host_at_entry(&atom.value)?;
                }
                return Ok(());
            }
            // Copies can share an issued value, while each copy has its own storage home.
            let mut payloads: Vec<_> = atoms.iter().map(|atom| &atom.value).collect();
            payloads.sort_unstable_by_key(|value| value.opaque_identity);
            for copies in
                payloads.chunk_by(|left, right| left.opaque_identity == right.opaque_identity)
            {
                let first = copies[0];
                if copies.len() > 1
                    && (program
                        .structural_declaration(first.structural_type)?
                        .multiplicity
                        != StructuralMultiplicity::Unrestricted
                        || copies[1..].iter().any(|copy| *copy != first))
                {
                    return Err(TerminalInterpretError::StructuralArgumentAliasing(
                        first.opaque_identity,
                    ));
                }
                identities.reserve_projected_host_at_entry(first)?;
            }
            Ok(())
        }

        fn bind_projected_host_atoms(
            &mut self,
            machine: &terminal_psi::TerminalMachine,
            atoms: &[crate::TerminalProjectedHostAtom],
        ) -> Result<(), TerminalInterpretError> {
            fn host_home_overlaps<Value>(
                rows: &RuntimeRows<StructuralRuntimePlace, Value>,
                home: &StructuralRuntimePlace,
            ) -> bool {
                if crate::storage::structural_storage::cells(rows, home)
                    .next()
                    .is_some()
                {
                    return true;
                }
                let mut ancestor = home.clone();
                while ancestor.path.pop().is_some() {
                    if rows.contains_key(&ancestor) {
                        return true;
                    }
                }
                false
            }

            if atoms.is_empty() {
                return Ok(());
            }
            // The owned arguments can acquire whole-value payloads later.
            // Index their homes before admitting any projected payload.
            let mut owned_homes = RuntimeRows::new(self.account.as_ref());
            for parameter in &machine.structural_parameters {
                if parameter.access == terminal_psi::StructuralAccess::Owned {
                    let value =
                        verified_structural_place(&self.structural_values, parameter.place)?;
                    owned_homes.insert(StructuralRuntimePlace::from(value), ())?;
                }
            }

            for atom in atoms {
                let parameter = machine
                    .structural_parameters
                    .get(atom.argument_index as usize)
                    .ok_or_else(malformed)?;
                if parameter.access == terminal_psi::StructuralAccess::Owned {
                    return Err(malformed());
                }
                let root = verified_structural_place(&self.structural_values, parameter.place)?;
                let selected = self.projected_empty_host_value(root, &atom.path)?;
                if !atom.value.path.is_empty()
                    || atom.value.structural_type != selected.structural_type
                    || atom.value.qualifications != selected.qualifications
                    || atom.value.projected_qualifications != selected.projected_qualifications
                {
                    return Err(malformed());
                }
                let home = StructuralRuntimePlace::from(&selected);
                if host_home_overlaps(&owned_homes, &home)
                    || host_home_overlaps(&self.structural_host_atoms, &home)
                {
                    return Err(malformed());
                }
                self.structural_host_atoms.insert(
                    home,
                    HostStructuralPayload::Opaque(atom.value.opaque_identity),
                )?;
            }
            Ok(())
        }

        pub(crate) fn retain_host_structural_payloads(
            &mut self,
            inputs: crate::boundary::structural_inputs::TerminalStructuralInputs<'_>,
        ) -> Result<(), TerminalInterpretError> {
            let machine = self.program.machine(self.current_machine)?;
            for (index, (parameter, value)) in machine
                .structural_parameters
                .iter()
                .zip(inputs.arguments)
                .enumerate()
            {
                let index = index as u32;
                if parameter.access != terminal_psi::StructuralAccess::Owned
                    || inputs.zero_initialized_arguments.contains(&index)
                    || crate::boundary::effects::results::requires_materialized_host_custody(
                        &self.structural_types(),
                        parameter.structural_type,
                    )
                {
                    continue;
                }
                let materialized = inputs
                    .contents
                    .iter()
                    .any(|contents| contents.argument_index == index)
                    || inputs
                        .scalar_fields
                        .iter()
                        .any(|field| field.argument_index == index)
                    || inputs
                        .boolean_fields
                        .iter()
                        .any(|field| field.argument_index == index)
                    || inputs
                        .primitive_values
                        .iter()
                        .any(|value| value.argument_index == index)
                    || inputs
                        .byte_arrays
                        .iter()
                        .any(|value| value.argument_index == index);
                let payload = if materialized {
                    HostStructuralPayload::Materialized(value.opaque_identity)
                } else {
                    HostStructuralPayload::Opaque(value.opaque_identity)
                };
                self.structural_host_atoms
                    .insert(StructuralRuntimePlace::from(value), payload)?;
            }
            Ok(())
        }

        pub fn effects(&self) -> &[TerminalEffect] {
            &self.effects
        }

        pub(crate) fn is_finished(&self) -> bool {
            self.result.is_some() || self.crash.is_some() || self.external_completion.is_some()
        }

        pub(crate) fn result(&self) -> Option<&TerminalExecutionResult> {
            self.result.as_ref()
        }

        pub(crate) fn scalar_value(
            &self,
            value: ValueId,
        ) -> Result<TerminalScalarValue, TerminalInterpretError> {
            let scalar = self
                .values
                .get(&value)
                .cloned()
                .ok_or(TerminalInterpretError::VerifiedValueMissing(value))?;
            if let TerminalScalarValue::Callable {
                contract,
                descriptor,
            } = scalar
                && (self
                    .program
                    .catalogs
                    .execution
                    .callables
                    .contract(contract)
                    .is_none()
                    || self
                        .program
                        .catalogs
                        .execution
                        .callables
                        .descriptor(descriptor)
                        .is_none_or(|selected| selected.contract != contract))
            {
                return Err(malformed());
            }
            Ok(scalar)
        }

        pub(crate) fn unsigned_integer_value(
            &self,
            value: ValueId,
            expected_type: IntegerType,
        ) -> Result<u64, TerminalInterpretError> {
            let TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(value),
            } = self.scalar_value(value)?
            else {
                return Err(malformed());
            };
            if scalar_type != expected_type {
                return Err(malformed());
            }
            u64::try_from(value).map_err(|_| malformed())
        }

        pub(crate) fn structural_value(
            &self,
            place: PlaceId,
        ) -> Result<&TerminalStructuralValue, TerminalInterpretError> {
            self.structural_values.require(&place)
        }

        pub(crate) fn live_structural_values(
            &self,
        ) -> impl Iterator<Item = &TerminalStructuralValue> {
            self.structural_values
                .values()
                .chain(
                    self.call_stack
                        .values()
                        .flat_map(|frame| frame.structural_values.values()),
                )
                .chain(self.result.iter().filter_map(|result| match result {
                    crate::TerminalExecutionResult::Structural(result) => Some(&result.value),
                    _ => None,
                }))
        }

        pub(crate) fn scalar_values_at(
            &self,
            arguments: &[ValueId],
        ) -> Result<Vec<TerminalScalarValue>, TerminalInterpretError> {
            arguments
                .iter()
                .map(|argument| self.scalar_value(*argument))
                .collect()
        }

        pub fn live_affine_frontier(&self) -> impl Iterator<Item = &StructuralAffineDiscard> + '_ {
            self.live_affine_frontier.iter()
        }

        pub fn live_affine_discard_at(&self, place: PlaceId) -> Option<&StructuralAffineDiscard> {
            self.live_affine_frontier
                .iter()
                .find(|entry| entry.place == place)
        }

        pub(crate) fn mint_staged(
            &self,
            cursor: &mut Option<u64>,
            structural_type: StructuralTypeId,
        ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
            Ok(TerminalStructuralValue::minted(
                self.local_structural_identities.allocate_staged(cursor)?,
                structural_type,
                Vec::new(),
            ))
        }

        pub fn resume(
            &mut self,
            meter: &mut dyn ExecutionMeter,
            handler: &mut impl TerminalEffectHandler,
        ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
            self.resume_with_components(meter, handler, &mut ComponentBindings::new())
        }

        pub(crate) fn resume_with_components(
            &mut self,
            meter: &mut dyn ExecutionMeter,
            handler: &mut impl TerminalEffectHandler,
            components: &mut ComponentBindings<'_, 'artifact>,
        ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
            if let Some(failure) = &self.failure {
                return Err(failure.clone());
            }
            let entry_capture = if self.entry_storage_open {
                self.entry_storage_open = false;
                self.capture_entry_reference_backings()
            } else {
                Ok(())
            };
            let outcome = entry_capture
                .and_then(|()| self.resume_operations(meter, handler, components))
                .map_err(|error| {
                    let operation = self
                        .program
                        .machines()
                        .get(&self.current_machine)
                        .and_then(|machine| machine.block(&self.current))
                        .and_then(|block| block.operations.get(self.next_operation));
                    TerminalInterpretError::ExecutionSite {
                        machine: self.current_machine,
                        block: self.current,
                        operation: operation.map(|operation| operation.id),
                        operation_tag: operation.map(|operation| {
                            terminal_semantics::OperationSemanticTag::for_operation(&operation.kind)
                        }),
                        cause: Box::new(error),
                    }
                });
            if let Err(error) = &outcome {
                self.failure = Some(error.clone());
            }
            outcome
        }

        fn resume_operations(
            &mut self,
            meter: &mut dyn ExecutionMeter,
            handler: &mut impl TerminalEffectHandler,
            components: &mut ComponentBindings<'_, 'artifact>,
        ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
            if let Some(completion) = &self.external_completion {
                return Ok(TerminalExecutionStatus::ExternalCompletion(
                    completion.clone(),
                ));
            }
            if self.result.is_some() {
                self.retire_access_view_occurrences();
                let result = self.result.clone().expect("checked above");
                return Ok(TerminalExecutionStatus::Complete(result));
            }
            if let Some(crash) = &self.crash {
                return Ok(TerminalExecutionStatus::Crashed(crash.clone()));
            }

            let missing = self
                .external_demands
                .iter()
                .copied()
                .filter(|demand| {
                    !self
                        .external_bindings
                        .get(&demand.boundary)
                        .is_some_and(|admission| {
                            admission.answers(
                                self.program.identity.semantic(),
                                self.process_domain.as_ref(),
                                *demand,
                            )
                        })
                })
                .collect::<Vec<_>>();
            if !missing.is_empty() {
                return Err(TerminalInterpretError::UnboundExternalCompletions { missing });
            }

            let program = std::sync::Arc::clone(&self.program);
            loop {
                self.reclaim_orphan_scalar_records();
                // `TerminalMachine::block` scans the machine's blocks, so the
                // loop finds the current block once and again only after an
                // operation returns `Redispatch`, the one flow that moves
                // execution to another machine or block.
                let mut block = program.verified_block(self.current_machine, self.current)?;
                while let Some(operation) = block.operations.get(self.next_operation) {
                    self.collect_retired_descriptor_storage(None);
                    let pending_component = matches!(
                        &operation.kind,
                        terminal_psi::OperationKind::BoundaryCall { boundary, .. }
                            if components
                                .get(boundary)
                                .is_some_and(|binding| binding.pending_at(operation.id))
                    );
                    let pending_effect = self.awaiting_effect.as_ref().is_some_and(|pending| {
                        pending.site.operation == operation.id
                            && pending.site.machine == self.current_machine
                            && pending.site.block == self.current
                    });
                    let pending_reply = self
                        .owned_step
                        .as_ref()
                        .and_then(|control| control.stopped_at());
                    if let Some(site) = pending_reply
                        && (site.operation != operation.id
                            || site.block != self.current
                            || site.machine != self.current_machine
                            || site.program != program.identity)
                    {
                        return Err(malformed());
                    }
                    if pending_reply.is_none()
                        && !pending_component
                        && !pending_effect
                        && let Err(error) = meter.charge_operation(operation)
                    {
                        return meter_status(error);
                    }
                    let selected = self.select_operation_projections(operation)?;
                    let operation = selected.as_ref();
                    if self.call_observations.is_some()
                        && let Some(call) = terminal_psi::direct_call_parts(&operation.kind)
                    {
                        self.observe_direct_call(operation.id, call)?;
                    }
                    self.trace_scalar_state(format_args!("before operation {:?}", operation.kind));
                    let flow = dispatch_operations!(self, operation, operation.kind;
                                        literal {
                                        OperationKind::ReadScalarApplication { application } => {
                                            let value = self.scalar_applications.as_ref()
                                                .and_then(|values| values.value(application))
                                                .ok_or(TerminalInterpretError::UnclosedScalarApplication(application))?;
                                            let result = operation.result.scalar().ok_or(crate::boundary::errors::malformed())?;
                                            if result.scalar_type != value.scalar_type() {
                                                return Err(crate::boundary::errors::malformed());
                                            }
                                            self.values.insert(result.id, value)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::EstablishNativeCodeLayout { machine } => {
                                            self.execute_native_code_layout(operation, machine)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::FixedArrayLength { .. } => {
                                            let machine = self.program.machine(self.current_machine)?;
                                            let length = terminal_semantics::fixed_array_length(self.structural_types().values(), machine, operation)
                                                .ok().and_then(terminal_psi::ArrayExtent::literal)
                                                .ok_or(crate::boundary::errors::malformed())?;
                                            let result = operation.result.expect_scalar();
                                            let integer = result.scalar_type.as_integer().ok_or(crate::boundary::errors::malformed())?;
                                            self.values.insert(result.id, TerminalScalarValue::Integer {
                                                scalar_type: integer,
                                                value: semantic_vocabulary::IntegerValue::Unsigned(length.into()),
                                            })?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::StorageAlignment { ref source } => {
                                            self.execute_storage_alignment(operation, source)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::StorageAddress { ref source } => {
                                            self.execute_storage_address(operation, source)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::BorrowAt { .. } => {
                                            return Err(crate::engine::capabilities::native_address_borrow_error(
                                                &self.program, self.current_machine, operation,
                                            ));
                                        }
                                        OperationKind::UpgradeMutability { ref source } => {
                                            self.upgrade_mutability(operation, source)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::EstablishAccessReference { ref source, .. } => {
                                            self.establish_access_reference(operation, source)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::EstablishReference {
                                            ref source,
                                            storage,
                                        } => {
                                            self.establish_reference(operation, source, storage)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::ReleaseReference { source, ref path } => {
                                            self.release_reference(operation, source, path)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::PackedIntegerBinary { .. } | OperationKind::PackedIntegerUnary { .. } => {
                                            self.execute_packed_integer(operation)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::EstablishScalarArray { ref elements } => {
                                            self.execute_scalar_array_establishment(operation, elements)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::EstablishPrimitiveLocal { value, .. } => {
                                            self.execute_primitive_establishment(operation, value)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::PrimitiveScalarRead { source, ref path } => {
                                            self.execute_primitive_read(operation, source, path)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::BoundaryCall { .. } => {
                                            self.execute_boundary_call(operation, handler, meter, components)?
                                        }
                                        OperationKind::PortWrite { .. }
                                        | OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::PortWrite { .. }, .. } => {
                                            self.execute_port_write(operation, handler)?
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::MemoryFence { kind }, .. } => {
                                            if !matches!(operation.result, terminal_psi::OperationResult::Unit) { return Err(malformed()); }
                                            if self.memory_ordering.is_none_or(|model| !model.supports(kind)) {
                                                return Err(TerminalInterpretError::UnsupportedCapability(
                                                    crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                                                        operation: terminal_psi::RegisterOperation::MemoryFence(kind),
                                                    },
                                                ));
                                            }
                                            self.effects.push(crate::boundary::effects::TerminalEffect::MemoryFence { operation: operation.id, kind });
                                            OperationFlow::Advance
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::Read { register: terminal_psi::SystemRegister::Rflags }, .. } => {
                                            let image = self.x86_flags.ok_or(TerminalInterpretError::UnsupportedCapability(crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess { operation: terminal_psi::RegisterOperation::SystemRead(terminal_psi::SystemRegister::Rflags) }))?.snapshot();
                                            let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
                                            if scalar_type != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).map_err(|_| malformed())? { return Err(malformed()); }
                                            self.store_scalar(operation, TerminalScalarValue::Integer { scalar_type, value: IntegerValue::Unsigned(image.into()) })?
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::Write { register: terminal_psi::SystemRegister::Rflags, value }, .. } => {
                                            if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
                                                return Err(malformed());
                                            }
                                            let Some(mut environment) = self.x86_flags else {
                                                return Err(TerminalInterpretError::UnsupportedCapability(crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess { operation: terminal_psi::RegisterOperation::SystemWrite(terminal_psi::SystemRegister::Rflags) }));
                                            };
                                            let carrier = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).map_err(|_| malformed())?;
                                            let image = self.unsigned_integer_value(value, carrier)?;
                                            environment.restore_arithmetic_bits(image);
                                            self.x86_flags = Some(environment);
                                            OperationFlow::Advance
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::Read { register }, .. } => {
                                            self.execute_system_register_read(operation, register)?
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::Write { register, value }, .. } => {
                                            self.execute_system_register_write(operation, register, value)?
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::InterruptControl { kind }, .. } => {
                                            self.execute_interrupt_control(operation, kind)?
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::ModelSpecificRead { index }, .. } => {
                                            self.execute_msr_read(operation, index)?
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::ModelSpecificWrite { index, value }, .. } => {
                                            self.execute_msr_write(operation, index, value)?
                                        }
                                        OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::PortRead { port }, .. } => {
                                            self.execute_port_read(operation, port)?
                                        }
                                        OperationKind::ActivateTaskRegister { entries, ref gdt, ref task_state, selector, ref scratch, .. } => {
                                            self.execute_activate_task_register(operation, entries, gdt, task_state, selector, scratch)?
                                        }
                                        OperationKind::ReadTaskRegister { .. } => {
                                            self.execute_read_task_register(operation)?
                                        }
                                        OperationKind::ReloadSegmentDescriptors { entries, kind, ref gdt, selector, ref scratch, .. } => {
                                            self.execute_reload_segment_descriptors(operation, entries, kind, gdt, selector, scratch)?
                                        }
                                        OperationKind::ReadSegmentSelector { register, .. } => {
                                            self.execute_read_segment_selector(operation, register)?
                                        }
                                        OperationKind::GlobalDescriptorTable { operation: action, ref source, .. } => {
                                            self.execute_global_descriptor_table(operation, action, source)?
                                        }
                                        OperationKind::RegisterAccess { event, .. } => {
                                            return Err(TerminalInterpretError::UnsupportedCapability(
                                                crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                                                    operation: event.operation(),
                                                },
                                            ));
                                        }
                                        OperationKind::Call { .. } => {
                                            self.execute_call(operation, &program)?
                                        }
                                        OperationKind::SelectMachine { descriptor } => {
                                            let selected = program.catalogs.execution.callables.descriptor(descriptor).ok_or_else(malformed)?;
                                            let result = operation.result.scalar().ok_or_else(malformed)?;
                                            if result.scalar_type != semantic_vocabulary::ScalarType::Callable(selected.contract)
                                                || program.catalogs.execution.callables.contract(selected.contract).is_none() {
                                                return Err(malformed());
                                            }
                                            self.store_scalar(operation, TerminalScalarValue::Callable { contract: selected.contract, descriptor })?
                                        }
                                        OperationKind::SelectImplementation { table } => {
                                            self.execute_select_implementation(operation, table, &program)?
                                        }
                                        OperationKind::CallMachine { .. } => {
                                            self.execute_call_machine(operation, &program)?
                                        }
                                        OperationKind::CallDynamic { .. } => {
                                            self.execute_call_dynamic(operation, &program)?
                                        }
                                        OperationKind::WriteOnlyPrimitiveStore {
                                            destination,
                                            value,
                                            ref path,
                                            ..
                                        } => {
                                            self.execute_primitive_store(operation, destination, value, path)?;
                                            OperationFlow::Advance
                                        }
                                        OperationKind::AtomicFence { .. } => {
                                            OperationFlow::Advance
                                        }
                                        OperationKind::AtomicAccess {
                                            place,
                                            ref path,
                                            event,
                                            ..
                                        } => {
                                            self.execute_atomic_access(operation, place, path, event)?;
                                            OperationFlow::Advance
                                        }
                                            }
                    dispatch {
                                        EstablishZeroedStructural => advance execute_establish_zeroed_structural,
                                        EstablishStructuralLocal => advance execute_establish_structural_local,
                                        EstablishScalarCase => flow execute_establish_scalar_case,
                                        EstablishByteSequenceConcatenation => flow execute_byte_sequence_concatenation,
                                        EstablishByteSequenceLiteral => flow execute_establish_byte_sequence_literal,
                                        EstablishTrivialAffineLocal => flow execute_establish_trivial_affine_local,
                                        EstablishStructuralArray => flow execute_establish_structural_array,
                                        EstablishRecord => flow execute_establish_record,
                                        EstablishStructuralCase => flow execute_establish_structural_case,
                                        EstablishActivationClaim => flow execute_establish_activation_claim,
                                        ReleaseActivationClaim => flow execute_release_activation_claim,
                                        SplitActivationClaim => flow execute_split_activation_claim,
                                        MergeActivationClaim => flow execute_merge_activation_claim,
                                        CallStructuralScalar | CallStructural | CallStructuralWithScalarArguments | CallUnit => flow execute_direct_structural_call,
                                        StructuralScalarFieldStore => flow execute_structural_scalar_field_store,
                                        MoveStructuralField => advance execute_move_structural_field,
                                        MoveStructuralValue | TransformContent => advance execute_move_structural_value,
                                        DecomposeStructuralValue => advance execute_decompose_structural_value,
                                        StoreStructuralField => advance execute_store_structural_field,
                                        ByteSequenceStore => advance execute_byte_sequence_store,
                                        StructuralByteSequenceFieldStore => advance execute_structural_byte_sequence_field_store,
                                        StructuralByteViewFieldStore => advance execute_structural_byte_view_field_store,
                                        StructuralByteSequenceFieldLength => advance execute_structural_byte_sequence_field_length,
                                        StructuralByteSequenceFieldByteStore => advance execute_structural_byte_sequence_field_byte_store,
                                        StructuralByteSequenceFieldRead => advance execute_structural_byte_sequence_field_read,
                                        IntegerConstant => flow execute_integer_constant,
                                        IeeeFloatConstant => flow execute_ieee_float_constant,
                                        IeeeFloatCompare => flow execute_ieee_float_compare,
                                        ScalarRepresentationView => flow execute_scalar_representation_view,
                                        NearestIeeeFloatFusedMultiplyAdd => flow execute_nearest_ieee_float_fused_multiply_add,
                                        BooleanConstant => flow execute_boolean_constant,
                                        StructuralCaseMembership => flow execute_structural_case_membership,
                                        StructuralLeafCopy | StructuralCaseLeafCopy => advance execute_structural_leaf_copy,
                                        BooleanStructuralField => flow execute_boolean_structural_field,
                                        ScalarStructuralField => flow execute_scalar_structural_field,
                                        BooleanNot => flow execute_boolean_not,
                                        BooleanEqual => flow execute_boolean_equal,
                                        EstablishElementView | EstablishMutableElementView => flow execute_establish_element_view,
                                        ElementViewLength => flow execute_element_view_length,
                                        ElementViewRead => flow execute_element_view_read,
                                        ElementViewWrite => flow execute_element_view_write,
                                        ElementViewSubslice => advance execute_element_view_subslice,
                                        ElementViewFixedArray => advance execute_element_view_fixed_array,
                                        ByteSequenceSubslice => advance execute_byte_sequence_subslice,
                                        ByteSequenceWrite => advance execute_byte_sequence_write,
                                        ByteSequencePredicate => flow execute_byte_sequence_predicate,
                                        ByteSequenceEqual => flow execute_byte_sequence_equal,
                                        ByteSequenceRead => flow execute_byte_sequence_read,
                                        ByteSequenceLength => flow execute_byte_sequence_length,
                                        IntegerLessThan | IntegerLessOrEqual => flow execute_integer_less_than,
                                        IntegerEqual => flow execute_integer_equal,
                                        IntegerBitwiseNot => flow execute_integer_bitwise_not,
                                        IntegerExactCast => flow execute_integer_exact_cast,
                                        IntegerWiden => flow execute_integer_widen,
                                        IntegerBitwiseAnd | IntegerBitwiseOr | IntegerBitwiseXor => flow execute_integer_bitwise_and,
                                        WrappingIntegerShiftLeft | WrappingIntegerShiftRight | ExactIntegerShiftLeft | ExactIntegerShiftRight => flow execute_wrapping_integer_shift_left,
                                        ExactIntegerAdd | WrappingIntegerAdd | ExactIntegerSubtract | WrappingIntegerSubtract | ExactIntegerMultiply | ExactIntegerDivide | ExactIntegerRemainder | WrappingIntegerDivide | WrappingIntegerRemainder | SaturatingIntegerDivide | SaturatingIntegerRemainder | WrappingIntegerMultiply => flow execute_exact_integer_add,
                                        SaturatingIntegerAdd => flow execute_saturating_integer_add,
                                        SaturatingIntegerSubtract => flow execute_saturating_integer_subtract,
                                        SaturatingIntegerMultiply => flow execute_saturating_integer_multiply,
                                        TrappingInteger => flow execute_trapping_integer,
                                        FloatResultPolicy => flow execute_float_result_policy
                                        }
                                    );
                    match flow {
                        OperationFlow::Advance => {
                            if let Some(result) = operation.result.scalar() {
                                self.observe_completed_entry_result(result.id)?;
                            }
                        }
                        OperationFlow::Redispatch => {
                            block = program.verified_block(self.current_machine, self.current)?;
                            continue;
                        }
                        OperationFlow::Yield(status) => {
                            if matches!(status, TerminalExecutionStatus::Complete(_)) {
                                self.retire_access_view_occurrences();
                            }
                            return Ok(status);
                        }
                    }
                    self.next_operation += 1;
                }
                self.collect_retired_descriptor_storage(None);
                let terminator = &block.terminator;
                self.trace_scalar_state(format_args!("before terminator {terminator:?}"));
                let flow = match &terminator {
                    // The checked actual storage path has no admitted value.
                    // Reaching it signals an invalid runtime input or engine
                    // invariant; it is neither a language crash nor a return.
                    Terminator::EliminateEmpty { .. } => return Err(malformed()),
                    Terminator::InvokeNoNormal { .. } => {
                        self.settle_invoke_no_normal(terminator, meter)?
                    }
                    Terminator::Jump { .. } => self.settle_jump(terminator, meter)?,
                    Terminator::Conditional { .. } => self.settle_conditional(terminator, meter)?,
                    Terminator::StructuralCase { .. } => {
                        self.settle_structural_case(terminator, meter)?
                    }
                    Terminator::Return { .. } | Terminator::ReturnUnit { .. } => {
                        self.settle_return(terminator, meter)?
                    }
                    Terminator::ReturnStructural { .. } => {
                        self.settle_return_structural(terminator, meter)?
                    }
                    Terminator::Crash { .. } => self.settle_crash(terminator, meter)?,
                    Terminator::ExternalCompletion { .. } => {
                        self.settle_external_completion(terminator, meter)?
                    }
                };
                match flow {
                    TerminatorFlow::Continue => {}
                    TerminatorFlow::Yield(status) => {
                        if matches!(status, TerminalExecutionStatus::Complete(_)) {
                            self.retire_access_view_occurrences();
                        }
                        return Ok(status);
                    }
                }
            }
        }

        fn retire_access_view_occurrences(&mut self) {
            self.access_view_occurrences.clear();
        }

        pub fn processor_state(&self) -> Option<&crate::TerminalProcessorStateEnvironment> {
            self.processor_state.as_ref()
        }

        pub fn x86_flags(&self) -> Option<crate::TerminalX86FlagsEnvironment> {
            self.x86_flags
        }

        fn unsupported_register_access(
            operation: terminal_psi::RegisterOperation,
        ) -> TerminalInterpretError {
            TerminalInterpretError::UnsupportedCapability(
                crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                    operation,
                },
            )
        }

        fn execute_system_register_read(
            &mut self,
            operation: &terminal_psi::Operation,
            register: terminal_psi::SystemRegister,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let value = self
                .processor_state
                .as_ref()
                .and_then(|model| model.system_register(register))
                .ok_or_else(|| {
                    Self::unsupported_register_access(terminal_psi::RegisterOperation::SystemRead(
                        register,
                    ))
                })?;
            let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
            if scalar_type
                != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                    .map_err(|_| malformed())?
            {
                return Err(malformed());
            }
            self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(value.into()),
                },
            )
        }

        fn execute_system_register_write(
            &mut self,
            operation: &terminal_psi::Operation,
            register: terminal_psi::SystemRegister,
            value: ValueId,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
                return Err(malformed());
            }
            let carrier = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .map_err(|_| malformed())?;
            let written = self.unsigned_integer_value(value, carrier)?;
            let updated = self
                .processor_state
                .as_mut()
                .is_some_and(|model| model.write_system_register(register, written));
            if !updated {
                return Err(Self::unsupported_register_access(
                    terminal_psi::RegisterOperation::SystemWrite(register),
                ));
            }
            Ok(OperationFlow::Advance)
        }

        fn execute_interrupt_control(
            &mut self,
            operation: &terminal_psi::Operation,
            kind: language_core::inline_assembly::AsmInterruptControlKind,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
                return Err(malformed());
            }
            let permitted = self
                .processor_state
                .as_ref()
                .is_some_and(|model| model.supports_interrupt_control());
            let Some(mut flags) = self.x86_flags.filter(|_| permitted) else {
                return Err(Self::unsupported_register_access(
                    terminal_psi::RegisterOperation::InterruptControl(kind),
                ));
            };
            flags.set_interrupt_flag(matches!(
                kind,
                language_core::inline_assembly::AsmInterruptControlKind::Enable
            ));
            self.x86_flags = Some(flags);
            Ok(OperationFlow::Advance)
        }

        fn execute_msr_read(
            &mut self,
            operation: &terminal_psi::Operation,
            index: ValueId,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let carrier = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .map_err(|_| malformed())?;
            let msr = u32::try_from(self.unsigned_integer_value(index, carrier)?)
                .map_err(|_| malformed())?;
            let value = self
                .processor_state
                .as_ref()
                .and_then(|model| model.model_specific_register(msr))
                .ok_or_else(|| {
                    Self::unsupported_register_access(
                        terminal_psi::RegisterOperation::ModelSpecificRead,
                    )
                })?;
            let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
            if scalar_type
                != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                    .map_err(|_| malformed())?
            {
                return Err(malformed());
            }
            self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(value.into()),
                },
            )
        }

        fn execute_msr_write(
            &mut self,
            operation: &terminal_psi::Operation,
            index: ValueId,
            value: ValueId,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
                return Err(malformed());
            }
            let u32_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .map_err(|_| malformed())?;
            let u64_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .map_err(|_| malformed())?;
            let msr = u32::try_from(self.unsigned_integer_value(index, u32_ty)?)
                .map_err(|_| malformed())?;
            let written = self.unsigned_integer_value(value, u64_ty)?;
            let updated = self
                .processor_state
                .as_mut()
                .is_some_and(|model| model.write_model_specific_register(msr, written));
            if !updated {
                return Err(Self::unsupported_register_access(
                    terminal_psi::RegisterOperation::ModelSpecificWrite,
                ));
            }
            Ok(OperationFlow::Advance)
        }

        fn execute_port_read(
            &mut self,
            operation: &terminal_psi::Operation,
            port: ValueId,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let u16_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                .map_err(|_| malformed())?;
            let port_number = u16::try_from(self.unsigned_integer_value(port, u16_ty)?)
                .map_err(|_| malformed())?;
            let byte = self
                .processor_state
                .as_ref()
                .and_then(|model| model.read_port_input(port_number))
                .ok_or_else(|| {
                    Self::unsupported_register_access(terminal_psi::RegisterOperation::PortRead)
                })?;
            let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
            if scalar_type
                != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                    .map_err(|_| malformed())?
            {
                return Err(malformed());
            }
            self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(byte.into()),
                },
            )
        }

        fn read_ten_hardware_bytes(
            &self,
            source: &terminal_psi::StructuralArgument,
        ) -> Result<[u8; 10], TerminalInterpretError> {
            let u8_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .map_err(|_| malformed())?;
            let mut bytes = [0u8; 10];
            for (index, slot) in bytes.iter_mut().enumerate() {
                let mut path = source.path.clone();
                path.push(terminal_psi::StructuralPathSegment::FixedIndex(
                    index as u64,
                ));
                let TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(value),
                    ..
                } = self.read_primitive_place(
                    source.place,
                    &path,
                    semantic_vocabulary::ScalarType::Integer(u8_ty),
                )?
                else {
                    return Err(malformed());
                };
                *slot = u8::try_from(value).map_err(|_| malformed())?;
            }
            Ok(bytes)
        }

        fn write_ten_hardware_bytes(
            &mut self,
            destination: &terminal_psi::StructuralArgument,
            bytes: [u8; 10],
        ) -> Result<(), TerminalInterpretError> {
            let u8_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .map_err(|_| malformed())?;
            for (index, byte) in bytes.into_iter().enumerate() {
                let mut path = destination.path.clone();
                path.push(terminal_psi::StructuralPathSegment::FixedIndex(
                    index as u64,
                ));
                self.store_primitive_place(
                    destination.place,
                    &path,
                    TerminalScalarValue::Integer {
                        scalar_type: u8_ty,
                        value: IntegerValue::Unsigned(byte.into()),
                    },
                )?;
            }
            Ok(())
        }

        fn read_gdt_entry(
            &self,
            gdt: &terminal_psi::StructuralArgument,
            index: u64,
        ) -> Result<u64, TerminalInterpretError> {
            let u64_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .map_err(|_| malformed())?;
            let mut path = gdt.path.clone();
            path.push(terminal_psi::StructuralPathSegment::FixedIndex(index));
            let TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } = self.read_primitive_place(
                gdt.place,
                &path,
                semantic_vocabulary::ScalarType::Integer(u64_ty),
            )?
            else {
                return Err(malformed());
            };
            u64::try_from(value).map_err(|_| malformed())
        }

        fn write_gdt_entry(
            &mut self,
            gdt: &terminal_psi::StructuralArgument,
            index: u64,
            entry: u64,
        ) -> Result<(), TerminalInterpretError> {
            let u64_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .map_err(|_| malformed())?;
            let mut path = gdt.path.clone();
            path.push(terminal_psi::StructuralPathSegment::FixedIndex(index));
            self.store_primitive_place(
                gdt.place,
                &path,
                TerminalScalarValue::Integer {
                    scalar_type: u64_ty,
                    value: IntegerValue::Unsigned(entry.into()),
                },
            )
        }

        fn execute_global_descriptor_table(
            &mut self,
            operation: &terminal_psi::Operation,
            action: terminal_psi::GlobalDescriptorTableOperation,
            source: &terminal_psi::StructuralArgument,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
                return Err(malformed());
            }
            match action {
                terminal_psi::GlobalDescriptorTableOperation::Store => {
                    let bytes = self
                        .processor_state
                        .as_ref()
                        .and_then(|model| model.descriptor_tables())
                        .ok_or_else(|| {
                            Self::unsupported_register_access(
                                terminal_psi::RegisterOperation::GlobalDescriptorTable(action),
                            )
                        })?
                        .gdtr_bytes();
                    self.write_ten_hardware_bytes(source, bytes)?;
                }
                terminal_psi::GlobalDescriptorTableOperation::Load => {
                    let bytes = self.read_ten_hardware_bytes(source)?;
                    let tables = self
                        .processor_state
                        .as_mut()
                        .and_then(|model| model.descriptor_tables_mut())
                        .ok_or_else(|| {
                            Self::unsupported_register_access(
                                terminal_psi::RegisterOperation::GlobalDescriptorTable(action),
                            )
                        })?;
                    tables.load_gdtr_bytes(bytes);
                }
            }
            Ok(OperationFlow::Advance)
        }

        fn execute_read_task_register(
            &mut self,
            operation: &terminal_psi::Operation,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let selector = self
                .processor_state
                .as_ref()
                .and_then(|model| model.descriptor_tables())
                .ok_or_else(|| {
                    Self::unsupported_register_access(
                        terminal_psi::RegisterOperation::TaskRegisterRead,
                    )
                })?
                .task_register;
            let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
            if scalar_type
                != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                    .map_err(|_| malformed())?
            {
                return Err(malformed());
            }
            self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(selector.into()),
                },
            )
        }

        fn execute_read_segment_selector(
            &mut self,
            operation: &terminal_psi::Operation,
            register: terminal_psi::SegmentRegister,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let selector = self
                .processor_state
                .as_ref()
                .and_then(|model| model.descriptor_tables())
                .ok_or_else(|| {
                    Self::unsupported_register_access(terminal_psi::RegisterOperation::SegmentRead(
                        register,
                    ))
                })?
                .segment_selector(register);
            let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
            if scalar_type
                != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                    .map_err(|_| malformed())?
            {
                return Err(malformed());
            }
            self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(selector.into()),
                },
            )
        }

        fn execute_reload_segment_descriptors(
            &mut self,
            operation: &terminal_psi::Operation,
            entries: u16,
            kind: terminal_psi::SegmentReload,
            gdt: &terminal_psi::StructuralArgument,
            selector: ValueId,
            scratch: &terminal_psi::StructuralArgument,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let u8_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .map_err(|_| malformed())?;
            let u16_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                .map_err(|_| malformed())?;
            let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
            if scalar_type != u8_ty {
                return Err(malformed());
            }
            let selector_value = u16::try_from(self.unsigned_integer_value(selector, u16_ty)?)
                .map_err(|_| malformed())?;
            let flags = self.x86_flags.ok_or_else(|| {
                Self::unsupported_register_access(terminal_psi::RegisterOperation::SegmentReload(
                    kind,
                ))
            })?;
            let (tables, cr4) = {
                let model = self.processor_state.as_ref().ok_or_else(|| {
                    Self::unsupported_register_access(
                        terminal_psi::RegisterOperation::SegmentReload(kind),
                    )
                })?;
                let tables = model.descriptor_tables().ok_or_else(|| {
                    Self::unsupported_register_access(
                        terminal_psi::RegisterOperation::SegmentReload(kind),
                    )
                })?;
                let cr4 = if kind == terminal_psi::SegmentReload::Code {
                    Some(
                        model
                            .system_register(terminal_psi::SystemRegister::Control(
                                language_core::inline_assembly::AsmControlRegister::Cr4,
                            ))
                            .ok_or_else(|| {
                                Self::unsupported_register_access(
                                    terminal_psi::RegisterOperation::SegmentReload(kind),
                                )
                            })?,
                    )
                } else {
                    None
                };
                (tables, cr4)
            };
            let gdt_base = self.encoded_storage_address(gdt)?;
            let byte_count = u32::from(entries) * 8;
            let mut accepted = false;
            if tables.code_segment & 3 == 0
                && !flags.interrupts_enabled()
                && cr4.is_none_or(|value| value & (1 << 23) == 0)
            {
                self.write_ten_hardware_bytes(scratch, tables.gdtr_bytes())?;
                let gdtr_ok =
                    u32::from(tables.gdtr_limit) + 1 == byte_count && tables.gdtr_base == gdt_base;
                let offset = u32::from(selector_value);
                if gdtr_ok
                    && selector_value & 7 == 0
                    && selector_value != 0
                    && offset + 8 <= byte_count
                {
                    let descriptor = self.read_gdt_entry(gdt, u64::from(selector_value / 8))?;
                    let bytes = descriptor.to_le_bytes();
                    let (m5, v5, m6, v6) = match kind {
                        terminal_psi::SegmentReload::Code => (0xf8u8, 0x98u8, 0x60u8, 0x20u8),
                        terminal_psi::SegmentReload::Data => (0xfau8, 0x92u8, 0x20u8, 0x00u8),
                    };
                    if bytes[5] & m5 == v5 && bytes[6] & m6 == v6 {
                        let tables_mut = self
                            .processor_state
                            .as_mut()
                            .and_then(|model| model.descriptor_tables_mut())
                            .ok_or_else(malformed)?;
                        match kind {
                            terminal_psi::SegmentReload::Code => {
                                tables_mut.code_segment = selector_value;
                            }
                            terminal_psi::SegmentReload::Data => {
                                tables_mut.data_segment = selector_value;
                                tables_mut.extra_segment = selector_value;
                                tables_mut.stack_segment = selector_value;
                                tables_mut.fs_segment = 0;
                                tables_mut.gs_segment = 0;
                            }
                        }
                        accepted = true;
                    }
                }
            }
            self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(u128::from(u8::from(accepted))),
                },
            )
        }

        fn execute_activate_task_register(
            &mut self,
            operation: &terminal_psi::Operation,
            entries: u16,
            gdt: &terminal_psi::StructuralArgument,
            task_state: &terminal_psi::StructuralArgument,
            selector: ValueId,
            scratch: &terminal_psi::StructuralArgument,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let u8_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .map_err(|_| malformed())?;
            let u16_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                .map_err(|_| malformed())?;
            let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
            if scalar_type != u8_ty {
                return Err(malformed());
            }
            let selector_value = u16::try_from(self.unsigned_integer_value(selector, u16_ty)?)
                .map_err(|_| malformed())?;
            let flags = self.x86_flags.ok_or_else(|| {
                Self::unsupported_register_access(
                    terminal_psi::RegisterOperation::TaskRegisterActivate,
                )
            })?;
            let tables = self
                .processor_state
                .as_ref()
                .and_then(|model| model.descriptor_tables())
                .ok_or_else(|| {
                    Self::unsupported_register_access(
                        terminal_psi::RegisterOperation::TaskRegisterActivate,
                    )
                })?;
            let gdt_base = self.encoded_storage_address(gdt)?;
            let tss_base = self.encoded_storage_address(task_state)?;
            let byte_count = u32::from(entries) * 8;
            let mut accepted = false;
            if tables.code_segment & 3 == 0 && !flags.interrupts_enabled() {
                self.write_ten_hardware_bytes(scratch, tables.gdtr_bytes())?;
                let gdtr_ok =
                    u32::from(tables.gdtr_limit) + 1 == byte_count && tables.gdtr_base == gdt_base;
                let offset = u32::from(selector_value & 0xfff8);
                if gdtr_ok && selector_value & 4 == 0 && offset != 0 && offset + 16 <= byte_count {
                    let slot = u64::from(offset / 8);
                    let lo = self.read_gdt_entry(gdt, slot)?;
                    let hi = self.read_gdt_entry(gdt, slot + 1)?;
                    let mut desc = [0u8; 16];
                    desc[0..8].copy_from_slice(&lo.to_le_bytes());
                    desc[8..16].copy_from_slice(&hi.to_le_bytes());
                    let limit_ok = u16::from_le_bytes([desc[0], desc[1]]) == 103;
                    let access_ok = desc[5] & 0x9f == 0x89;
                    let flags_ok = desc[6] & 0xef == 0;
                    let reserved_ok =
                        u32::from_le_bytes([desc[12], desc[13], desc[14], desc[15]]) == 0;
                    let base = u64::from(desc[2])
                        | (u64::from(desc[3]) << 8)
                        | (u64::from(desc[4]) << 16)
                        | (u64::from(desc[7]) << 24)
                        | (u64::from(u32::from_le_bytes([desc[8], desc[9], desc[10], desc[11]]))
                            << 32);
                    if limit_ok && access_ok && flags_ok && reserved_ok && base == tss_base {
                        self.write_gdt_entry(gdt, slot, lo | (0x02u64 << 40))?;
                        let tables_mut = self
                            .processor_state
                            .as_mut()
                            .and_then(|model| model.descriptor_tables_mut())
                            .ok_or_else(malformed)?;
                        tables_mut.task_register = selector_value;
                        accepted = true;
                    }
                }
            }
            self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(u128::from(u8::from(accepted))),
                },
            )
        }
    }
}

pub(crate) mod native_code_layouts {
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::{
        StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalAggregateValue,
        TerminalScalarValue, TerminalStructuralValue,
    };
    use crate::engine::execution::TerminalExecution;
    use crate::storage::element_views::{
        ElementView, immutable_sequence::ImmutableStructuralSequence,
    };
    use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
    use crate::storage::record::storage::ConstructorStorage;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, IntegerType, IntegerValue, MachineId, ScalarType,
    };
    use terminal_psi::{
        Operation, StructuralFieldType, StructuralMultiplicity, StructuralPathSegment,
        StructuralTypeShape,
    };

    fn number(integer: IntegerType, value: u64) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(u128::from(value)),
        }
    }

    impl TerminalExecution<'_> {
        pub(crate) fn execute_native_code_layout(
            &mut self,
            operation: &Operation,
            machine: MachineId,
        ) -> Result<(), TerminalInterpretError> {
            let environment = self.native_code_layouts.clone().ok_or(
                TerminalInterpretError::UnsupportedCapability(
                    crate::TerminalUnsupportedCapability::NativeCodeLayout { machine },
                ),
            )?;
            let layout = environment.layout(machine).ok_or(
                TerminalInterpretError::UnsupportedCapability(
                    crate::TerminalUnsupportedCapability::NativeCodeLayout { machine },
                ),
            )?;
            let result = operation.result.structural().ok_or(malformed())?;
            if result.multiplicity != StructuralMultiplicity::Affine
                || !result.claims.is_empty()
                || !result.qualifications.is_empty()
                || !result.projected_qualifications.is_empty()
                || !result.qualification_establishments.is_empty()
                || self.structural_values.contains_key(&result.place)
            {
                return Err(malformed());
            }
            let StructuralTypeShape::Record { fields, .. } =
                &self.structural_declaration(result.structural_type)?.shape
            else {
                return Err(malformed());
            };
            let [entry, regions] = fields.as_slice() else {
                return Err(malformed());
            };
            let StructuralFieldType::Scalar(ScalarType::Integer(entry_type)) = entry.field_type
            else {
                return Err(malformed());
            };
            let StructuralFieldType::Structural(view_type) = regions.field_type else {
                return Err(malformed());
            };
            let entry_field = entry.id;
            let regions_identity = regions.identity;
            let StructuralTypeShape::ElementView { element, .. } =
                self.structural_declaration(view_type)?.shape
            else {
                return Err(malformed());
            };
            let element_type = element;
            let StructuralTypeShape::Record { fields, .. } =
                &self.structural_declaration(element_type)?.shape
            else {
                return Err(malformed());
            };
            let [base, length] = fields.as_slice() else {
                return Err(malformed());
            };
            let StructuralFieldType::Scalar(ScalarType::Integer(base_type)) = base.field_type
            else {
                return Err(malformed());
            };
            let StructuralFieldType::Scalar(ScalarType::Integer(length_type)) = length.field_type
            else {
                return Err(malformed());
            };
            let base_field = base.id;
            let length_field = length.id;
            let value = TerminalStructuralValue::minted(
                self.local_structural_identities.allocate()?,
                result.structural_type,
                Vec::new(),
            );
            let root = StructuralRuntimePlace::from(&value);
            let mut storage = ConstructorStorage::new(self.account.as_ref());
            storage.stage_scalar_endpoint(
                &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
                    root,
                    entry_field,
                )),
                number(entry_type, layout.entry),
            )?;
            let account = self.account.clone();
            let elements = ImmutableStructuralSequence::from_values(
                layout.regions.len(),
                layout.regions.iter().map(|region| {
                    let mut aggregate = TerminalAggregateValue::from_scalars(
                        element_type,
                        None,
                        vec![
                            (
                                vec![CanonicalStructuralPathSegment::Field(base_field)],
                                number(base_type, region.base),
                            ),
                            (
                                vec![CanonicalStructuralPathSegment::Field(length_field)],
                                number(length_type, region.length),
                            ),
                        ],
                    );
                    aggregate.set_declared_scalar_storage(
                        self.structural_declaration(element_type)?,
                        |identity| self.structural_types().get(&identity),
                    )?;
                    let element = TerminalStructuralValue::minted(
                        self.local_structural_identities.allocate()?,
                        element_type,
                        Vec::new(),
                    );
                    let mut cursor = self.local_structural_identities.cursor();
                    self.stage_structural_result_contents(
                        result.place,
                        &element,
                        &aggregate.canonical_contents(),
                        &mut storage,
                        &mut cursor,
                    )?;
                    self.local_structural_identities.commit_cursor(cursor);
                    Ok(element)
                }),
                account.as_ref(),
            )?;
            let mut descriptor = value.clone();
            descriptor.structural_type = view_type;
            descriptor
                .path
                .push(StructuralPathSegment::Field(regions_identity));
            let view = ElementView::immutable_sequence(elements, descriptor.clone(), result.place);
            storage.publish(self)?;
            self.structural_element_view_fields
                .insert(StructuralRuntimePlace::from(&descriptor), view)?;
            self.structural_values.insert(result.place, value)?;
            self.track_affine_result(result);
            Ok(())
        }
    }
}

pub(crate) mod scalar_operations {
    pub(crate) mod boolean_float {
        use crate::boundary::errors::{TerminalInterpretError, malformed};
        use crate::boundary::values::TerminalScalarValue;
        use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
        use crate::engine::scalar_operations::{
            float_result_policy::operand_meaning, ieee_float_compare,
            nearest_ieee_float_fused_multiply_add,
        };
        use semantic_vocabulary::ScalarType;
        use terminal_psi::OperationKind;
        use terminal_semantics::ScalarRepresentationViewPair;

        impl TerminalExecution<'_> {
            pub(crate) fn execute_ieee_float_constant(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => IeeeFloatConstant { value });
                if operation.result.expect_scalar().scalar_type
                    != ScalarType::IeeeFloat(value.format())
                {
                    return Err(malformed());
                }
                self.store_scalar(operation, TerminalScalarValue::IeeeFloat(value))
            }

            pub(crate) fn execute_ieee_float_compare(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => IeeeFloatCompare { comparison, left, right });
                let left = self.scalar_value(left)?;
                let right = self.scalar_value(right)?;
                if left.scalar_type() != right.scalar_type() {
                    return Err(malformed());
                }
                let left = operand_meaning(left)?;
                let right = operand_meaning(right)?;
                self.require_boolean_result(operation)?;
                self.store_scalar(
                    operation,
                    TerminalScalarValue::Boolean(ieee_float_compare(comparison, left, right)),
                )
            }

            pub(crate) fn execute_scalar_representation_view(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => ScalarRepresentationView { operand, .. });
                let result = operation.result.expect_scalar();
                let source = self.scalar_value(operand)?;
                let source_type = source.scalar_type();
                let source_value = crate::boundary::values::scalar_view_value(&source)?;
                let viewed =
                    ScalarRepresentationViewPair::classify(source_type, result.scalar_type)
                        .and_then(|pair| pair.view(source_value))
                        .ok_or(malformed())?;
                let value = crate::boundary::values::scalar_from_view(result.scalar_type, viewed)?;
                self.values.insert(result.id, value)?;
                Ok(OperationFlow::Advance)
            }

            pub(crate) fn execute_nearest_ieee_float_fused_multiply_add(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => NearestIeeeFloatFusedMultiplyAdd {
                    left, right, addend
                });
                let Some(format) = operation.result.expect_scalar().scalar_type.as_ieee_float()
                else {
                    return Err(malformed());
                };
                let read = |id| {
                    let operand = self.scalar_value(id)?;
                    if operand.scalar_type() != ScalarType::IeeeFloat(format) {
                        return Err(malformed());
                    }
                    operand_meaning(operand)
                };
                let result = nearest_ieee_float_fused_multiply_add(
                    format,
                    read(left)?,
                    read(right)?,
                    read(addend)?,
                    self.float_evaluation,
                );
                self.store_scalar(operation, result)
            }

            pub(crate) fn execute_boolean_constant(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => BooleanConstant { value });
                self.require_boolean_result(operation)?;
                self.store_scalar(operation, TerminalScalarValue::Boolean(value))
            }

            pub(crate) fn execute_boolean_not(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => BooleanNot { operand });
                self.require_boolean_result(operation)?;
                let TerminalScalarValue::Boolean(value) = self.scalar_value(operand)? else {
                    return Err(malformed());
                };
                self.store_scalar(operation, TerminalScalarValue::Boolean(!value))
            }

            pub(crate) fn execute_boolean_equal(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => BooleanEqual { left, right });
                self.require_boolean_result(operation)?;
                let TerminalScalarValue::Boolean(left) = self.scalar_value(left)? else {
                    return Err(malformed());
                };
                let TerminalScalarValue::Boolean(right) = self.scalar_value(right)? else {
                    return Err(malformed());
                };
                self.store_scalar(operation, TerminalScalarValue::Boolean(left == right))
            }
        }
    }
    pub mod float_result_policy {
        use crate::boundary::errors::{TerminalInterpretError, malformed};
        use crate::boundary::results::TerminalExecutionStatus;
        use crate::boundary::values::TerminalScalarValue;
        use crate::engine::execution::{OperationFlow, TerminalExecution, operation_kind};
        use numerics::float_semantics::{FloatFormat, FloatMeaning, FloatSemantics};
        use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue, ScalarType};
        use terminal_psi::{FloatResultPolicy, Operation, OperationKind};

        /// Runtime may realize unspecified NaN bits. Compiler evaluation retains
        /// only what the operation determines, even when its result is later copied.
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
        pub enum FloatEvaluation {
            #[default]
            Runtime,
            CompileTime,
        }

        impl FloatEvaluation {
            pub fn arithmetic_result(
                self,
                format: IeeeFloatFormat,
                meaning: &FloatMeaning,
            ) -> TerminalScalarValue {
                if self == Self::CompileTime && meaning.is_nan() {
                    return TerminalScalarValue::UndeterminedNaN(format);
                }
                TerminalScalarValue::IeeeFloat(match format {
                    IeeeFloatFormat::Binary32 => {
                        IeeeFloatValue::Binary32(meaning.to_f32().to_bits())
                    }
                    IeeeFloatFormat::Binary64 => {
                        IeeeFloatValue::Binary64(meaning.to_f64().to_bits())
                    }
                })
            }
        }

        pub fn meaning(value: IeeeFloatValue) -> FloatMeaning {
            match value {
                IeeeFloatValue::Binary32(bits) => FloatMeaning::from_f32(f32::from_bits(bits)),
                IeeeFloatValue::Binary64(bits) => FloatMeaning::from_f64(f64::from_bits(bits)),
            }
        }

        pub fn operand_meaning(
            value: TerminalScalarValue,
        ) -> Result<FloatMeaning, TerminalInterpretError> {
            match value {
                TerminalScalarValue::IeeeFloat(bits) => Ok(meaning(bits)),
                TerminalScalarValue::UndeterminedNaN(_) => Ok(FloatMeaning::NaN),
                _ => Err(malformed()),
            }
        }

        impl TerminalExecution<'_> {
            pub(crate) fn execute_float_result_policy(
                &mut self,
                operation: &Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                operation_kind!(operation => FloatResultPolicy { policy });
                let Some(result) = operation.result.scalar_ref() else {
                    return Err(malformed());
                };
                let Some(format) = result.scalar_type.as_ieee_float() else {
                    return Err(malformed());
                };
                let raw_result = self.scalar_value(policy.raw_result())?;
                if raw_result.scalar_type() != ScalarType::IeeeFloat(format) {
                    return Err(malformed());
                }
                let raw_meaning = operand_meaning(raw_result.clone())?;
                let adapted = match policy {
                    FloatResultPolicy::Trapping { .. } => {
                        if FloatSemantics::apply_trapping_policy(raw_meaning).is_err() {
                            return Ok(OperationFlow::Yield(TerminalExecutionStatus::Crashed(
                                self.operation_trap(operation),
                            )));
                        }
                        raw_result
                    }
                    FloatResultPolicy::Saturating { eligible, .. } => {
                        let eligible = match self.values.get(eligible) {
                            Some(TerminalScalarValue::Boolean(eligible)) => *eligible,
                            Some(_) => return Err(malformed()),
                            None => {
                                return Err(TerminalInterpretError::VerifiedValueMissing(
                                    *eligible,
                                ));
                            }
                        };
                        let semantic_format = match format {
                            IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
                            IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
                        };
                        let was_infinite = raw_meaning.is_infinite();
                        let adapted = if eligible && was_infinite {
                            FloatSemantics::maximum_finite(
                                semantic_format,
                                raw_meaning.is_negative(),
                            )
                        } else {
                            raw_meaning
                        };
                        if was_infinite && adapted.is_finite() {
                            TerminalScalarValue::IeeeFloat(match format {
                                IeeeFloatFormat::Binary32 => {
                                    IeeeFloatValue::Binary32(adapted.to_f32().to_bits())
                                }
                                IeeeFloatFormat::Binary64 => {
                                    IeeeFloatValue::Binary64(adapted.to_f64().to_bits())
                                }
                            })
                        } else {
                            raw_result
                        }
                    }
                };
                self.values.insert(result.id, adapted)?;
                Ok(OperationFlow::Advance)
            }
        }
    }
    pub(crate) mod integer {
        use crate::boundary::errors::{TerminalInterpretError, host_address_mixed, malformed};
        use crate::boundary::values::TerminalScalarValue;
        use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
        use semantic_vocabulary::{IntegerType, IntegerValue, ScalarType};
        use terminal_psi::{Operation, OperationKind, integer_less_or_equal_pair_pattern};

        pub(crate) fn integer_scalar_type(
            operation: &Operation,
        ) -> Result<IntegerType, TerminalInterpretError> {
            let Some(scalar_type) = operation.result.expect_scalar().scalar_type.as_integer()
            else {
                return Err(malformed());
            };
            Ok(scalar_type)
        }

        // A host-returned address is comparable only with another host address
        // or with null. Anything else would order a real host pointer against
        // an interpreter storage identity, a comparison whose answer means
        // nothing in either the Psi or the native run. `None` means neither
        // operand is a host address, so the ordinary integer rules apply.
        pub(crate) fn host_address_ordering(
            left: &TerminalScalarValue,
            right: &TerminalScalarValue,
        ) -> Result<Option<std::cmp::Ordering>, TerminalInterpretError> {
            let host = |value: &TerminalScalarValue| {
                matches!(value, TerminalScalarValue::HostAddress { .. })
            };
            if !host(left) && !host(right) {
                return Ok(None);
            }
            let side = |value: &TerminalScalarValue| match *value {
                TerminalScalarValue::HostAddress {
                    scalar_type,
                    address,
                } => Some((scalar_type, Some(address))),
                TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(0),
                } if scalar_type.is_address() => Some((scalar_type, None)),
                _ => None,
            };
            let (Some((left_type, left)), Some((right_type, right))) = (side(left), side(right))
            else {
                return Err(host_address_mixed());
            };
            if left_type != right_type {
                return Err(malformed());
            }
            // Null sorts below every host address, which is never null.
            Ok(Some(left.cmp(&right)))
        }

        macro_rules! saturating_integer_op {
    ($( $name:ident : $variant:ident => $method:ident ; )+) => {$(
        pub(crate) fn $name(
            &mut self,
            operation: &terminal_psi::Operation,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let OperationKind::$variant { left, right } = operation.kind else {
                unreachable!("dispatched {}", stringify!($name))
            };
            let (scalar_type, left, right, left_type, right_type) =
                self.integer_operands_big(operation, left, right)?;
            if left_type != scalar_type || right_type != scalar_type {
                return Err(malformed());
            }
            let value = scalar_type.$method(&left, &right).ok_or(malformed())?;
            let stored = TerminalScalarValue::from_integer_big(scalar_type, value)
                .ok_or(malformed())?;
            self.store_scalar(operation, stored)
        }
    )+}
}

        impl TerminalExecution<'_> {
            pub(crate) fn integer_operand(
                &self,
                operand: semantic_vocabulary::ValueId,
            ) -> Result<(IntegerType, IntegerValue), TerminalInterpretError> {
                match self.scalar_value(operand)? {
                    TerminalScalarValue::Integer { scalar_type, value } => Ok((scalar_type, value)),
                    TerminalScalarValue::HostAddress { .. } => Err(host_address_mixed()),
                    _ => Err(malformed()),
                }
            }

            pub(crate) fn integer_operand_big(
                &self,
                operand: semantic_vocabulary::ValueId,
            ) -> Result<(IntegerType, bignum::BigInt), TerminalInterpretError> {
                match self.scalar_value(operand)? {
                    TerminalScalarValue::Integer { scalar_type, value } => {
                        Ok((scalar_type, IntegerType::big_from_compact(value)))
                    }
                    TerminalScalarValue::WideInteger { scalar_type, value } => {
                        Ok((scalar_type, *value))
                    }
                    TerminalScalarValue::HostAddress { .. } => Err(host_address_mixed()),
                    _ => Err(malformed()),
                }
            }

            fn host_address_ordering(
                &self,
                left: semantic_vocabulary::ValueId,
                right: semantic_vocabulary::ValueId,
            ) -> Result<Option<std::cmp::Ordering>, TerminalInterpretError> {
                let left = self.scalar_value(left)?;
                let right = self.scalar_value(right)?;
                host_address_ordering(&left, &right)
            }

            fn integer_operands_big(
                &self,
                operation: &terminal_psi::Operation,
                left: semantic_vocabulary::ValueId,
                right: semantic_vocabulary::ValueId,
            ) -> Result<
                (
                    IntegerType,
                    bignum::BigInt,
                    bignum::BigInt,
                    IntegerType,
                    IntegerType,
                ),
                TerminalInterpretError,
            > {
                let scalar_type = integer_scalar_type(operation)?;
                let (left_type, left) = self.integer_operand_big(left)?;
                let (right_type, right) = self.integer_operand_big(right)?;
                Ok((scalar_type, left, right, left_type, right_type))
            }

            pub(crate) fn execute_integer_constant(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => IntegerConstant { value });
                let scalar_type = integer_scalar_type(operation)?;
                self.store_scalar(
                    operation,
                    TerminalScalarValue::Integer { scalar_type, value },
                )
            }

            pub(crate) fn execute_integer_equal(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => IntegerEqual { left, right });
                self.require_boolean_result(operation)?;
                if let Some(ordering) = self.host_address_ordering(left, right)? {
                    return self
                        .store_scalar(operation, TerminalScalarValue::Boolean(ordering.is_eq()));
                }
                let (left_type, left) = self.integer_operand_big(left)?;
                let (right_type, right) = self.integer_operand_big(right)?;
                let ordering = left_type
                    .compare_big_with(&left, right_type, &right)
                    .ok_or(malformed())?;
                self.store_scalar(operation, TerminalScalarValue::Boolean(ordering.is_eq()))
            }

            pub(crate) fn execute_integer_less_than(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                let (integer_less_or_equal_pair_pattern!(left, right, ..)) = operation.kind else {
                    unreachable!("dispatched execute_integer_less_than")
                };
                self.require_boolean_result(operation)?;
                let ordering = match self.host_address_ordering(left, right)? {
                    Some(ordering) => ordering,
                    None => {
                        let (left_type, left_value) = self.integer_operand_big(left)?;
                        let (right_type, right_value) = self.integer_operand_big(right)?;
                        left_type
                            .compare_big_with(&left_value, right_type, &right_value)
                            .ok_or(malformed())?
                    }
                };
                let result = match operation.kind {
                    OperationKind::IntegerLessThan { .. } => ordering.is_lt(),
                    OperationKind::IntegerLessOrEqual { .. } => !ordering.is_gt(),
                    _ => unreachable!(),
                };
                self.store_scalar(operation, TerminalScalarValue::Boolean(result))
            }

            pub(crate) fn execute_integer_bitwise_not(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => IntegerBitwiseNot { operand });
                let scalar_type = integer_scalar_type(operation)?;
                let (operand_type, operand) = self.integer_operand_big(operand)?;
                if operand_type != scalar_type {
                    return Err(malformed());
                }
                let value = scalar_type.bitwise_not_big(&operand).ok_or(malformed())?;
                let stored =
                    TerminalScalarValue::from_integer_big(scalar_type, value).ok_or(malformed())?;
                self.store_scalar(operation, stored)
            }

            fn execute_integer_unary_cast(
                &mut self,
                operation: &terminal_psi::Operation,
                operand: semantic_vocabulary::ValueId,
                cast: fn(IntegerType, IntegerType, &bignum::BigInt) -> Option<bignum::BigInt>,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                let target_type = integer_scalar_type(operation)?;
                let (source_type, value) = self
                    .scalar_value(operand)?
                    .integer_big()
                    .ok_or(malformed())?;
                let value = cast(source_type, target_type, &value)
                    .ok_or_else(|| Self::unrepresentable_result(operation))?;
                let stored =
                    TerminalScalarValue::from_integer_big(target_type, value).ok_or(malformed())?;
                self.store_scalar(operation, stored)
            }

            pub(crate) fn execute_integer_widen(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => IntegerWiden { operand });
                self.execute_integer_unary_cast(operation, operand, IntegerType::widen_big_to)
            }

            pub(crate) fn execute_integer_exact_cast(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => IntegerExactCast { operand, .. });
                self.execute_integer_unary_cast(operation, operand, IntegerType::exact_cast_big_to)
            }

            pub(crate) fn execute_integer_bitwise_and(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                let (OperationKind::IntegerBitwiseAnd { left, right }
                | OperationKind::IntegerBitwiseOr { left, right }
                | OperationKind::IntegerBitwiseXor { left, right }) = operation.kind
                else {
                    unreachable!("dispatched execute_integer_bitwise_and")
                };
                let scalar_type = integer_scalar_type(operation)?;
                let (left_type, left_value) = self.integer_operand_big(left)?;
                let (right_type, right_value) = self.integer_operand_big(right)?;
                if left_type != scalar_type || right_type != scalar_type {
                    return Err(malformed());
                }
                let value = match operation.kind {
                    OperationKind::IntegerBitwiseAnd { .. } => {
                        scalar_type.bitwise_and_big(&left_value, &right_value)
                    }
                    OperationKind::IntegerBitwiseOr { .. } => {
                        scalar_type.bitwise_or_big(&left_value, &right_value)
                    }
                    OperationKind::IntegerBitwiseXor { .. } => {
                        scalar_type.bitwise_xor_big(&left_value, &right_value)
                    }
                    _ => unreachable!(),
                }
                .ok_or(malformed())?;
                let stored =
                    TerminalScalarValue::from_integer_big(scalar_type, value).ok_or(malformed())?;
                self.store_scalar(operation, stored)
            }

            pub(crate) fn execute_wrapping_integer_shift_left(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                let (OperationKind::WrappingIntegerShiftLeft { value, count }
                | OperationKind::WrappingIntegerShiftRight { value, count }
                | OperationKind::ExactIntegerShiftLeft { value, count, .. }
                | OperationKind::ExactIntegerShiftRight { value, count, .. }) = operation.kind
                else {
                    unreachable!("dispatched execute_wrapping_integer_shift_left")
                };
                let value_type = integer_scalar_type(operation)?;
                let (actual_value_type, value) =
                    self.scalar_value(value)?.integer_big().ok_or(malformed())?;
                let (count_type, count) = self.integer_operand_big(count)?;
                if actual_value_type != value_type {
                    return Err(malformed());
                }
                let value = match operation.kind {
                    OperationKind::WrappingIntegerShiftLeft { .. } => {
                        value_type.wrapping_shift_left_big(&value, count_type, &count)
                    }
                    OperationKind::WrappingIntegerShiftRight { .. } => {
                        value_type.wrapping_shift_right_big(&value, count_type, &count)
                    }
                    OperationKind::ExactIntegerShiftLeft { .. } => {
                        value_type.exact_shift_left_big(&value, count_type, &count)
                    }
                    OperationKind::ExactIntegerShiftRight { .. } => {
                        value_type.exact_shift_right_big(&value, count_type, &count)
                    }
                    _ => unreachable!(),
                }
                .ok_or_else(|| Self::unrepresentable_result(operation))?;
                let stored =
                    TerminalScalarValue::from_integer_big(value_type, value).ok_or(malformed())?;
                self.store_scalar(operation, stored)
            }

            pub(crate) fn execute_exact_integer_add(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                let (OperationKind::ExactIntegerAdd { left, right, .. }
                | OperationKind::WrappingIntegerAdd { left, right }
                | OperationKind::ExactIntegerSubtract { left, right, .. }
                | OperationKind::WrappingIntegerSubtract { left, right }
                | OperationKind::ExactIntegerMultiply { left, right, .. }
                | OperationKind::ExactIntegerDivide { left, right, .. }
                | OperationKind::ExactIntegerRemainder { left, right, .. }
                | OperationKind::WrappingIntegerDivide { left, right, .. }
                | OperationKind::WrappingIntegerRemainder { left, right, .. }
                | OperationKind::SaturatingIntegerDivide { left, right, .. }
                | OperationKind::SaturatingIntegerRemainder { left, right, .. }
                | OperationKind::WrappingIntegerMultiply { left, right }) = operation.kind
                else {
                    unreachable!("dispatched execute_exact_integer_add")
                };
                let (scalar_type, left, right, left_type, right_type) =
                    self.integer_operands_big(operation, left, right)?;
                let operands_match =
                    if matches!(operation.kind, OperationKind::ExactIntegerAdd { .. }) {
                        scalar_type.admits_exact_add_operands(left_type, right_type)
                    } else if matches!(operation.kind, OperationKind::ExactIntegerSubtract { .. }) {
                        scalar_type.admits_exact_subtract_operands(left_type, right_type)
                    } else {
                        left_type == scalar_type && right_type == scalar_type
                    };
                if !operands_match {
                    return Err(malformed());
                }
                let value = match operation.kind {
                    OperationKind::ExactIntegerAdd { .. } => {
                        scalar_type.exact_add_big(left_type, &left, right_type, &right)
                    }
                    OperationKind::WrappingIntegerAdd { .. } => {
                        scalar_type.wrapping_add_big(&left, &right)
                    }
                    OperationKind::ExactIntegerSubtract { .. } => {
                        scalar_type.exact_sub_big(left_type, &left, right_type, &right)
                    }
                    OperationKind::WrappingIntegerSubtract { .. } => {
                        scalar_type.wrapping_sub_big(&left, &right)
                    }
                    OperationKind::ExactIntegerMultiply { .. } => {
                        scalar_type.exact_mul_big(&left, &right)
                    }
                    OperationKind::ExactIntegerDivide { .. } => {
                        scalar_type.exact_div_big(&left, &right)
                    }
                    OperationKind::ExactIntegerRemainder { .. } => {
                        scalar_type.exact_rem_big(&left, &right)
                    }
                    OperationKind::WrappingIntegerDivide { .. } => {
                        scalar_type.wrapping_div_big(&left, &right)
                    }
                    OperationKind::WrappingIntegerRemainder { .. } => {
                        scalar_type.wrapping_rem_big(&left, &right)
                    }
                    OperationKind::SaturatingIntegerDivide { .. } => {
                        scalar_type.saturating_div_big(&left, &right)
                    }
                    OperationKind::SaturatingIntegerRemainder { .. } => {
                        scalar_type.saturating_rem_big(&left, &right)
                    }
                    OperationKind::WrappingIntegerMultiply { .. } => {
                        scalar_type.wrapping_mul_big(&left, &right)
                    }
                    _ => unreachable!(),
                }
                .ok_or_else(|| Self::unrepresentable_result(operation))?;
                let stored =
                    TerminalScalarValue::from_integer_big(scalar_type, value).ok_or(malformed())?;
                self.store_scalar(operation, stored)
            }

            saturating_integer_op! {
                execute_saturating_integer_add : SaturatingIntegerAdd => saturating_add_big ;
                execute_saturating_integer_subtract : SaturatingIntegerSubtract => saturating_sub_big ;
                execute_saturating_integer_multiply : SaturatingIntegerMultiply => saturating_mul_big ;
            }

            pub(crate) fn require_boolean_result(
                &self,
                operation: &terminal_psi::Operation,
            ) -> Result<(), TerminalInterpretError> {
                if operation.result.expect_scalar().scalar_type != ScalarType::Boolean {
                    return Err(malformed());
                }
                Ok(())
            }

            /// The error for an integer operation whose result does not exist for
            /// its operands. A proof-bearing operation names the range obligation
            /// the checker discharged, because reaching here means that proof was
            /// false; any other operation's result always exists for well-typed
            /// operands, so its absence is a malformed artifact.
            #[track_caller]
            pub(crate) fn unrepresentable_result(
                operation: &terminal_psi::Operation,
            ) -> TerminalInterpretError {
                match operation.kind {
                    OperationKind::IntegerExactCast { obligation, .. }
                    | OperationKind::ExactIntegerShiftLeft { obligation, .. }
                    | OperationKind::ExactIntegerShiftRight { obligation, .. }
                    | OperationKind::ExactIntegerAdd { obligation, .. }
                    | OperationKind::ExactIntegerSubtract { obligation, .. }
                    | OperationKind::ExactIntegerMultiply { obligation, .. }
                    | OperationKind::ExactIntegerDivide { obligation, .. }
                    | OperationKind::ExactIntegerRemainder { obligation, .. }
                    | OperationKind::WrappingIntegerDivide { obligation, .. }
                    | OperationKind::WrappingIntegerRemainder { obligation, .. }
                    | OperationKind::SaturatingIntegerDivide { obligation, .. }
                    | OperationKind::SaturatingIntegerRemainder { obligation, .. } => {
                        TerminalInterpretError::ScalarObligationViolated { obligation }
                    }
                    _ => malformed(),
                }
            }

            pub(crate) fn store_scalar(
                &mut self,
                operation: &terminal_psi::Operation,
                value: TerminalScalarValue,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                self.values
                    .insert(operation.result.expect_scalar().id, value)?;
                Ok(OperationFlow::Advance)
            }
        }

        #[cfg(test)]
        mod tests {
            use super::host_address_ordering;
            use crate::boundary::errors::{TerminalInterpretError, malformed};
            use crate::boundary::values::TerminalScalarValue;
            use crate::engine::execution::TerminalExecution;
            use semantic_vocabulary::{
                IntegerType, IntegerValue, ObligationId, OperationId, ScalarType, ValueId,
            };
            use terminal_psi::{Operation, OperationKind, OperationResult, ValueDeclaration};

            fn operation(kind: OperationKind) -> Operation {
                Operation {
                    static_reach_binding: None,
                    required_contract: None,
                    suspension_crossing: None,
                    id: OperationId::new(1).unwrap(),
                    result: OperationResult::Scalar(ValueDeclaration {
                        id: ValueId::new(3).unwrap(),
                        scalar_type: ScalarType::Boolean,
                        qualifications: Default::default(),
                    }),
                    kind,
                }
            }

            #[test]
            fn exact_arithmetic_without_a_result_reports_its_false_obligation() {
                let left = ValueId::new(1).unwrap();
                let right = ValueId::new(2).unwrap();
                let obligation = ObligationId::new(7).unwrap();
                for kind in [
                    OperationKind::ExactIntegerAdd {
                        left,
                        right,
                        obligation,
                    },
                    OperationKind::ExactIntegerMultiply {
                        left,
                        right,
                        obligation,
                    },
                    OperationKind::ExactIntegerDivide {
                        left,
                        right,
                        obligation,
                    },
                    OperationKind::WrappingIntegerDivide {
                        left,
                        right,
                        obligation,
                    },
                    OperationKind::IntegerExactCast {
                        operand: left,
                        obligation,
                    },
                ] {
                    let error = TerminalExecution::unrepresentable_result(&operation(kind));
                    assert_eq!(
                        error,
                        TerminalInterpretError::ScalarObligationViolated { obligation }
                    );
                    assert!(error.to_string().contains("proof does not hold"));
                }
            }

            #[test]
            fn wrapping_arithmetic_without_a_result_is_malformed() {
                let left = ValueId::new(1).unwrap();
                let right = ValueId::new(2).unwrap();
                let error = TerminalExecution::unrepresentable_result(&operation(
                    OperationKind::WrappingIntegerAdd { left, right },
                ));
                assert!(matches!(
                    error,
                    TerminalInterpretError::VerifiedOperationMalformed { .. }
                ));
            }

            #[test]
            fn host_addresses_compare_only_with_host_addresses_and_null() {
                let address = IntegerType::address(64).unwrap();
                let host = |value| TerminalScalarValue::HostAddress {
                    scalar_type: address,
                    address: value,
                };
                let interpreter = |value| TerminalScalarValue::Integer {
                    scalar_type: address,
                    value: IntegerValue::Unsigned(value),
                };
                assert_eq!(
                    host_address_ordering(&host(0x7000), &host(0x7000)),
                    Ok(Some(std::cmp::Ordering::Equal))
                );
                assert_eq!(
                    host_address_ordering(&host(0x7000), &host(0x8000)),
                    Ok(Some(std::cmp::Ordering::Less))
                );
                assert_eq!(
                    host_address_ordering(&host(0x7000), &interpreter(0)),
                    Ok(Some(std::cmp::Ordering::Greater))
                );
                assert_eq!(
                    host_address_ordering(&interpreter(0x7001), &interpreter(0x7001)),
                    Ok(None)
                );
                // Same number, different provenance: no defined answer.
                assert_eq!(
                    host_address_ordering(&host(0x7001), &interpreter(0x7001)),
                    Err(TerminalInterpretError::HostAddressMixed)
                );
                assert_eq!(
                    host_address_ordering(&interpreter(0x7001), &host(0x7001)),
                    Err(TerminalInterpretError::HostAddressMixed)
                );
                let count = TerminalScalarValue::Integer {
                    scalar_type: IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                        .unwrap(),
                    value: IntegerValue::Unsigned(0),
                };
                assert_eq!(
                    host_address_ordering(&host(0x7000), &count),
                    Err(TerminalInterpretError::HostAddressMixed)
                );
            }

            #[test]
            fn each_malformed_refusal_names_its_own_check() {
                let first = malformed();
                let second = malformed();
                assert_ne!(first, second);
                // `malformed` records its caller, so the report names this file.
                let report = first.to_string();
                assert!(report.contains(concat!(file!(), ":")), "{report}");
            }
        }
    }
    pub(crate) mod trapping {
        use crate::boundary::errors::{TerminalInterpretError, malformed};
        use crate::boundary::results::{TerminalCrash, TerminalCrashSite, TerminalExecutionStatus};
        use crate::boundary::values::TerminalScalarValue;
        use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
        use semantic_vocabulary::ValueId;
        use terminal_psi::{CrashCause, OperationKind, TrappingIntegerOperation};

        impl TerminalExecution<'_> {
            pub(crate) fn operation_trap(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> TerminalCrash {
                let crash = TerminalCrash {
                    site: TerminalCrashSite::Operation {
                        machine: self.current_machine,
                        block: self.current,
                        operation: operation.id,
                    },
                    cause: CrashCause::Trap,
                    site_guard: Vec::new(),
                    frontier_lower_bound: self.live_claims.keys().copied().collect(),
                };
                self.crash = Some(crash.clone());
                crash
            }

            pub(crate) fn execute_trapping_integer(
                &mut self,
                operation: &terminal_psi::Operation,
            ) -> Result<OperationFlow, TerminalInterpretError> {
                dispatched_operation!(operation => TrappingInteger { operation: trapping });
                let result_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
                let binary = |execution: &Self, left: ValueId, right: ValueId| {
                    let (left_type, left) = execution.integer_operand_big(left)?;
                    let (right_type, right) = execution.integer_operand_big(right)?;
                    if left_type != result_type || right_type != result_type {
                        return Err(malformed());
                    }
                    Ok((left, right))
                };
                let exact = match trapping {
                    TrappingIntegerOperation::Add { left, right } => {
                        let (left, right) = binary(self, left, right)?;
                        result_type.exact_add_big(result_type, &left, result_type, &right)
                    }
                    TrappingIntegerOperation::Subtract { left, right } => {
                        let (left, right) = binary(self, left, right)?;
                        result_type.exact_sub_big(result_type, &left, result_type, &right)
                    }
                    TrappingIntegerOperation::Multiply { left, right } => {
                        let (left, right) = binary(self, left, right)?;
                        result_type.exact_mul_big(&left, &right)
                    }
                    TrappingIntegerOperation::Divide { left, right } => {
                        let (left, right) = binary(self, left, right)?;
                        result_type.exact_div_big(&left, &right)
                    }
                    TrappingIntegerOperation::Remainder { left, right } => {
                        let (left, right) = binary(self, left, right)?;
                        result_type.exact_rem_big(&left, &right)
                    }
                    TrappingIntegerOperation::ShiftLeft { value, count }
                    | TrappingIntegerOperation::ShiftRight { value, count } => {
                        let (value_type, value) = self.integer_operand_big(value)?;
                        let (count_type, count) = self.integer_operand_big(count)?;
                        if value_type != result_type {
                            return Err(malformed());
                        }
                        if matches!(trapping, TrappingIntegerOperation::ShiftLeft { .. }) {
                            result_type.exact_shift_left_big(&value, count_type, &count)
                        } else {
                            result_type.exact_shift_right_big(&value, count_type, &count)
                        }
                    }
                    TrappingIntegerOperation::Convert { operand } => {
                        let (source_type, value) = self.integer_operand_big(operand)?;
                        source_type.exact_cast_big_to(result_type, &value)
                    }
                };
                let Some(value) = exact else {
                    return Ok(OperationFlow::Yield(TerminalExecutionStatus::Crashed(
                        self.operation_trap(operation),
                    )));
                };
                let stored =
                    TerminalScalarValue::from_integer_big(result_type, value).ok_or(malformed())?;
                self.store_scalar(operation, stored)
            }
        }
    }

    pub(crate) use integer::integer_scalar_type;

    use crate::boundary::values::TerminalScalarValue;
    use numerics::float_semantics::{FloatFormat, FloatMeaning, FloatSemantics};
    use semantic_vocabulary::IeeeFloatFormat;

    pub(crate) fn terminal_scalar_belongs_to_type(value: &TerminalScalarValue) -> bool {
        match value {
            TerminalScalarValue::Callable { .. } | TerminalScalarValue::Boolean(_) => true,
            TerminalScalarValue::Integer { scalar_type, value } => scalar_type.admits(*value),
            TerminalScalarValue::WideInteger { scalar_type, value } => {
                scalar_type.admits_big(value)
            }
            TerminalScalarValue::HostAddress {
                scalar_type,
                address,
            } => {
                *address != 0
                    && scalar_type.is_address()
                    && scalar_type.admits(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                        *address,
                    )))
            }
            TerminalScalarValue::IeeeFloat(_) | TerminalScalarValue::UndeterminedNaN(_) => true,
        }
    }

    pub(crate) fn ieee_float_compare(
        comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
        left: FloatMeaning,
        right: FloatMeaning,
    ) -> bool {
        use semantic_vocabulary::IeeeFloatComparisonOperation;
        match comparison {
            IeeeFloatComparisonOperation::Equal => FloatSemantics::equal(&left, &right),
            IeeeFloatComparisonOperation::NotEqual => !FloatSemantics::equal(&left, &right),
            IeeeFloatComparisonOperation::Less => FloatSemantics::less(&left, &right),
            IeeeFloatComparisonOperation::LessOrEqual => {
                FloatSemantics::less_or_equal(&left, &right)
            }
            IeeeFloatComparisonOperation::Greater => FloatSemantics::greater(&left, &right),
            IeeeFloatComparisonOperation::GreaterOrEqual => {
                FloatSemantics::greater_or_equal(&left, &right)
            }
        }
    }

    pub(crate) fn nearest_ieee_float_fused_multiply_add(
        format: IeeeFloatFormat,
        left: FloatMeaning,
        right: FloatMeaning,
        addend: FloatMeaning,
        evaluation: float_result_policy::FloatEvaluation,
    ) -> TerminalScalarValue {
        let arithmetic = match format {
            IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
            IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
        };
        let meaning = FloatSemantics::fused_multiply_add(arithmetic, &left, &right, &addend);
        evaluation.arithmetic_result(format, &meaning)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::storage::primitive_storage::scalar_reference_observation;
        use semantic_vocabulary::{
            IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, ScalarType,
        };

        #[test]
        fn only_a_determined_nan_can_be_observed_as_integer_bits() {
            for presented in [
                IeeeFloatValue::Binary32(0xff80_0123),
                IeeeFloatValue::Binary64(0xfff0_0000_0000_0123),
            ] {
                let (width, bits) = match presented {
                    IeeeFloatValue::Binary32(bits) => (32, u128::from(bits)),
                    IeeeFloatValue::Binary64(bits) => (64, u128::from(bits)),
                };
                let format = presented.format();
                let integer = IntegerType::new(IntegerSign::Unsigned, width).unwrap();
                let presented = TerminalScalarValue::IeeeFloat(presented);
                assert_eq!(
                    scalar_reference_observation(presented, ScalarType::Integer(integer)).unwrap(),
                    TerminalScalarValue::Integer {
                        scalar_type: integer,
                        value: IntegerValue::Unsigned(bits)
                    },
                );
                let fma = |evaluation| {
                    nearest_ieee_float_fused_multiply_add(
                        format,
                        FloatMeaning::Zero { negative: false },
                        FloatMeaning::Infinity { negative: false },
                        FloatMeaning::Zero { negative: false },
                        evaluation,
                    )
                };
                let unknown = fma(float_result_policy::FloatEvaluation::CompileTime);
                assert_eq!(unknown, TerminalScalarValue::UndeterminedNaN(format));
                assert_eq!(
                    scalar_reference_observation(unknown.clone(), ScalarType::IeeeFloat(format))
                        .unwrap(),
                    unknown,
                );
                assert!(
                    scalar_reference_observation(unknown.clone(), ScalarType::Integer(integer))
                        .is_err()
                );
                assert!(
                    float_result_policy::operand_meaning(unknown.clone())
                        .unwrap()
                        .is_nan()
                );
                assert!(unknown.literal().is_none());
                assert!(
                    scalar_reference_observation(
                        fma(float_result_policy::FloatEvaluation::Runtime),
                        ScalarType::Integer(integer)
                    )
                    .is_ok()
                );
            }
        }
    }
}
