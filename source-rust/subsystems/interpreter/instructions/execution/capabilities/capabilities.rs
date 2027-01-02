// Walks reachable machines and blocks from an entry to verify host capabilities, imports, providers, and scalar dependencies before execution.

use crate::boundary::effects::{AdmittedBoundarySupply, TerminalRuntimeSupplies};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::embedding::program::AdmittedTerminalProgram;
use semantic_vocabulary::{BoundaryMachineId, ExternalCompletionKind, MachineId};
use terminal_psi::{BoundaryCompletion, OperationKind, Terminator};
use terminal_semantics::callable_values::{
    BoundCallableValues, CallableValuePreparationError, CallableValueView,
};
use terminal_semantics::descriptor_results::{FlatIdMap, terminal_access_origin_graph};
use terminal_semantics::{AccessRamOriginAnalysis, MachineReachability, ModuleAnalyses};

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
    use terminal_psi::{StructuralAccess, StructuralTypeShape};
    let name = match &declaration.shape {
        StructuralTypeShape::Reference {
            access: StructuralAccess::SharedBorrow,
            ..
        } => "borrow_at",
        StructuralTypeShape::Reference {
            access: StructuralAccess::MutableBorrow,
            ..
        } => "borrow_mutable_at",
        StructuralTypeShape::Reference {
            access: StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow,
            ..
        }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => match declaration.shape.native_slice_access() {
            Some(StructuralAccess::SharedBorrow) => "borrow_slice_at",
            Some(StructuralAccess::MutableBorrow) => "borrow_slice_mut_at",
            Some(StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow) | None => {
                return malformed();
            }
        },
    };
    TerminalInterpretError::UnsupportedCapability(
        TerminalUnsupportedCapability::NativeAddressBorrow {
            machine,
            operation: name,
        },
    )
}

const NO_IMPORT_PARENT: u32 = u32::MAX;

/// One witness per reachable import, sharing caller prefixes from the
/// capability walk. Only hosts that request diagnostics allocate this map.
#[derive(Default)]
pub struct TerminalImportPaths {
    // Indices are traversal ordinals, independent of module ID ranges.
    // `NO_IMPORT_PARENT` marks the entry machine.
    machines: Vec<(MachineId, u32)>,
    imports: Vec<(BoundaryMachineId, u32)>,
}

impl TerminalImportPaths {
    pub fn call_path(&self, boundary: BoundaryMachineId) -> Option<Vec<MachineId>> {
        let &(first, first_node) = self.imports.first()?;
        // Fast path for contiguous 1-based boundary IDs: check the direct offset
        // before falling back to binary search on sparse IDs.
        let start_node = if boundary < first {
            return None;
        } else if boundary == first {
            first_node
        } else {
            let last_index = self.imports.len() - 1;
            if last_index == 0 {
                return None;
            }
            let (last, last_node) = self.imports[last_index];
            if boundary > last {
                return None;
            } else if boundary == last {
                last_node
            } else if last_index <= 1 {
                return None;
            } else {
                let first_raw = first.get();
                let offset = (boundary.get() - first_raw) as usize;
                if last.get() - first_raw == last_index as u64
                    || (offset < last_index && self.imports[offset].0 == boundary)
                {
                    self.imports[offset].1
                } else {
                    let import = self.imports[1..last_index]
                        .binary_search_by_key(&boundary, |&(id, _)| id)
                        .ok()?;
                    self.imports[import + 1].1
                }
            }
        };
        let mut current = start_node;
        let mut path = Vec::new();
        while current != NO_IMPORT_PARENT {
            let (machine, parent) = self.machines[current as usize];
            path.push(machine);
            current = parent;
        }
        path.reverse();
        Some(path)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalExecutionRequirements {
    pub imports: Vec<BoundaryMachineId>, // Sorted, deduplicated boundary slots that need host or component adapters.
    pub missing_providers: Vec<BoundaryMachineId>, // Sorted, deduplicated installation-bound or provider-backed slots without a selected provider.
    pub external_completions: Vec<TerminalExternalCompletionDemand>, // Sorted, deduplicated process-exit / external-completion sites requiring admission.
    pub scalar_applications: Vec<semantic_vocabulary::ScalarApplicationId>, // Sorted, deduplicated scalar applications read directly or via inline storage extents.
    pub scalar_entry_conditions: Vec<semantic_vocabulary::ScalarApplicationId>, // Evaluated scalar applications whose entry machine is reachable and carries conditions.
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
    analyses: PreparedAnalyses<'program>,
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
            analyses: PreparedAnalyses::Owned(Box::new(module_analyses(module))),
            implementations: boundary_implementations(&program.program, installation).ok(),
        }
    }

    pub(crate) fn with_shared_analyses<'m>(
        program: &'program crate::TerminalProgram<'artifact>,
        analyses: &'program ModuleAnalyses<'m>,
        installation: Option<&TerminalRuntimeSupplies>,
    ) -> Self {
        Self {
            program,
            module: analyses.module(),
            analyses: PreparedAnalyses::Shared(analyses),
            implementations: boundary_implementations(&program.program, installation).ok(),
        }
    }

    /// The program this projection was built from.
    pub fn program(&self) -> &'program crate::TerminalProgram<'artifact> {
        self.program
    }

    /// Pre-initializes the shared `ModuleAnalyses::callable_values` projection
    /// on the caller's thread (for example, on a `worker_budget` worker before
    /// spawning cohort test threads).
    pub fn warm(&self) {
        self.analyses.warm();
    }
}

/// A module's analyses, or the refusal of a module that has none.
type PreparedBundle<'module> = Result<ModuleAnalyses<'module>, TerminalInterpretError>;

enum PreparedAnalyses<'program> {
    Owned(Box<PreparedBundle<'program>>),
    Shared(&'program ModuleAnalyses<'program>),
}

impl<'program> PreparedAnalyses<'program> {
    fn as_ref(&self) -> Result<&ModuleAnalyses<'program>, &TerminalInterpretError> {
        match self {
            Self::Owned(bundle) => bundle.as_ref().as_ref(),
            Self::Shared(analyses) => Ok(analyses),
        }
    }

    fn warm(&self) {
        if let Ok(analyses) = self.as_ref() {
            let _ = analyses.callable_values();
        }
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
        TerminalInterpretError::ScalarApplicationEvaluation(error.in_module(module).into())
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

/// Options for computing a program's execution requirements.
#[derive(Default)]
pub struct TerminalExecutionRequirementsRequest<'a, 'analysis, 'artifact> {
    pub installation: Option<&'a TerminalRuntimeSupplies>,
    pub private_entry_ram: &'a [psi_entry_memory::CheckedPrivateEntryRamRecipe],
    pub scalars: Option<&'a psi_scalar_applications::AdmittedScalarApplications>,
    pub callable_analysis: Option<&'a TerminalCallableAnalysis<'analysis, 'artifact>>,
    pub import_paths: Option<&'a mut TerminalImportPaths>,
}

impl<'a> TerminalExecutionRequirementsRequest<'a, '_, '_> {
    pub fn installed(installation: &'a TerminalRuntimeSupplies) -> Self {
        Self::for_installation(Some(installation))
    }

    pub fn for_installation(installation: Option<&'a TerminalRuntimeSupplies>) -> Self {
        Self {
            installation,
            ..Self::default()
        }
    }
}

pub(crate) fn check(
    program: &AdmittedTerminalProgram,
    request: TerminalExecutionRequirementsRequest<'_, '_, '_>,
) -> Result<TerminalExecutionRequirements, TerminalInterpretError> {
    let TerminalExecutionRequirementsRequest {
        installation,
        private_entry_ram,
        scalars,
        callable_analysis: analysis,
        import_paths: paths,
    } = request;
    let scalar_scope = scalars.map(|admission| admission.primary());
    let entry = program.resolve_entry(installation)?;
    if private_entry_ram.iter().any(|recipe| {
        !installation
            .and_then(|supplies| supplies.target_layouts.as_deref())
            .is_some_and(|layouts| layouts == recipe.layouts())
            || !program
                .target_layouts
                .as_deref()
                .is_some_and(|layouts| layouts == recipe.layouts())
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
        None if program.is_fixture() => {
            let owned = module_analyses(module);
            check_reach(
                program,
                installation,
                private_entry_ram,
                scalar_scope,
                entry,
                CheckAnalyses::Borrowed(owned.as_ref()),
                None,
                paths,
            )
        }
        None => check_reach(
            program,
            installation,
            private_entry_ram,
            scalar_scope,
            entry,
            CheckAnalyses::Program,
            None,
            paths,
        ),
        Some(analysis) => {
            if !std::ptr::eq(analysis.module, module) {
                return Err(malformed());
            }
            check_reach(
                program,
                installation,
                private_entry_ram,
                scalar_scope,
                entry,
                CheckAnalyses::Borrowed(analysis.analyses.as_ref()),
                Some(&analysis.implementations),
                paths,
            )
        }
    }
}

enum CheckAnalyses<'a, 'm> {
    Borrowed(Result<&'a ModuleAnalyses<'m>, &'a TerminalInterpretError>),
    Program,
}

/// Reached internal assembly returns must satisfy the checked assembly return
/// contract for the installed target environment. A boundary candidate must
/// instead satisfy its own selected policy.
fn check_assembly_return(
    program: &AdmittedTerminalProgram,
    machine: &terminal_psi::TerminalMachine,
    view: terminal_psi::AsmRegisterView,
    target: Option<&str>,
) -> Result<(), TerminalInterpretError> {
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
    let Some(target) = target else {
        return Err(reject("assembly return requires a concrete native target"));
    };
    if !matches!(&machine.result, terminal_psi::TerminalMachineResult::Scalar(result)
        if matches!(result.scalar_type, semantic_vocabulary::ScalarType::Integer(integer)
            if !integer.is_address() && integer.bits() == Some(32)))
        || !view.target().accepts_target_name(target)
        || !view.is_ordinary_scalar_result()
    {
        return Err(reject(
            "authored assembly register does not hold this calling convention's scalar result",
        ));
    }
    Ok(())
}

fn sort_and_dedup_unstable<T: Ord>(values: &mut Vec<T>) {
    if values.len() <= 1 || values.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    if !values.is_sorted() {
        values.sort_unstable();
    }
    values.dedup();
}

/// Removes every element of `excluded` from `values` in a single O(N + M)
/// pass. Both slices must be sorted ascending without duplicates.
fn retain_excluding_sorted<T: Ord>(values: &mut Vec<T>, excluded: &[T]) {
    if excluded.is_empty() || values.is_empty() {
        return;
    }
    let mut excluded_index = 0usize;
    values.retain(|value| {
        while excluded_index < excluded.len() && excluded[excluded_index] < *value {
            excluded_index += 1;
        }
        if excluded_index < excluded.len() && excluded[excluded_index] == *value {
            excluded_index += 1;
            false
        } else {
            true
        }
    });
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
    analyses: CheckAnalyses<'_, '_>,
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
    let mut imports: Vec<BoundaryMachineId> = Vec::new();
    let mut missing_providers: Vec<BoundaryMachineId> = Vec::new();
    let mut installation_bound_call = false;
    let mut access_candidates = Vec::new();
    let mut external_completion = None;
    let mut external_demands = Vec::new();
    let mut resolve_completion = |boundary, kind| {
        let callee = crate::engine::calls::boundary_calls::completion_callee(
            program,
            installation
                .and_then(|row| row.supplies.get(&boundary))
                .copied(),
            boundary,
        )?;
        if callee.is_none() {
            external_demands.push(TerminalExternalCompletionDemand {
                boundary: program
                    .verified_boundary_machine(&boundary)?
                    .external_completion_requirement(),
                kind,
            });
        }
        Ok::<_, TerminalInterpretError>(callee)
    };
    let mut scalar_applications: Vec<semantic_vocabulary::ScalarApplicationId> = Vec::new();
    let track_storage_extents = program.has_application_array_extents();
    let mut declarations = None;
    let build_declarations = || {
        program
            .structural_types()
            .values()
            .map(|declaration| (declaration.id, declaration))
            .collect::<FlatIdMap<_, _>>()
    };
    let mut storage_roots: Vec<semantic_vocabulary::StructuralTypeId> = Vec::new();
    if let CheckAnalyses::Borrowed(Err(error)) = analyses {
        return Err(error.clone());
    }
    // Refuse in the order a fresh projection fails: the module
    // projection, this installation's providers, then their application
    // to the projection. Sealed programs with no bound provider overlays
    // defer whole-module callable projection until a reachable `CallMachine`
    // actually demands it.
    let prepare_bound_callables = |implementations: &[terminal_semantics::callable_values::CallableBoundaryImplementation]|
     -> Result<BoundCallableValues<'_>, TerminalInterpretError> {
        let values = match analyses {
            CheckAnalyses::Borrowed(analyses) => {
                let analyses = analyses.map_err(Clone::clone)?;
                project_callable_values(analyses)?
            }
            CheckAnalyses::Program => {
                let module = program.catalogs.as_ref().as_ref();
                let rows = program
                    .callable_values_rows()
                    .map_err(|error| projection_error(module, error.clone()))?;
                rows.view(module, None)
            }
        };
        select_implementations(values, implementations)
    };
    let implementations = boundary_implementations(program, installation)?;
    if prepared.is_some_and(|prepared| prepared.as_ref() != Some(&implementations)) {
        return Err(malformed());
    }
    let eager_callable_values = program.is_fixture();
    let mut bound_callables = if eager_callable_values {
        Some(prepare_bound_callables(&implementations)?)
    } else {
        None
    };
    let callable_roots = [entry];
    let mut callable_invocations = None;
    let mut pending = vec![entry];
    // Filled only while collecting witnesses. Each pending callee receives
    // the ordinal of the machine that scheduled it.
    let mut pending_parents: Vec<u32> = Vec::new();
    let mut visited = MachineReachability::new(&program.catalogs);
    let mut block_positions: Vec<(semantic_vocabulary::BlockId, usize)> = Vec::new();
    let mut blocks: Vec<semantic_vocabulary::BlockId> = Vec::new();
    let mut visited_blocks: Vec<bool> = Vec::new();
    while let Some(machine_id) = pending.pop() {
        let parent = pending_parents.pop().unwrap_or(NO_IMPORT_PARENT);
        let (machine, first_visit) =
            visited
                .visit(machine_id)
                .ok_or(TerminalInterpretError::VerifiedCallTargetMissing(
                    machine_id,
                ))?;
        if !first_visit {
            continue;
        }
        let ordinal = paths.as_deref_mut().map(|paths| {
            let index =
                u32::try_from(paths.machines.len()).expect("reachable machine ordinal fits in u32");
            assert_ne!(
                index, NO_IMPORT_PARENT,
                "reachable machine ordinal collides with NO_IMPORT_PARENT sentinel"
            );
            paths.machines.push((machine_id, parent));
            index
        });
        let mut record_import = |boundary| {
            if imports.last() != Some(&boundary) {
                imports.push(boundary);
                if let (Some(paths), Some(index)) = (paths.as_deref_mut(), ordinal) {
                    paths.imports.push((boundary, index));
                }
            }
        };
        if machine.declaration.is_some()
            && scalar_scope
                .is_some_and(|scope| !scope.admits_machine(&program.catalogs, machine_id))
        {
            return Err(TerminalInterpretError::ScalarApplicationEvaluation(
            "execution reaches an authored body outside the completed scalar application closure".into(),
        ));
        }
        if track_storage_extents {
            storage_roots.extend(
                machine
                    .structural_parameters
                    .iter()
                    .map(|parameter| parameter.structural_type),
            );
        }
        let requirement = machine.assembly_target_requirement;
        if requirement != terminal_psi::RegisterTargetApplicability::Any
            && (selected_target
                .zip(layout_target)
                .is_some_and(|(selected, layout)| selected != layout)
                || !target.is_some_and(|target| requirement.accepts_target_name(target)))
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "assembly catalog target requirement is not established by the target environment",
            ));
        }
        let body = program
            .machine_body(machine_id)
            .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
        let block_count = body.block_count();
        // `TerminalMachine::block` scans the machine's blocks, so this walk
        // over every reachable block finds each one through a sorted index.
        block_positions.clear();
        for position in 0..block_count {
            if let Some(id) = body.block_id_at(position) {
                block_positions.push((id, position));
            }
        }
        if !block_positions.is_sorted() {
            block_positions.sort_unstable();
        }
        blocks.clear();
        blocks.push(machine.entry);
        visited_blocks.clear();
        visited_blocks.resize(block_count, false);
        let mut known_bools: std::collections::HashMap<semantic_vocabulary::ValueId, bool> =
            std::collections::HashMap::new();
        while let Some(block_id) = blocks.pop() {
            // The first block with this id, as `TerminalMachine::block` finds it.
            let first = usize::try_from(block_id.get().saturating_sub(1))
                .ok()
                .filter(|&slot| {
                    slot < block_positions.len()
                        && block_positions[slot].0 == block_id
                        && (slot == 0 || block_positions[slot - 1].0 < block_id)
                })
                .unwrap_or_else(|| first_block_position(&block_positions, block_id));
            let position = block_positions
                .get(first)
                .filter(|(id, _)| *id == block_id)
                .map(|(_, position)| *position)
                .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
            if std::mem::replace(&mut visited_blocks[position], true) {
                continue;
            }
            let block_fields = body
                .block_fields(position)
                .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
            if let Some(terminal_psi::AssemblyExitConstraint::ScalarReturn(view)) =
                block_fields.assembly_exit
            {
                check_assembly_return(program, machine, *view, target)?;
            }
            if track_storage_extents {
                storage_roots.extend(
                    block_fields
                        .structural_parameters
                        .iter()
                        .map(|parameter| parameter.structural_type),
                );
            }
            let op_count = body.block_operation_count(position);
            for operation_index in 0..op_count {
                let operation = body
                    .operation_at(position, operation_index)
                    .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
                let operation = operation.as_ref();
                if track_storage_extents {
                    storage_roots.extend(
                        operation
                            .result
                            .structural()
                            .map(|result| result.structural_type),
                    );
                    for (storage, _) in operation.kind.storage_uses() {
                        let declarations = declarations.get_or_insert_with(build_declarations);
                        terminal_semantics::storage_operand_dependencies(
                            machine,
                            declarations,
                            storage,
                            &mut storage_roots,
                            |_| true,
                        )
                        .map_err(|reason| {
                            TerminalInterpretError::ScalarApplicationEvaluation(reason.into())
                        })?;
                    }
                }
                if let Some(scalar) = operation.result.scalar() {
                    let evaluated =
                        if let OperationKind::BooleanConstant { value } = &operation.kind {
                            Some(*value)
                        } else if let OperationKind::BooleanNot { operand } = &operation.kind {
                            known_bools.get(operand).map(|value| !value)
                        } else if let OperationKind::BooleanEqual { left, right } = &operation.kind
                        {
                            match (known_bools.get(left), known_bools.get(right)) {
                                (Some(left), Some(right)) => Some(left == right),
                                _ => None,
                            }
                        } else if let OperationKind::CpuSupports { feature } = &operation.kind {
                            target.and_then(|target_name| {
                                let foreign = match feature {
                                    language_core::cpu_features::CpuFeature::X86_64(_) => {
                                        !terminal_psi::RegisterTargetApplicability::X86_64
                                            .accepts_target_name(target_name)
                                    }
                                    language_core::cpu_features::CpuFeature::Aarch64(_) => {
                                        !terminal_psi::RegisterTargetApplicability::Aarch64
                                            .accepts_target_name(target_name)
                                    }
                                };
                                foreign.then_some(false)
                            })
                        } else {
                            None
                        };
                    if let Some(value) = evaluated {
                        known_bools.insert(scalar.id, value);
                    }
                }
                if let OperationKind::ReadScalarApplication { application } = operation.kind {
                    scalar_applications.push(application);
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
                        event:
                            terminal_psi::RegisterAccessEvent::CpuPause
                            | terminal_psi::RegisterAccessEvent::CpuNop
                            | terminal_psi::RegisterAccessEvent::Aarch64ReadDit
                            | terminal_psi::RegisterAccessEvent::Aarch64EnableDit
                            | terminal_psi::RegisterAccessEvent::Aarch64RestoreDit { .. }
                            | terminal_psi::RegisterAccessEvent::Aarch64SpeculationBarrier
                            | terminal_psi::RegisterAccessEvent::PrefetchRead { .. },
                        ..
                    } => None,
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
                    OperationKind::FxState { operation, .. } => {
                        return Err(TerminalInterpretError::UnsupportedCapability(
                            TerminalUnsupportedCapability::RegisterAccess {
                                operation: terminal_psi::RegisterOperation::FxState(*operation),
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
                        let bound = match bound_callables.as_ref() {
                            Some(bound) => bound,
                            None => bound_callables.insert(prepare_bound_callables(&implementations)?),
                        };
                        let callable_values = bound.view();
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
                            let supplied_by_provider_loader = values.inputs.is_empty()
                                && !values.unresolved_ceilings.is_empty()
                                && values.unresolved_ceilings.iter().all(|&contract| {
                                    program.catalogs.interfaces.boundary_machines.iter().any(
                                        |boundary| {
                                            matches!(
                                                terminal_semantics::hosted_provider_loader(
                                                    &program.catalogs,
                                                    boundary,
                                                ),
                                                Some(terminal_semantics::HostedProviderLoaderShape {
                                                    operations:
                                                        terminal_semantics::ProviderOperationsShape::CallableRecord {
                                                            ref operations,
                                                            ..
                                                        },
                                                    ..
                                                }) if operations
                                                    .iter()
                                                    .any(|op| op.contract_id == contract)
                                            )
                                        },
                                    )
                                });
                            if !supplied_by_provider_loader {
                                return Err(TerminalInterpretError::ScalarApplicationEvaluation(
                                    "execution capabilities require the actual callable inputs for this entry".into(),
                                ));
                            }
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
                            if !external_completion.is_some_and(|(found, _)| *boundary >= found) {
                                external_completion = Some((*boundary, kind));
                            }
                            continue;
                        }
                        let supply =
                            installation.and_then(|installation| installation.supplies.get(boundary));
                        if supply.is_none()
                            && let OperationKind::BoundaryCall {
                                structural_arguments,
                                ..
                            } = &operation.kind
                        {
                            access_candidates.push((
                                machine_id,
                                (
                                    block_fields.id,
                                    u32::try_from(operation_index)
                                        .map_err(|_| crate::boundary::errors::malformed())?,
                                ),
                                *boundary,
                                structural_arguments.to_vec(),
                            ));
                        }
                        match supply {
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
                                missing_providers.push(*boundary);
                                None
                            }
                            None => {
                                record_import(*boundary);
                                None
                            }
                        }
                    }
                    kind @ OperationKind::CpuSupports { .. } | kind @ OperationKind::PackedIntegerUnary { .. } | kind @ OperationKind::PackedIntegerBinary { .. } | kind @ OperationKind::PackedIntegerTernary { .. } | kind @ OperationKind::PackedFloatUnary { .. } | kind @ OperationKind::PackedFloatBinary { .. } | kind @ OperationKind::PackedFloatTernary { .. } | kind @ OperationKind::ReadScalarApplication { .. } | kind @ OperationKind::MachineAddress { .. } | kind @ OperationKind::UpgradeMutability { .. } | kind @ OperationKind::StorageAddress { .. } | kind @ OperationKind::StorageAlignment { .. } | kind @ OperationKind::FixedArrayLength { .. } | kind @ OperationKind::EstablishAccessReference { .. } | kind @ OperationKind::EstablishReference { .. } | kind @ OperationKind::ReleaseReference { .. } | kind @ OperationKind::EstablishScalarArray { .. } | kind @ OperationKind::EstablishActivationClaim { .. } | kind @ OperationKind::ReleaseActivationClaim { .. } | kind @ OperationKind::SplitActivationClaim { .. } | kind @ OperationKind::MergeActivationClaim { .. } | kind @ OperationKind::EstablishStructuralArray { .. } | kind @ OperationKind::EstablishZeroedStructural { .. } | kind @ OperationKind::EstablishStructuralLocal { .. } | kind @ OperationKind::EstablishPrimitiveLocal { .. } | kind @ OperationKind::PrimitiveScalarRead { .. } | kind @ OperationKind::StructuralByteSequenceFieldLength { .. } | kind @ OperationKind::StructuralByteSequenceFieldByteStore { .. } | kind @ OperationKind::WriteOnlyPrimitiveStore { .. } | kind @ OperationKind::ByteSequenceStore { .. } | kind @ OperationKind::StructuralByteSequenceFieldStore { .. } | kind @ OperationKind::StructuralByteViewFieldStore { .. } | kind @ OperationKind::StructuralByteSequenceFieldRead { .. } | kind @ OperationKind::StructuralScalarFieldStore { .. } | kind @ OperationKind::MoveStructuralField { .. } | kind @ OperationKind::StoreStructuralField { .. } | kind @ OperationKind::EstablishScalarCase { .. } | kind @ OperationKind::EstablishStructuralCase { .. } | kind @ OperationKind::StructuralCaseMembership { .. } | kind @ OperationKind::MoveStructuralValue { .. } | kind @ OperationKind::DecomposeStructuralValue { .. } | kind @ OperationKind::TransformContent { .. } | kind @ OperationKind::StructuralLeafCopy { .. } | kind @ OperationKind::StructuralCaseLeafCopy { .. } | kind @ OperationKind::EstablishByteSequenceConcatenation { .. } | kind @ OperationKind::EstablishByteSequenceLiteral { .. } | kind @ OperationKind::ByteSequenceLength { .. } | kind @ OperationKind::ByteSequenceRead { .. } | kind @ OperationKind::ByteSequenceWrite { .. } | kind @ OperationKind::ByteSequenceSubslice { .. } | kind @ OperationKind::ByteSequencePredicate { .. } | kind @ OperationKind::ByteSequenceEqual { .. } | kind @ OperationKind::EstablishElementView { .. } | kind @ OperationKind::EstablishMutableElementView { .. } | kind @ OperationKind::ElementViewLength { .. } | kind @ OperationKind::ElementViewRead { .. } | kind @ OperationKind::ElementViewSubslice { .. } | kind @ OperationKind::ElementViewFixedArray { .. } | kind @ OperationKind::ElementViewWrite { .. } | kind @ OperationKind::EstablishTrivialAffineLocal { .. } | kind @ OperationKind::EstablishRecord { .. } | kind @ OperationKind::SelectMachine { .. } | kind @ OperationKind::Call { .. } | kind @ OperationKind::CallUnit { .. } | kind @ OperationKind::CallStructuralScalar { .. } | kind @ OperationKind::CallStructural { .. } | kind @ OperationKind::CallStructuralWithScalarArguments { .. } | kind @ OperationKind::PortWrite { .. } | kind @ OperationKind::IntegerConstant { .. } | kind @ OperationKind::BooleanConstant { .. } | kind @ OperationKind::IeeeFloatConstant { .. } | kind @ OperationKind::FloatResultPolicy { .. } | kind @ OperationKind::IeeeFloatCompare { .. } | kind @ OperationKind::ScalarRepresentationView { .. } | kind @ OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. } | kind @ OperationKind::ScalarStructuralField { .. } | kind @ OperationKind::BooleanNot { .. } | kind @ OperationKind::BooleanEqual { .. } | kind @ OperationKind::IntegerEqual { .. } | kind @ OperationKind::IntegerLessThan { .. } | kind @ OperationKind::IntegerLessOrEqual { .. } | kind @ OperationKind::IntegerBitwiseNot { .. } | kind @ OperationKind::IntegerBitOp { .. } | kind @ OperationKind::IntegerWiden { .. } | kind @ OperationKind::IntegerExactCast { .. } | kind @ OperationKind::IntegerBitwiseAnd { .. } | kind @ OperationKind::IntegerBitwiseOr { .. } | kind @ OperationKind::IntegerBitwiseXor { .. } | kind @ OperationKind::WrappingIntegerShiftLeft { .. } | kind @ OperationKind::WrappingIntegerShiftRight { .. } | kind @ OperationKind::ExactIntegerShiftLeft { .. } | kind @ OperationKind::ExactIntegerShiftRight { .. } | kind @ OperationKind::ExactIntegerAdd { .. } | kind @ OperationKind::ExactIntegerSubtract { .. } | kind @ OperationKind::ExactIntegerMultiply { .. } | kind @ OperationKind::ExactIntegerDivide { .. } | kind @ OperationKind::ExactIntegerRemainder { .. } | kind @ OperationKind::WrappingIntegerDivide { .. } | kind @ OperationKind::WrappingIntegerRemainder { .. } | kind @ OperationKind::SaturatingIntegerDivide { .. } | kind @ OperationKind::SaturatingIntegerRemainder { .. } | kind @ OperationKind::WrappingIntegerAdd { .. } | kind @ OperationKind::SaturatingIntegerAdd { .. } | kind @ OperationKind::WrappingIntegerSubtract { .. } | kind @ OperationKind::SaturatingIntegerSubtract { .. } | kind @ OperationKind::WrappingIntegerMultiply { .. } | kind @ OperationKind::SaturatingIntegerMultiply { .. } | kind @ OperationKind::TrappingInteger { .. } | kind @ OperationKind::ScalarSelect { .. } | kind @ OperationKind::ScalarClassify { .. } | kind @ OperationKind::ScalarDeclassify { .. } | kind @ OperationKind::ReclassifyStorage { .. } | kind @ OperationKind::AtomicAccess { .. } | kind @ OperationKind::AtomicFence { .. } => kind.direct_callee(),
                };
                if let Some(callee) = callee {
                    pending.push(callee);
                }
            }
            let block_terminator = body
                .terminator_at(position)
                .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
            if track_storage_extents {
                for storage in block_terminator.storage_uses() {
                    let declarations = declarations.get_or_insert_with(build_declarations);
                    terminal_semantics::storage_operand_dependencies(
                        machine,
                        declarations,
                        storage.into(),
                        &mut storage_roots,
                        |_| true,
                    )
                    .map_err(|reason| {
                        TerminalInterpretError::ScalarApplicationEvaluation(reason.into())
                    })?;
                }
            }
            let mut folded_conditional = None;
            match block_terminator.as_ref() {
                Terminator::InvokeNoNormal { callee, .. } => pending.push(*callee),
                Terminator::ExternalCompletion { boundary, kind, .. } => {
                    if let Some(callee) = resolve_completion(*boundary, *kind)? {
                        pending.push(callee);
                    }
                }
                Terminator::PrivilegeExit { kind, .. } => {
                    return Err(TerminalInterpretError::UnsupportedCapability(
                        TerminalUnsupportedCapability::RegisterAccess {
                            operation: terminal_psi::RegisterOperation::PrivilegeExit(*kind),
                        },
                    ));
                }
                Terminator::Jump { target, .. } => blocks.push(*target),
                Terminator::Conditional {
                    condition,
                    when_true,
                    when_false,
                } => {
                    folded_conditional = known_bools.get(condition).copied();
                    match folded_conditional {
                        Some(true) => blocks.push(when_true.target),
                        Some(false) => blocks.push(when_false.target),
                        None => blocks.extend([when_true.target, when_false.target]),
                    }
                }
                Terminator::StructuralCase { cases, .. } => {
                    blocks.extend(cases.iter().map(|edge| edge.target))
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. } => {}
            }
            match (block_terminator.as_ref(), folded_conditional) {
                (
                    Terminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    },
                    Some(taken),
                ) => {
                    let edge = if taken { when_true } else { when_false };
                    pending.extend(
                        edge.cleanup_actions
                            .iter()
                            .filter_map(|action| action.invoked_machine()),
                    );
                }
                _ => {
                    pending.extend(
                        block_terminator
                            .cleanup_rosters()
                            .flat_map(|(_, actions)| actions)
                            .filter_map(|action| action.invoked_machine()),
                    );
                }
            }
        }
        // Record the first caller ordinal that schedules each newly queued
        // callee so `TerminalImportPaths::call_path` walks a rooted tree.
        if let Some(index) = ordinal {
            pending_parents.resize(pending.len(), index);
        }
    }
    sort_and_dedup_unstable(&mut imports);
    if let Some(paths) = paths {
        if !paths.imports.is_sorted_by_key(|&(boundary, _)| boundary) {
            // Preserve the first-encountered ordinal for duplicate boundaries.
            paths.imports.sort_by_key(|&(boundary, _)| boundary);
        }
        paths.imports.dedup_by_key(|(boundary, _)| *boundary);
    }
    sort_and_dedup_unstable(&mut missing_providers);
    if !access_candidates.is_empty() && !program.catalogs.access.access_view_plans.is_empty() {
        let selected_calls: Vec<_> = installation
            .into_iter()
            .flat_map(|row| row.supplies.iter())
            .filter_map(|(&boundary, supply)| match supply {
                AdmittedBoundarySupply::CheckedProvider(machine) => Some((boundary, *machine)),
                AdmittedBoundarySupply::ComponentProvider { .. }
                | AdmittedBoundarySupply::DeferredComponent
                | AdmittedBoundarySupply::HostImport
                | AdmittedBoundarySupply::ExternalCompletion => None,
            })
            .collect();
        let graph = terminal_access_origin_graph(&program.catalogs, &selected_calls);
        if let Some(graph) = graph {
            let mut origins = AccessRamOriginAnalysis::new(&visited, &graph, entry)
                .with_private_entry_roots(
                    private_entry_ram
                        .iter()
                        .map(|recipe| recipe.input().clone()),
                );
            let mut internally_bound = Vec::new();
            let mut unresolved = Vec::new();
            for (machine, position, boundary, arguments) in access_candidates {
                let formations =
                    origins.boundary_formations(machine, position, boundary, &arguments);
                if formations.is_some() {
                    internally_bound.push(boundary);
                } else {
                    unresolved.push(boundary);
                }
            }
            sort_and_dedup_unstable(&mut internally_bound);
            sort_and_dedup_unstable(&mut unresolved);
            retain_excluding_sorted(&mut internally_bound, &unresolved);
            retain_excluding_sorted(&mut missing_providers, &internally_bound);
            retain_excluding_sorted(&mut imports, &internally_bound);
        }
    }
    if let Some((boundary, kind)) = external_completion {
        return Err(TerminalInterpretError::UnsupportedCapability(
            TerminalUnsupportedCapability::ExternalCompletionInvocation { boundary, kind },
        ));
    }
    if !storage_roots.is_empty() {
        sort_and_dedup_unstable(&mut storage_roots);
        let declarations = declarations.get_or_insert_with(build_declarations);
        scalar_applications.extend(
            terminal_semantics::inline_storage_extent_dependencies(storage_roots, declarations)
                .map_err(|reason| {
                    TerminalInterpretError::ScalarApplicationEvaluation(reason.into())
                })?,
        );
    }
    sort_and_dedup_unstable(&mut scalar_applications);
    if installation.is_some_and(|supplies| supplies.require_all_exit_sites) {
        // Use the installed resolution for every retained site. A checked
        // provider is not an external exit. Its body is already in the module.
        let module = program.catalogs.as_ref().as_ref();
        if module
            .interfaces
            .boundary_machines
            .iter()
            .any(|declaration| matches!(declaration.completion, BoundaryCompletion::External(_)))
        {
            for machine_slot in 0..module.machines.len() {
                let Some(body) = crate::embedding::program::body_view::machine_body_in_module(
                    module,
                    machine_slot,
                ) else {
                    continue;
                };
                for block_index in 0..body.block_count() {
                    if body.terminator_tag_at(block_index)
                        == Some(terminal_psi::machines::body_slab::TermTag::ExternalCompletion)
                        && let Some(terminator) = body.terminator_at(block_index)
                        && let Terminator::ExternalCompletion { boundary, kind, .. } =
                            terminator.as_ref()
                    {
                        resolve_completion(*boundary, *kind)?;
                    }
                }
            }
        }
    }
    sort_and_dedup_unstable(&mut external_demands);
    let catalog = &program.catalogs.scalars.scalar_applications;
    let mut scalar_entry_conditions = Vec::new();
    if !catalog.conditions.is_empty() {
        for (position, declaration) in catalog.declarations().iter().enumerate() {
            let terminal_psi::ScalarApplication::Evaluate { entry, .. } = declaration else {
                continue;
            };
            let terminal_psi::TargetMachineCallable::Machine(machine) = entry else {
                continue;
            };
            if !visited.contains(*machine) {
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
    }
    if installation_bound_call && missing_providers.is_empty() {
        let calls = installation
            .into_iter()
            .flat_map(|installation| &installation.supplies)
            .filter_map(|(&boundary, supply)| match supply {
                AdmittedBoundarySupply::CheckedProvider(machine) => Some((boundary, *machine)),
                AdmittedBoundarySupply::ComponentProvider { .. }
                | AdmittedBoundarySupply::DeferredComponent
                | AdmittedBoundarySupply::HostImport
                | AdmittedBoundarySupply::ExternalCompletion => None,
            });
        match analyses {
            CheckAnalyses::Borrowed(Ok(analyses)) => {
                analyses
                    .calls()
                    .with_boundary_calls(calls)
                    .and_then(|graph| graph.validate_installed_service_reach(entry))
                    .map_err(|reason| {
                        TerminalInterpretError::InstallationServiceReach(reason.into())
                    })?;
            }
            CheckAnalyses::Borrowed(Err(error)) => return Err(error.clone()),
            CheckAnalyses::Program => {
                let owned = module_analyses(program.catalogs.as_ref().as_ref())?;
                owned
                    .calls()
                    .with_boundary_calls(calls)
                    .and_then(|graph| graph.validate_installed_service_reach(entry))
                    .map_err(|reason| {
                        TerminalInterpretError::InstallationServiceReach(reason.into())
                    })?;
            }
        }
    }
    Ok(TerminalExecutionRequirements {
        imports,
        missing_providers,
        external_completions: external_demands,
        scalar_applications,
        scalar_entry_conditions,
    })
}

fn first_block_position(
    block_positions: &[(semantic_vocabulary::BlockId, usize)],
    block_id: semantic_vocabulary::BlockId,
) -> usize {
    let Some(&(first, _)) = block_positions.first() else {
        return 0;
    };
    if block_id <= first {
        return 0;
    }
    let last_index = block_positions.len() - 1;
    let last = block_positions[last_index].0;
    if block_id > last {
        return block_positions.len();
    }
    if block_id == last {
        let mut start = last_index;
        while start > 0 && block_positions[start - 1].0 == block_id {
            start -= 1;
        }
        return start;
    }
    if last_index <= 1 {
        return 1;
    }
    1 + block_positions[1..last_index].partition_point(|(id, _)| *id < block_id)
}

#[cfg(test)]
mod tests;
