// Support submodule for `entry-planning`: collects private function references,
// deduplicates dynamic import locators, and selects per-target import stub recipes and resource contracts.
use physical_recipes::imports as recipes;
use recipes::ImportInstructions;
pub use recipes::ImportRecipe;
use target::{Architecture, NativeTarget, NormalizedImportLocator, ObjectFormat};
pub type PhysicalImportProgram = recipes::PhysicalImportProgram<crate::PhysicalRecipeOrigin>;
pub type PlannedFunctionBody = physical_recipes::frame_protocol::PlannedFunctionBody<
    frame_planning::FrameRecipeOrigin,
    crate::PhysicalRecipeOrigin,
>;

pub struct PreparedFunctionBody {
    program: PlannedFunctionBody, // Framed body paired with its deduplicated private refs and import plan.
    facts: physical_program::EmissionFacts, // Semantic + physical emission facts scoped to this body.
    installations: std::sync::Arc<installation_admission::PlannedInstallationResources>, // Shared installation resource plan retained for downstream entry binding.
}

impl PreparedFunctionBody {
    pub fn program(&self) -> &PlannedFunctionBody {
        &self.program
    }
    pub fn facts(&self) -> &physical_program::EmissionFacts {
        &self.facts
    }
    pub fn installations(
        &self,
    ) -> &std::sync::Arc<installation_admission::PlannedInstallationResources> {
        &self.installations
    }
    pub fn into_parts(
        self,
    ) -> (
        PlannedFunctionBody,
        physical_program::EmissionFacts,
        std::sync::Arc<installation_admission::PlannedInstallationResources>,
    ) {
        (self.program, self.facts, self.installations)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BodyPreparationError {
    Imports(&'static str),
}

/// Plan the private references, import recipes, and emission facts for one
/// framed native body before cross-body handler measurement.
pub fn plan_function_body(
    body: frame_planning::FramedNativeBody,
) -> Result<PreparedFunctionBody, BodyPreparationError> {
    let (frame, facts) = body.into_frame_parts();
    use selected_instructions::{SelectedImageAddressReference, SelectedInstructionKind};

    let mut private_references = Vec::new();
    let mut import_locators = Vec::new();
    let mut instruction_ids = Vec::new();
    let mut cpu_probe = None;
    for function in &frame.instructions.functions {
        let has_foreign_calls = !function.normalized_foreign_calls.is_empty();
        if has_foreign_calls {
            instruction_ids.clear();
        }
        for instruction in function.instructions_and_terminators() {
            if cpu_probe.is_none()
                && matches!(
                    instruction.kind,
                    SelectedInstructionKind::RegisterAccess {
                        operation: selected_instructions::RegisterOperation::CpuFeatureProbe(
                            target::CpuFeature::Aarch64(_)
                        )
                    }
                )
            {
                cpu_probe = Some(
                    recipes::cpu_probe(frame.instructions.target)
                        .map_err(BodyPreparationError::Imports)?,
                );
            }
            if let SelectedInstructionKind::ImageAddress {
                reference: SelectedImageAddressReference::PrivateFunction { identity },
            } = instruction.kind
            {
                private_references.push(identity);
            }
            if has_foreign_calls {
                instruction_ids.push(instruction.id);
            }
        }
        if !has_foreign_calls {
            continue;
        }
        if !instruction_ids.is_sorted() {
            instruction_ids.sort_unstable();
        }
        for call in &function.normalized_foreign_calls {
            private_references.extend(
                call.call
                    .callbacks
                    .iter()
                    .map(|callback| callback.callback_function),
            );
            if instruction_ids.binary_search(&call.instruction).is_ok()
                && let Some(locator) = call.call.binding.import_locator()
            {
                import_locators.push(locator);
            }
        }
    }
    if !private_references.is_sorted_by_key(|identity| identity.to_bytes()) {
        private_references.sort_unstable_by_key(|identity| identity.to_bytes());
    }
    private_references.dedup();
    if private_references
        .iter()
        .any(|identity| !identity.is_valid() || identity.caller() != frame.instructions.psi)
    {
        return Err(BodyPreparationError::Imports(
            "private function reference escaped its exact physical program namespace",
        ));
    }
    let windows_internet = plan_windows_internet_companion(&import_locators);
    let imports = plan_import_program(
        frame.instructions.target,
        import_locators
            .into_iter()
            .map(|locator| locator.to_owned())
            .chain(cpu_probe.map(Into::into)),
    )
    .map_err(BodyPreparationError::Imports)?;
    let (semantic, installations) = std::sync::Arc::unwrap_or_clone(facts)
        .into_framed_body_facts(&private_references)
        .map_err(BodyPreparationError::Imports)?;
    let physical = frame_planning::PhysicalEmissionFactsCapture {
        frame: &frame,
        installations: &installations,
        semantic: &semantic.program,
    }
    .capture()
    .map_err(BodyPreparationError::Imports)?;
    Ok(PreparedFunctionBody {
        program: PlannedFunctionBody {
            frame,
            private_references,
            imports,
            windows_internet,
        },
        facts: physical_program::EmissionFacts { semantic, physical },
        installations,
    })
}

pub(crate) fn open_carried_body_facts(
    body_facts: std::sync::Arc<physical_program::NativeBodyFacts>,
    private_references: &[function_identity::MachineFunctionIdentity],
) -> Result<
    (
        target_vocabulary::publication::SemanticEmissionFacts,
        std::sync::Arc<installation_admission::PlannedInstallationResources>,
    ),
    &'static str,
> {
    std::sync::Arc::unwrap_or_clone(body_facts).into_framed_body_facts(private_references)
}

const fn select_nonempty_import_recipe(
    object_format: ObjectFormat,
    architecture: Architecture,
) -> Result<ImportRecipe, &'static str> {
    match (object_format, architecture) {
        (ObjectFormat::Coff | ObjectFormat::MachO, Architecture::X86_64) => {
            Ok(ImportRecipe::X86Indirect)
        }
        // Mach-O and PE both branch through a loader-filled pointer slot.
        (ObjectFormat::Coff | ObjectFormat::MachO, Architecture::Aarch64) => {
            Ok(ImportRecipe::Aarch64Indirect)
        }
        (ObjectFormat::Elf, Architecture::X86_64) => Ok(ImportRecipe::X86Elf),
        (ObjectFormat::Elf, Architecture::Aarch64) => Ok(ImportRecipe::Aarch64Elf),
        (_, Architecture::Riscv64) => Err("RISC-V static images do not support dynamic imports"),
        (ObjectFormat::AlphaTape, _) | (_, Architecture::Alpha) => {
            Err("Alpha tapes do not use native import recipes")
        }
        (ObjectFormat::WasmModule | ObjectFormat::WasmComponent, _)
        | (_, Architecture::Wasm32 | Architecture::Wasm64) => {
            Err("WebAssembly target imports do not use native import recipes")
        }
    }
}

pub fn plan_import_program(
    target: NativeTarget,
    imports: impl IntoIterator<Item = NormalizedImportLocator>,
) -> Result<PhysicalImportProgram, &'static str> {
    // Most bodies have <= 8 imports, where linear scanning beats hashing and avoids
    // computing identity digests; switch to an open-addressed table once we pass 8.
    const LINEAR_THRESHOLD: usize = 8;
    const EMPTY_SLOT: u32 = u32::MAX;

    #[inline]
    fn digest_hash(digest: target::ImportLocatorIdentityDigest) -> usize {
        let bytes = digest.as_bytes();
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]) as usize
    }

    let nonempty_recipe = select_nonempty_import_recipe(target.object_format, target.architecture);
    let mut retained = Vec::<NormalizedImportLocator>::new();
    let recipe = match nonempty_recipe {
        Err(recipe_error) => {
            let mut saw_import = false;
            for import in imports {
                if import.target().native_target() != target {
                    return Err("physical import locator belongs to another target");
                }
                saw_import = true;
            }
            if saw_import {
                return Err(recipe_error);
            }
            ImportRecipe::Empty
        }
        Ok(nonempty_recipe) => {
            let mut retained_digests = Vec::<target::ImportLocatorIdentityDigest>::new();
            let mut buckets = Vec::<u32>::new();

            for import in imports {
                if import.target().native_target() != target {
                    return Err("physical import locator belongs to another target");
                }
                if buckets.is_empty() {
                    if retained.iter().any(|existing| existing == &import) {
                        continue;
                    }
                    retained.push(import);
                    if retained.len() > LINEAR_THRESHOLD {
                        retained_digests.reserve(retained.len());
                        for existing in &retained {
                            retained_digests.push(existing.identity_digest());
                        }
                        let cap = 32usize;
                        buckets.resize(cap, EMPTY_SLOT);
                        let mask = cap - 1;
                        for (index, &digest) in retained_digests.iter().enumerate() {
                            let mut slot = digest_hash(digest) & mask;
                            while buckets[slot] != EMPTY_SLOT {
                                slot = (slot + 1) & mask;
                            }
                            buckets[slot] = index as u32;
                        }
                    }
                    continue;
                }

                let digest = import.identity_digest();
                let mask = buckets.len() - 1;
                let mut slot = digest_hash(digest) & mask;
                loop {
                    let candidate = buckets[slot];
                    if candidate == EMPTY_SLOT {
                        let retained_index = retained.len();
                        retained.push(import);
                        retained_digests.push(digest);
                        // Grow at > 70% load (`retained * 10 > buckets * 7` avoids integer division).
                        if retained.len() * 10 > buckets.len() * 7 {
                            let new_cap = buckets.len() * 2;
                            let mut new_buckets = vec![EMPTY_SLOT; new_cap];
                            let new_mask = new_cap - 1;
                            for (index, &existing_digest) in retained_digests.iter().enumerate() {
                                let mut new_slot = digest_hash(existing_digest) & new_mask;
                                while new_buckets[new_slot] != EMPTY_SLOT {
                                    new_slot = (new_slot + 1) & new_mask;
                                }
                                new_buckets[new_slot] = index as u32;
                            }
                            buckets = new_buckets;
                        } else {
                            buckets[slot] = retained_index as u32;
                        }
                        break;
                    }
                    let bucket_index = candidate as usize;
                    if retained_digests[bucket_index] == digest && retained[bucket_index] == import
                    {
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
            }
            if retained.is_empty() {
                ImportRecipe::Empty
            } else {
                nonempty_recipe
            }
        }
    };
    let (entry_resources, resolver_resources) = resources(recipe);
    Ok(PhysicalImportProgram::from_planner(
        crate::PhysicalRecipeOrigin(()),
        ImportInstructions {
            target,
            imports: retained,
            recipe,
            entry_resources,
            resolver_resources,
        },
    ))
}

fn resources(
    recipe: ImportRecipe,
) -> (
    machine_code::import_code::ImportBodyResources,
    Option<machine_code::import_code::ImportBodyResources>,
) {
    use calling_conventions::{
        MachineRegister as R, MachineState as S, MachineStateSet, RegisterSet, StateEffectsEvidence,
    };
    let record = |reads: &[R], writes: &[R], stack: u64| {
        let state = MachineStateSet::new([S::InstructionPointer]);
        let state = if stack == 0 {
            state
        } else {
            state.union(MachineStateSet::new([S::StackPointer]))
        };
        machine_code::import_code::ImportBodyResources {
            effects: StateEffectsEvidence::new(
                RegisterSet::new(reads.iter().copied()),
                RegisterSet::new(writes.iter().copied()),
                state,
                state,
            ),
            local_stack_bytes: stack,
        }
    };
    match recipe {
        ImportRecipe::X86Elf => (
            record(&[R::X86Rsp], &[R::X86Rsp], 8),
            Some(record(&[R::X86Rsp], &[R::X86Rsp], 8)),
        ),
        ImportRecipe::Aarch64Elf => (
            record(
                &[R::Aarch64X(16), R::Aarch64X(17)],
                &[R::Aarch64X(16), R::Aarch64X(17)],
                0,
            ),
            Some(record(
                &[R::Aarch64X(16), R::Aarch64X(17), R::Aarch64X(30)],
                &[R::Aarch64X(16), R::Aarch64X(17)],
                16,
            )),
        ),
        ImportRecipe::Aarch64Indirect => (record(&[R::Aarch64X(16)], &[R::Aarch64X(16)], 0), None),
        ImportRecipe::Empty | ImportRecipe::X86Indirect => (record(&[], &[], 0), None),
    }
}

pub(crate) fn plan_windows_internet_companion(
    imports: &[target::NormalizedImportLocatorRef<'_>],
) -> Option<crate::windows_internet::WindowsInternetProgram> {
    runtime_abi::needs_windows_internet_companion(imports.iter().copied())
        .then(crate::windows_internet::plan_windows_internet_provider)
}

#[cfg(test)]
#[path = "../../../../../tests/fixtures/windows-internet-provider/import_rosters.rs"]
mod windows_import_rosters;

#[test]
fn plans_windows_companion_only_for_imports_it_can_supply() {
    windows_import_rosters::check(|label, imports, expected| {
        assert_eq!(
            plan_windows_internet_companion(imports).is_some(),
            expected,
            "{label}"
        );
    });
}

#[test]
fn riscv64_and_alpha_allow_empty_imports_and_refuse_dynamic_recipes() {
    assert_eq!(
        select_nonempty_import_recipe(ObjectFormat::Elf, Architecture::X86_64),
        Ok(ImportRecipe::X86Elf)
    );
    assert_eq!(
        select_nonempty_import_recipe(ObjectFormat::Elf, Architecture::Aarch64),
        Ok(ImportRecipe::Aarch64Elf)
    );
    assert!(select_nonempty_import_recipe(ObjectFormat::Elf, Architecture::Riscv64).is_err());
    assert!(select_nonempty_import_recipe(ObjectFormat::AlphaTape, Architecture::Alpha).is_err());
    let empty_rv = plan_import_program(NativeTarget::linux_riscv64(), []).unwrap();
    assert_eq!(empty_rv.recipe(), ImportRecipe::Empty);
    assert!(empty_rv.into_imports().is_empty());
}
