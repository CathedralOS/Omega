// Derives per-instruction `InstructionMachineEffects` and classifies transparent encoding alternatives.

use crate::SelectedProgramView;
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile, target_register_environment_identity,
};
pub use selected_instructions::instructions::machine_semantic_kind;
use selected_instructions::{
    MachineAlternative, MachineEffectDeclaration, MachineEncodedControlEffect,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    PreparedMachineEffectCatalog, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    SelectedInstructionPlan,
};

use crate::MachineEffectError;
use selected_instructions::{
    BlockMachineEffects, FunctionMachineEffects, InstructionMachineEffects,
    PreAllocationMachineEffectPlan,
};

/// Derives one function's machine effects at a time, so a consumer can use a
/// function's rows and release them before the next function's are built.
pub struct MachineEffectDerivation<'a> {
    source: &'a SelectedInstructionPlan,
    physical: &'a ValidatedPhysicalRegisterModel,
    constraints: &'a PreparedRegisterConstraintCatalog,
    catalog: &'a PreparedMachineEffectCatalog,
    roots: PreAllocationMachineEffectPlan, // Identities every derived function shares; holds no functions.
}

impl<'a> MachineEffectDerivation<'a> {
    pub fn new<S: SelectedProgramView>(
        selected: &'a S,
        register_environment: TargetRegisterEnvironmentIdentity,
        physical: &'a ValidatedPhysicalRegisterModel,
        constraints: &'a PreparedRegisterConstraintCatalog,
        reservations: &ValidatedRegisterReservationProfile,
        selected_keys: &TargetRegisterEnvironmentConstraintKeys,
        catalog: &'a PreparedMachineEffectCatalog,
    ) -> Result<Self, MachineEffectError> {
        let source = selected.selected_plan();
        if source.work_schedule != selected.work_schedule_identity() {
            return Err(MachineEffectError::SelectedRootMismatch);
        }
        if target_register_environment_identity(
            source.target,
            physical,
            constraints,
            reservations,
            selected_keys,
        ) != register_environment
        {
            return Err(MachineEffectError::RegisterEnvironmentMismatch);
        }
        validate_catalog_roots(source.target, constraints, selected_keys, catalog)?;
        Ok(Self {
            source,
            physical,
            constraints,
            catalog,
            roots: PreAllocationMachineEffectPlan {
                selected: selected.shared_selected_plan(),
                optimization_unit: selected.optimization_unit_identity(),
                work_schedule: selected.work_schedule_identity(),
                target: source.target,
                register_environment,
                register_constraints: constraints.identity(),
                machine_effect_catalog: catalog.identity(),
                functions: Vec::new(),
            },
        })
    }

    /// The identities these effects are derived from, without any rows.
    pub fn into_roots(self) -> PreAllocationMachineEffectPlan {
        self.roots
    }

    /// Prepare per-function call indices so a consumer can validate and stream
    /// instruction alternatives without materializing `FunctionMachineEffects`.
    pub fn prepare_function(
        &self,
        function_index: usize,
    ) -> Result<PreparedFunctionEffects<'_, 'a>, MachineEffectError> {
        let function = &self.source.functions[function_index];
        let calls = SortedCalls::build(&function.calls)?;
        let foreign_calls = ForeignCallIndex::build(&function.normalized_foreign_calls);
        Ok(PreparedFunctionEffects {
            function,
            calls,
            foreign_calls,
            physical: self.physical,
            constraints: self.constraints,
            catalog: self.catalog,
            _lifetime: std::marker::PhantomData,
        })
    }

    /// Check every instruction of one function against its constraint and
    /// declaration, and return its effects in roster order.
    pub fn function(
        &self,
        function_index: usize,
    ) -> Result<FunctionMachineEffects, MachineEffectError> {
        let prepared = self.prepare_function(function_index)?;
        let function = prepared.function;
        let mut blocks = Vec::with_capacity(function.blocks.len());
        for block in &function.blocks {
            let mut instructions = Vec::with_capacity(block.instructions.len() + 1);
            for instruction in &block.instructions {
                instructions.push(prepared.compute_instruction(instruction)?);
            }
            let terminator = selected_instructions::terminator_instruction(&block.terminator);
            instructions.push(prepared.compute_instruction(terminator)?);
            blocks.push(BlockMachineEffects {
                block: block.id,
                instructions,
            });
        }
        Ok(FunctionMachineEffects {
            machine: function.machine,
            blocks,
        })
    }

    fn all_functions(&self) -> Result<Vec<FunctionMachineEffects>, MachineEffectError> {
        let source = self.source;
        (0..source.functions.len())
            .map(|function_index| self.function(function_index))
            .collect()
    }

    pub(super) fn into_plan(self) -> Result<PreAllocationMachineEffectPlan, MachineEffectError> {
        let functions = self.all_functions()?;
        Ok(PreAllocationMachineEffectPlan {
            functions,
            ..self.roots
        })
    }
}

/// Validate once that `catalog` matches `environment`'s target, register
/// constraint catalog, and selected constraint keys for single-function streaming.
pub fn validate_catalog_for_environment(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    catalog: &PreparedMachineEffectCatalog,
) -> Result<(), MachineEffectError> {
    if target_register_environment_identity(
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.selected_keys_ref().rows,
    ) != environment.identity()
    {
        return Err(MachineEffectError::RegisterEnvironmentMismatch);
    }
    validate_catalog_roots(
        environment.target(),
        environment.constraints(),
        &environment.selected_keys_ref().rows,
        catalog,
    )
}

/// Prepare per-function machine-effect validation indices directly from a single
/// `SelectedFunction` without constructing a whole-program `SelectedInstructionPlan`.
/// Callers must validate `catalog` against `environment` once via
/// [`validate_catalog_for_environment`] before streaming functions.
pub fn prepare_function_effects<'a>(
    function: &'a SelectedFunction,
    environment: &'a register_environment::ValidatedTargetRegisterEnvironment,
    catalog: &'a PreparedMachineEffectCatalog,
) -> Result<PreparedFunctionEffects<'a, 'a>, MachineEffectError> {
    let calls = SortedCalls::build(&function.calls)?;
    let foreign_calls = ForeignCallIndex::build(&function.normalized_foreign_calls);
    Ok(PreparedFunctionEffects {
        function,
        calls,
        foreign_calls,
        physical: environment.physical(),
        constraints: environment.constraints(),
        catalog,
        _lifetime: std::marker::PhantomData,
    })
}

/// Reusable per-function validation context for streaming machine-effect alternatives
/// without allocating `BlockMachineEffects` or `InstructionMachineEffects`.
pub struct PreparedFunctionEffects<'derivation, 'plan> {
    function: &'plan SelectedFunction,
    calls: SortedCalls<'plan>,
    foreign_calls: ForeignCallIndex<'plan>,
    physical: &'plan ValidatedPhysicalRegisterModel,
    constraints: &'plan PreparedRegisterConstraintCatalog,
    catalog: &'plan PreparedMachineEffectCatalog,
    _lifetime: std::marker::PhantomData<&'derivation ()>,
}

impl<'derivation, 'plan> PreparedFunctionEffects<'derivation, 'plan> {
    /// Validate one instruction against its register constraint and effect
    /// declaration, passing its borrowed encoding alternatives to `consume`.
    #[inline]
    pub fn for_instruction<T>(
        &self,
        instruction: &SelectedInstruction,
        consume: impl FnOnce(&std::sync::Arc<[std::sync::Arc<MachineAlternative>]>) -> T,
    ) -> Result<T, MachineEffectError> {
        if instruction.kind.call_target().is_none()
            && !matches!(
                instruction.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            )
        {
            if matches!(instruction.kind, SelectedInstructionKind::Store { byte_size, .. } if !matches!(byte_size, 1 | 2 | 4 | 8))
            {
                return Err(MachineEffectError::ConstraintEffectMismatch {
                    instruction: instruction.id,
                });
            }
            if !instruction.provenance.work_settles_only_claimed_sites() {
                return Err(MachineEffectError::WorkProvenanceMismatch {
                    instruction: instruction.id,
                });
            }
            let (constraint, units) = self
                .constraints
                .constraint_with_units(instruction.constraint)
                .ok_or(MachineEffectError::ConstraintEffectMismatch {
                    instruction: instruction.id,
                })?;
            check_operands(self.function, &instruction.operands, &constraint.operands).map_err(
                |detail| MachineEffectError::ConstraintOperandMismatch {
                    machine: self.function.machine,
                    instruction: instruction.id,
                    semantic: machine_semantic_kind(instruction.kind),
                    constraint: instruction.constraint,
                    detail: std::sync::Arc::from(detail),
                },
            )?;
            if instruction.implicit_uses != units.implicit_uses
                || instruction.implicit_defs != units.implicit_defs
                || instruction.clobbers != units.clobbers
            {
                return Err(MachineEffectError::ConstraintEffectMismatch {
                    instruction: instruction.id,
                });
            }
            let declaration = exact_declaration(self.function.machine, instruction, self.catalog)?;
            return Ok(consume(&declaration.alternatives));
        }
        let declaration = self.validate_instruction(instruction)?;
        Ok(consume(&declaration.alternatives))
    }

    fn compute_instruction(
        &self,
        instruction: &SelectedInstruction,
    ) -> Result<InstructionMachineEffects, MachineEffectError> {
        let declaration = self.validate_instruction(instruction)?;
        Ok(InstructionMachineEffects {
            instruction: instruction.id,
            kind: instruction.kind,
            constraint: instruction.constraint,
            unit_uses: instruction.implicit_uses,
            unit_defs: instruction.implicit_defs,
            unit_clobbers: instruction.clobbers,
            memory: declaration.memory,
            trap: declaration.trap,
            barrier: declaration.barrier,
            call: declaration.call,
            cleanup: declaration.cleanup,
            provenance: instruction.provenance.clone(),
            alternatives: std::sync::Arc::clone(&declaration.alternatives),
        })
    }

    #[inline]
    fn validate_instruction(
        &self,
        instruction: &SelectedInstruction,
    ) -> Result<std::borrow::Cow<'plan, MachineEffectDeclaration>, MachineEffectError> {
        if matches!(instruction.kind, SelectedInstructionKind::Store { byte_size, .. } if !matches!(byte_size, 1 | 2 | 4 | 8))
        {
            return Err(MachineEffectError::ConstraintEffectMismatch {
                instruction: instruction.id,
            });
        }
        if !instruction.provenance.work_settles_only_claimed_sites() {
            return Err(MachineEffectError::WorkProvenanceMismatch {
                instruction: instruction.id,
            });
        }
        let record = instruction
            .kind
            .call_target()
            .and_then(|_| self.calls.find(instruction.id));
        if record.is_some_and(|call_record| {
            Some(selected_instructions::SelectedCallTarget::from_native(
                call_record.call.target,
            )) != instruction.kind.call_target()
        }) {
            return Err(MachineEffectError::ConstraintEffectMismatch {
                instruction: instruction.id,
            });
        }
        let foreign_record = self.foreign_calls.resolve(self.function, instruction);
        let constraint = super::foreign_call::constraint(
            self.function,
            instruction,
            record,
            foreign_record,
            self.physical,
            self.constraints,
        )?;
        check_operands(self.function, &instruction.operands, &constraint.operands).map_err(
            |detail| MachineEffectError::ConstraintOperandMismatch {
                machine: self.function.machine,
                instruction: instruction.id,
                semantic: machine_semantic_kind(instruction.kind),
                constraint: instruction.constraint,
                detail: std::sync::Arc::from(detail),
            },
        )?;
        if instruction.implicit_uses != constraint.implicit_uses
            || instruction.implicit_defs != constraint.implicit_defs
            || instruction.clobbers != constraint.clobbers
        {
            return Err(MachineEffectError::ConstraintEffectMismatch {
                instruction: instruction.id,
            });
        }
        super::foreign_call::declaration(
            instruction,
            record,
            foreign_record,
            self.physical,
            &constraint,
            exact_declaration(self.function.machine, instruction, self.catalog)?,
        )
    }
}

fn validate_catalog_roots(
    target: target::NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
    selected_keys: &TargetRegisterEnvironmentConstraintKeys,
    catalog: &PreparedMachineEffectCatalog,
) -> Result<(), MachineEffectError> {
    if catalog.catalog().target != target {
        return Err(MachineEffectError::CatalogTargetMismatch);
    }
    if catalog.catalog().register_constraints != constraints.identity() {
        return Err(MachineEffectError::CatalogConstraintMismatch);
    }
    if !catalog.matches_constraint_keys(selected_keys) {
        return Err(MachineEffectError::CatalogSelectedKeysMismatch);
    }
    Ok(())
}

#[inline]
fn check_operands(
    function: &SelectedFunction,
    operands: &[selected_instructions::SelectedOperand],
    required: &[register_model::RegisterOperandConstraint],
) -> Result<(), String> {
    if operands.len() != required.len() {
        return Err(format!(
            "operand count is {}, expected {}",
            operands.len(),
            required.len()
        ));
    }
    let virtual_registers = function.virtual_registers.as_slice();
    for (operand, expected) in operands.iter().zip(required) {
        let register_id = operand.virtual_register;
        if operand.operand == expected.operand
            && operand.access == expected.access
            && operand.class == expected.class
            && operand.fixed_view == expected.fixed_view
            && operand.tied_to == expected.tied_to
            && operand.early_clobber == expected.early_clobber
            && let Some(register) = virtual_registers.get(register_id.0 as usize)
            && register.id.0 == register_id.0
            && register.class == expected.class
        {
            continue;
        }
        return check_operands_mismatch(virtual_registers, operand, expected);
    }
    Ok(())
}

#[cold]
fn check_operands_mismatch(
    virtual_registers: &[selected_instructions::VirtualRegister],
    operand: &selected_instructions::SelectedOperand,
    expected: &register_model::RegisterOperandConstraint,
) -> Result<(), String> {
    let number = expected.operand;
    let register_id = operand.virtual_register;
    let register = virtual_registers
        .get(register_id.0 as usize)
        .ok_or_else(|| {
            format!(
                "operand {number} refers to missing virtual register {}",
                register_id.0
            )
        })?;
    check_operand_field(number, "number", number, operand.operand)?;
    check_operand_field(number, "access", expected.access, operand.access)?;
    check_operand_field(number, "register class", expected.class, operand.class)?;
    check_operand_field(
        number,
        "fixed register view",
        expected.fixed_view,
        operand.fixed_view,
    )?;
    check_operand_field(number, "tied operand", expected.tied_to, operand.tied_to)?;
    check_operand_field(
        number,
        "early clobber",
        expected.early_clobber,
        operand.early_clobber,
    )?;
    check_operand_field(number, "virtual register ID", register_id.0, register.id.0)?;
    check_operand_field(
        number,
        "declared register class",
        expected.class,
        register.class,
    )?;
    Ok(())
}

fn check_operand_field<T: Eq + std::fmt::Debug>(
    number: u16,
    field: &str,
    expected: T,
    actual: T,
) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!(
            "operand {number} {field}: expected {expected:?}, found {actual:?}"
        ))
    }
}

// Borrows `function.calls` directly when already sorted by instruction ID so
// ordinary well-ordered functions pay zero allocation; sorts pointers only on
// out-of-order inputs and rejects duplicate call contracts up front.
enum SortedCalls<'a> {
    Borrowed(&'a [selected_instructions::SelectedCallContract]),
    Sorted(Vec<&'a selected_instructions::SelectedCallContract>),
}

impl<'a> SortedCalls<'a> {
    fn build(
        calls: &'a [selected_instructions::SelectedCallContract],
    ) -> Result<Self, MachineEffectError> {
        if calls.is_sorted_by_key(|call| call.instruction) {
            if let Some(duplicate) = calls
                .windows(2)
                .find(|pair| pair[0].instruction == pair[1].instruction)
            {
                return Err(MachineEffectError::ConstraintEffectMismatch {
                    instruction: duplicate[0].instruction,
                });
            }
            Ok(Self::Borrowed(calls))
        } else {
            let mut sorted: Vec<_> = calls.iter().collect();
            sorted.sort_unstable_by_key(|call| call.instruction);
            if let Some(duplicate) = sorted
                .windows(2)
                .find(|pair| pair[0].instruction == pair[1].instruction)
            {
                return Err(MachineEffectError::ConstraintEffectMismatch {
                    instruction: duplicate[0].instruction,
                });
            }
            Ok(Self::Sorted(sorted))
        }
    }

    fn find(
        &self,
        instruction: selected_instructions::SelectedInstructionId,
    ) -> Option<&'a selected_instructions::SelectedCallContract> {
        match self {
            Self::Borrowed(calls) => calls
                .binary_search_by_key(&instruction, |call| call.instruction)
                .ok()
                .map(|call_index| &calls[call_index]),
            Self::Sorted(calls) => calls
                .binary_search_by_key(&instruction, |call| call.instruction)
                .ok()
                .map(|call_index| calls[call_index]),
        }
    }
}

// Same zero-allocation sorted-slice fast path for normalized foreign calls,
// checking both the instruction's ordinal index and neighbor uniqueness so a
// forged duplicate instruction ID cannot slip past ordinal lookup.
enum ForeignCallIndex<'a> {
    Borrowed(&'a [selected_instructions::SelectedNormalizedForeignCall]),
    SortedIds(Vec<selected_instructions::SelectedInstructionId>),
}

impl<'a> ForeignCallIndex<'a> {
    fn build(calls: &'a [selected_instructions::SelectedNormalizedForeignCall]) -> Self {
        if calls.is_sorted_by_key(|call| call.instruction) {
            Self::Borrowed(calls)
        } else {
            let mut ids: Vec<_> = calls.iter().map(|call| call.instruction).collect();
            ids.sort_unstable();
            Self::SortedIds(ids)
        }
    }

    fn resolve(
        &self,
        function: &'a SelectedFunction,
        instruction: &SelectedInstruction,
    ) -> Option<&'a selected_instructions::SelectedNormalizedForeignCall> {
        let SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } = instruction.kind
        else {
            return None;
        };
        let record = function
            .normalized_foreign_calls
            .get(usize::try_from(ordinal).ok()?)?;
        if record.instruction != instruction.id || record.call.boundary != boundary {
            return None;
        }
        let is_unique = match self {
            Self::Borrowed(calls) => calls
                .binary_search_by_key(&instruction.id, |call| call.instruction)
                .ok()
                .is_some_and(|call_position| {
                    (call_position == 0 || calls[call_position - 1].instruction != instruction.id)
                        && (call_position + 1 == calls.len()
                            || calls[call_position + 1].instruction != instruction.id)
                }),
            Self::SortedIds(ids) => {
                ids.binary_search(&instruction.id)
                    .ok()
                    .is_some_and(|id_position| {
                        (id_position == 0 || ids[id_position - 1] != instruction.id)
                            && (id_position + 1 == ids.len()
                                || ids[id_position + 1] != instruction.id)
                    })
            }
        };
        is_unique.then_some(record)
    }
}

fn exact_declaration<'a>(
    machine: semantic_vocabulary::MachineId,
    instruction: &SelectedInstruction,
    catalog: &'a PreparedMachineEffectCatalog,
) -> Result<&'a MachineEffectDeclaration, MachineEffectError> {
    let semantic = machine_semantic_kind(instruction.kind);
    match catalog.find_declaration(semantic, instruction.constraint) {
        Some(Some(declaration)) => Ok(declaration),
        Some(None) => Err(MachineEffectError::AmbiguousDeclaration {
            instruction: instruction.id,
        }),
        None => Err(MachineEffectError::MissingDeclaration {
            machine,
            instruction: instruction.id,
            semantic,
            constraint: instruction.constraint,
        }),
    }
}

pub fn machine_alternative_is_transparent(alternative: &MachineAlternative) -> bool {
    let encoded = &alternative.encoded;
    encoded.memory == MachineEncodedMemoryEffect::NoneV1
        && encoded.stack == MachineEncodedStackEffect::UnchangedV1
        && encoded.trap == MachineEncodedTrapBehavior::NeverV1
        && encoded.control == MachineEncodedControlEffect::FallThroughV1
        && encoded.implicit_unit_uses.is_empty()
        && encoded.implicit_unit_defs.is_empty()
        && encoded.implicit_unit_clobbers.is_empty()
}
