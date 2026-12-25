// Derives per-instruction `InstructionMachineEffects`, maps `SelectedInstructionKind` to `MachineSemanticKind`, and classifies transparent encoding alternatives.

use crate::SelectedProgramView;
use register_model::{
    PreparedRegisterConstraintCatalog, TargetRegisterEnvironmentConstraintKeys,
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile, target_register_environment_identity,
};
use selected_instructions::{
    MachineAlternative, MachineEffectDeclaration, MachineEncodedControlEffect,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineSemanticKind, PreparedMachineEffectCatalog, SelectedFunction, SelectedInstruction,
    SelectedInstructionKind, SelectedInstructionPlan,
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
    constraints_by_key: ConstraintLookupTable<'a>,
    declarations_by_key: DeclarationLookupTable<'a>,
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
            constraints_by_key: ConstraintLookupTable::build(&constraints.catalog().constraints),
            declarations_by_key: DeclarationLookupTable::build(&catalog.catalog().declarations),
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
            constraints_by_key: &self.constraints_by_key,
            declarations_by_key: &self.declarations_by_key,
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

/// Reusable per-function validation context for streaming machine-effect alternatives
/// without allocating `BlockMachineEffects` or `InstructionMachineEffects`.
pub struct PreparedFunctionEffects<'derivation, 'plan> {
    function: &'plan SelectedFunction,
    calls: SortedCalls<'plan>,
    foreign_calls: ForeignCallIndex<'plan>,
    physical: &'plan ValidatedPhysicalRegisterModel,
    constraints_by_key: &'derivation ConstraintLookupTable<'plan>,
    declarations_by_key: &'derivation DeclarationLookupTable<'plan>,
}

impl<'derivation, 'plan> PreparedFunctionEffects<'derivation, 'plan> {
    /// Validate one instruction against its register constraint and effect
    /// declaration, passing its borrowed encoding alternatives to `consume`.
    #[inline]
    pub fn for_instruction<T>(
        &self,
        instruction: &SelectedInstruction,
        consume: impl FnOnce(&[std::sync::Arc<MachineAlternative>]) -> T,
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
            let constraint = self.constraints_by_key.find(instruction.constraint).ok_or(
                MachineEffectError::ConstraintEffectMismatch {
                    instruction: instruction.id,
                },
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
            let declaration =
                exact_declaration(self.function.machine, instruction, self.declarations_by_key)?;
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
    ) -> Result<std::borrow::Cow<'derivation, MachineEffectDeclaration>, MachineEffectError> {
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
            self.constraints_by_key,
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
            exact_declaration(self.function.machine, instruction, self.declarations_by_key)?,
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
    let catalog_keys = &catalog.catalog().selected_keys;
    if catalog_keys.rows != *selected_keys
        || catalog_keys.invoke_no_normal != catalog_keys.ordinary_call_constraints()
    {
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
    let vregs = function.virtual_registers.as_slice();
    for (operand, expected) in operands.iter().zip(required) {
        let register_id = operand.virtual_register;
        if operand.operand == expected.operand
            && operand.access == expected.access
            && operand.class == expected.class
            && operand.fixed_view == expected.fixed_view
            && operand.tied_to == expected.tied_to
            && operand.early_clobber == expected.early_clobber
            && let Some(register) = vregs.get(register_id.0 as usize)
            && register.id.0 == register_id.0
            && register.class == expected.class
        {
            continue;
        }
        return check_operands_mismatch(vregs, operand, expected);
    }
    Ok(())
}

#[cold]
fn check_operands_mismatch(
    vregs: &[selected_instructions::VirtualRegister],
    operand: &selected_instructions::SelectedOperand,
    expected: &register_model::RegisterOperandConstraint,
) -> Result<(), String> {
    let number = expected.operand;
    let register_id = operand.virtual_register;
    let register = vregs.get(register_id.0 as usize).ok_or_else(|| {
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
    declarations_by_key: &DeclarationLookupTable<'a>,
) -> Result<&'a MachineEffectDeclaration, MachineEffectError> {
    let semantic = machine_semantic_kind(instruction.kind);
    match declarations_by_key.find(semantic, instruction.constraint) {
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

#[inline]
fn hash_constraint_key(key: register_model::RegisterConstraintKey) -> u64 {
    ((u64::from(key.family.tag()) << 32) | u64::from(key.variant))
        .wrapping_mul(0x517c_c1b7_2722_0a95)
}

#[inline]
fn hash_declaration_key(
    semantic: MachineSemanticKind,
    constraint: register_model::RegisterConstraintKey,
) -> u64 {
    let mut hasher = SemanticKeyHasher(0);
    std::hash::Hash::hash(&semantic, &mut hasher);
    (hasher.0 ^ hash_constraint_key(constraint).rotate_left(17)).wrapping_mul(0x517c_c1b7_2722_0a95)
}

struct SemanticKeyHasher(u64);

impl std::hash::Hasher for SemanticKeyHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(byte)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }
    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(value)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn write_u16(&mut self, value: u16) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(value)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(value)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
}

/// Flat power-of-2 open-addressed index over `RegisterInstructionConstraint` rows
/// keyed by `RegisterConstraintKey` (replaces linear `find_register_constraint` scans).
pub(super) struct ConstraintLookupTable<'a> {
    slots: Vec<
        Option<(
            register_model::RegisterConstraintKey,
            &'a register_model::RegisterInstructionConstraint,
        )>,
    >,
    mask: usize,
}

impl<'a> ConstraintLookupTable<'a> {
    fn build(rows: &'a [register_model::RegisterInstructionConstraint]) -> Self {
        let cap = (rows.len().saturating_mul(2)).max(16).next_power_of_two();
        let mask = cap - 1;
        let mut slots = vec![None; cap];
        for row in rows {
            let mut slot = (hash_constraint_key(row.key) as usize) & mask;
            while let Some((existing_key, _)) = slots[slot] {
                if existing_key == row.key {
                    // Preserve first-match semantics of `rows.iter().find(|r| r.key == key)`.
                    break;
                }
                slot = (slot + 1) & mask;
            }
            if slots[slot].is_none() {
                slots[slot] = Some((row.key, row));
            }
        }
        Self { slots, mask }
    }

    #[inline]
    pub(super) fn find(
        &self,
        key: register_model::RegisterConstraintKey,
    ) -> Option<&'a register_model::RegisterInstructionConstraint> {
        let mut slot = (hash_constraint_key(key) as usize) & self.mask;
        loop {
            match self.slots[slot] {
                Some((existing_key, row)) if existing_key == key => return Some(row),
                Some(_) => slot = (slot + 1) & self.mask,
                None => return None,
            }
        }
    }
}

/// Flat power-of-2 open-addressed index over `MachineEffectDeclaration` rows keyed by
/// `(MachineSemanticKind, RegisterConstraintKey)`. A secondary table keyed by
/// `RegisterConstraintKey` alone skips byte-by-byte semantic hashing whenever a
/// constraint maps to exactly one declaration. Duplicate keys store `None` so
/// `exact_declaration` reports `AmbiguousDeclaration` in O(1).
struct DeclarationLookupTable<'a> {
    slots: Vec<
        Option<(
            (MachineSemanticKind, register_model::RegisterConstraintKey),
            Option<&'a MachineEffectDeclaration>,
        )>,
    >,
    mask: usize,
    by_constraint: Vec<
        Option<(
            register_model::RegisterConstraintKey,
            Option<&'a MachineEffectDeclaration>,
        )>,
    >,
    constraint_mask: usize,
}

impl<'a> DeclarationLookupTable<'a> {
    fn build(rows: &'a [MachineEffectDeclaration]) -> Self {
        let cap = (rows.len().saturating_mul(2)).max(16).next_power_of_two();
        let mask = cap - 1;
        let mut slots = vec![None; cap];
        let mut by_constraint = vec![None; cap];
        for row in rows {
            let key = (row.semantic, row.constraint);
            let mut slot = (hash_declaration_key(row.semantic, row.constraint) as usize) & mask;
            loop {
                match slots[slot] {
                    Some((existing_key, ref mut value)) if existing_key == key => {
                        *value = None;
                        break;
                    }
                    Some(_) => slot = (slot + 1) & mask,
                    None => {
                        slots[slot] = Some((key, Some(row)));
                        break;
                    }
                }
            }
            let mut cslot = (hash_constraint_key(row.constraint) as usize) & mask;
            loop {
                match by_constraint[cslot] {
                    Some((existing_constraint, ref mut value))
                        if existing_constraint == row.constraint =>
                    {
                        *value = None;
                        break;
                    }
                    Some(_) => cslot = (cslot + 1) & mask,
                    None => {
                        by_constraint[cslot] = Some((row.constraint, Some(row)));
                        break;
                    }
                }
            }
        }
        Self {
            slots,
            mask,
            by_constraint,
            constraint_mask: mask,
        }
    }

    #[inline]
    fn find(
        &self,
        semantic: MachineSemanticKind,
        constraint: register_model::RegisterConstraintKey,
    ) -> Option<Option<&'a MachineEffectDeclaration>> {
        let mut cslot = (hash_constraint_key(constraint) as usize) & self.constraint_mask;
        loop {
            match self.by_constraint[cslot] {
                Some((existing_constraint, Some(row))) if existing_constraint == constraint => {
                    return (row.semantic == semantic).then_some(Some(row));
                }
                Some((existing_constraint, None)) if existing_constraint == constraint => {
                    break;
                }
                Some(_) => cslot = (cslot + 1) & self.constraint_mask,
                None => return None,
            }
        }
        let target = (semantic, constraint);
        let mut slot = (hash_declaration_key(semantic, constraint) as usize) & self.mask;
        loop {
            match self.slots[slot] {
                Some((existing_key, value)) if existing_key == target => return Some(value),
                Some(_) => slot = (slot + 1) & self.mask,
                None => return None,
            }
        }
    }
}

pub fn machine_semantic_kind(kind: SelectedInstructionKind) -> MachineSemanticKind {
    match kind {
        SelectedInstructionKind::InvokeNoNormal { .. } => MachineSemanticKind::InvokeNoNormal,
        SelectedInstructionKind::TailCall { .. } => MachineSemanticKind::TailCall,
        SelectedInstructionKind::InstalledInterruptCpuCheck { .. } => {
            MachineSemanticKind::InstalledInterruptCpuCheck
        }
        SelectedInstructionKind::InstalledInterruptTaskCommit { .. } => {
            MachineSemanticKind::InstalledInterruptTaskCommit
        }
        SelectedInstructionKind::InstalledInterruptTablePublication { .. } => {
            MachineSemanticKind::InstalledInterruptTablePublication
        }

        SelectedInstructionKind::RegisterAccess { operation } => match operation {
            selected_instructions::RegisterOperation::TaskRegisterActivate => {
                MachineSemanticKind::TaskRegisterActivate
            }
            selected_instructions::RegisterOperation::SegmentReload(
                terminal_psi::SegmentReload::Code,
            ) => MachineSemanticKind::CodeSegmentReload,
            selected_instructions::RegisterOperation::SegmentReload(
                terminal_psi::SegmentReload::Data,
            ) => MachineSemanticKind::DataSegmentReload,
            selected_instructions::RegisterOperation::SegmentRead(_) => {
                MachineSemanticKind::SegmentSelectorRead
            }
            selected_instructions::RegisterOperation::TaskRegisterRead => {
                MachineSemanticKind::TaskRegisterRead
            }
            selected_instructions::RegisterOperation::GlobalDescriptorTable(
                selected_instructions::GlobalDescriptorTableOperation::Store,
            ) => MachineSemanticKind::GlobalDescriptorTableStore,
            selected_instructions::RegisterOperation::GlobalDescriptorTable(
                selected_instructions::GlobalDescriptorTableOperation::Load,
            ) => MachineSemanticKind::GlobalDescriptorTableLoad,
            selected_instructions::RegisterOperation::FxState(
                selected_instructions::FxStateOperation::Save,
            ) => MachineSemanticKind::FxStateSave,
            selected_instructions::RegisterOperation::FxState(
                selected_instructions::FxStateOperation::Restore,
            ) => MachineSemanticKind::FxStateRestore,
            selected_instructions::RegisterOperation::PrivilegeExit(
                selected_instructions::PrivilegeExitKind::InterruptReturn,
            ) => MachineSemanticKind::PrivilegeInterruptReturn,
            selected_instructions::RegisterOperation::PrivilegeExit(
                selected_instructions::PrivilegeExitKind::InterruptReturnFullContext,
            ) => MachineSemanticKind::PrivilegeInterruptReturnFullContext,
            selected_instructions::RegisterOperation::PrivilegeExit(
                selected_instructions::PrivilegeExitKind::SystemReturn,
            ) => MachineSemanticKind::PrivilegeSystemReturn,
            selected_instructions::RegisterOperation::PrivilegeExit(
                selected_instructions::PrivilegeExitKind::SystemReturnFullContext,
            ) => MachineSemanticKind::PrivilegeSystemReturnFullContext,
            selected_instructions::RegisterOperation::SystemRead(
                selected_instructions::SystemRegister::Control(_),
            ) => MachineSemanticKind::ControlRegisterRead,
            selected_instructions::RegisterOperation::SystemWrite(
                selected_instructions::SystemRegister::Control(_),
            ) => MachineSemanticKind::ControlRegisterWrite,
            selected_instructions::RegisterOperation::SystemRead(_) => {
                MachineSemanticKind::SystemRegisterRead
            }
            selected_instructions::RegisterOperation::SystemWrite(_) => {
                MachineSemanticKind::SystemRegisterWrite
            }
            selected_instructions::RegisterOperation::PortRead
            | selected_instructions::RegisterOperation::PortRead16
            | selected_instructions::RegisterOperation::PortRead32 => {
                MachineSemanticKind::PortRegisterRead
            }
            selected_instructions::RegisterOperation::PortWrite
            | selected_instructions::RegisterOperation::PortWrite16
            | selected_instructions::RegisterOperation::PortWrite32 => {
                MachineSemanticKind::PortRegisterWrite
            }
            selected_instructions::RegisterOperation::ModelSpecificRead => {
                MachineSemanticKind::ModelSpecificRead
            }
            selected_instructions::RegisterOperation::ModelSpecificWrite
            | selected_instructions::RegisterOperation::ModelSpecificEntryWrite => {
                MachineSemanticKind::ModelSpecificWrite
            }
            selected_instructions::RegisterOperation::CpuFeatureProbe(_) => MachineSemanticKind::CpuFeatureProbe,
            selected_instructions::RegisterOperation::TimeStampCounterRead => {
                MachineSemanticKind::TimeStampCounterRead
            }
            selected_instructions::RegisterOperation::PrefetchRead { .. } => MachineSemanticKind::PrefetchRead,
            selected_instructions::RegisterOperation::CpuPause => MachineSemanticKind::CpuPause,
            selected_instructions::RegisterOperation::ProcessorHalt => {
                MachineSemanticKind::ProcessorHalt
            }
            selected_instructions::RegisterOperation::SwapGsBase => MachineSemanticKind::SwapGsBase,
            selected_instructions::RegisterOperation::SoftwareInterrupt(_) => {
                MachineSemanticKind::SoftwareInterrupt
            }
            selected_instructions::RegisterOperation::MemoryFence(_) => {
                MachineSemanticKind::MemoryFence
            }
            selected_instructions::RegisterOperation::InterruptControl(_) => {
                MachineSemanticKind::InterruptControl
            }
        },
        SelectedInstructionKind::AccessorScalarAccess { form, .. } => {
            MachineSemanticKind::AccessorScalarAccess(form)
        }
        SelectedInstructionKind::PortWrite { .. } => MachineSemanticKind::PortWrite,
        SelectedInstructionKind::AtomicFence => MachineSemanticKind::AtomicFence,
        SelectedInstructionKind::AtomicAccess { form } => MachineSemanticKind::AtomicAccess(form),
        SelectedInstructionKind::NearestIeeeFloatArithmetic { form } => {
            MachineSemanticKind::NearestIeeeFloatArithmetic(form)
        }
        SelectedInstructionKind::CompareI64Zero => MachineSemanticKind::CompareI64Zero,
        SelectedInstructionKind::CallAggregate { .. } => MachineSemanticKind::CallAggregate,
        SelectedInstructionKind::ReturnAggregate { .. } => MachineSemanticKind::ReturnAggregate,
        SelectedInstructionKind::CompareByteSequences => MachineSemanticKind::CompareByteSequences,
        SelectedInstructionKind::CompareShiftedI64 { .. } => MachineSemanticKind::CompareShiftedI64,
        SelectedInstructionKind::CompareShiftedI32 { .. } => MachineSemanticKind::CompareShiftedI32,
        SelectedInstructionKind::TestShiftedI64 { .. } => MachineSemanticKind::TestShiftedI64,
        SelectedInstructionKind::TestShiftedI32 { .. } => MachineSemanticKind::TestShiftedI32,
        SelectedInstructionKind::CompareI64 => MachineSemanticKind::CompareI64,
        SelectedInstructionKind::CompareI64Immediate { .. } => {
            MachineSemanticKind::CompareI64Immediate
        }
        SelectedInstructionKind::ConditionalCompareI64 { .. } => {
            MachineSemanticKind::ConditionalCompareI64
        }
        SelectedInstructionKind::ConditionalCompareI64Immediate { .. } => {
            MachineSemanticKind::ConditionalCompareI64Immediate
        }
        SelectedInstructionKind::MaterializeI64 { .. } => MachineSemanticKind::MaterializeI64,
        SelectedInstructionKind::CopyI64 => MachineSemanticKind::CopyI64,
        SelectedInstructionKind::Float32ToBits => MachineSemanticKind::Float32ToBits,
        SelectedInstructionKind::Float64ToBits => MachineSemanticKind::Float64ToBits,
        SelectedInstructionKind::BitsToFloat32 => MachineSemanticKind::BitsToFloat32,
        SelectedInstructionKind::BitsToFloat64 => MachineSemanticKind::BitsToFloat64,
        SelectedInstructionKind::ZeroExtendU8 => MachineSemanticKind::ZeroExtendU8,
        SelectedInstructionKind::ZeroExtendU32 => MachineSemanticKind::ZeroExtendU32,
        SelectedInstructionKind::ZeroExtendU16 => MachineSemanticKind::ZeroExtendU16,
        SelectedInstructionKind::ExtendIntegerWord(_) => MachineSemanticKind::ExtendIntegerWord,
        SelectedInstructionKind::SignExtendI8 => MachineSemanticKind::SignExtendI8,
        SelectedInstructionKind::SignExtendI16 => MachineSemanticKind::SignExtendI16,
        SelectedInstructionKind::SignExtendI32 => MachineSemanticKind::SignExtendI32,
        SelectedInstructionKind::MaterializeBooleanEqual => {
            MachineSemanticKind::MaterializeBooleanEqual
        }
        SelectedInstructionKind::MaterializeBooleanNotEqual => {
            MachineSemanticKind::MaterializeBooleanNotEqual
        }
        SelectedInstructionKind::MaterializeBooleanU64LessThan => {
            MachineSemanticKind::MaterializeBooleanU64LessThan
        }
        SelectedInstructionKind::MaterializeBooleanI64LessThan => {
            MachineSemanticKind::MaterializeBooleanI64LessThan
        }
        SelectedInstructionKind::MaterializeBooleanU64LessOrEqual => {
            MachineSemanticKind::MaterializeBooleanU64LessOrEqual
        }
        SelectedInstructionKind::MaterializeBooleanI64LessOrEqual => {
            MachineSemanticKind::MaterializeBooleanI64LessOrEqual
        }

        SelectedInstructionKind::SaveFloatingControl { .. } => {
            MachineSemanticKind::SaveFloatingControl
        }
        SelectedInstructionKind::RestoreFloatingControl { .. } => {
            MachineSemanticKind::RestoreFloatingControl
        }
        SelectedInstructionKind::HostedWriteByteI32 { .. } => {
            MachineSemanticKind::HostedWriteByteI32
        }
        SelectedInstructionKind::ByteViewAddress => MachineSemanticKind::ByteViewAddress,
        SelectedInstructionKind::AddShiftedLeftI64 { .. } => MachineSemanticKind::AddShiftedLeftI64,
        SelectedInstructionKind::MultiplyAddI64 => MachineSemanticKind::MultiplyAddI64,
        SelectedInstructionKind::ShiftedAluI64 { .. } => MachineSemanticKind::ShiftedAluI64,
    SelectedInstructionKind::ShiftedAluI32 { .. } => MachineSemanticKind::ShiftedAluI32,
        SelectedInstructionKind::HostedExitProcessI32 => MachineSemanticKind::HostedExitProcessI32,
        SelectedInstructionKind::ExactAddI64 { .. } => MachineSemanticKind::ExactAddI64,
        SelectedInstructionKind::WrappingAddI64 => MachineSemanticKind::WrappingAddI64,
        SelectedInstructionKind::Bmi1AndnI64 => MachineSemanticKind::Bmi1AndnI64,
        SelectedInstructionKind::Bmi1BlsrI64 => MachineSemanticKind::Bmi1BlsrI64,
        SelectedInstructionKind::Bmi2BzhiU64 => MachineSemanticKind::Bmi2BzhiU64,
        SelectedInstructionKind::BitwiseAndI64 => MachineSemanticKind::BitwiseAndI64,
        SelectedInstructionKind::BitwiseXorI64 => MachineSemanticKind::BitwiseXorI64,
        SelectedInstructionKind::ExactDivideU64 { .. } => MachineSemanticKind::ExactDivideU64,
        SelectedInstructionKind::MultiplyHighU64 => MachineSemanticKind::MultiplyHighU64,
        SelectedInstructionKind::MultiplyHighI64 => MachineSemanticKind::MultiplyHighI64,
        SelectedInstructionKind::WrappingRemainderI64 { .. } => {
            MachineSemanticKind::WrappingRemainderI64
        }
        SelectedInstructionKind::SaturatingAdd { carrier } => {
            MachineSemanticKind::SaturatingAdd(carrier)
        }
        SelectedInstructionKind::SaturatingSubtract { carrier } => {
            MachineSemanticKind::SaturatingSubtract(carrier)
        }
        SelectedInstructionKind::SaturatingDivide { carrier, .. } => {
            MachineSemanticKind::SaturatingDivide(carrier)
        }
        SelectedInstructionKind::SaturatingRemainder { carrier, .. } => {
            MachineSemanticKind::SaturatingRemainder(carrier)
        }
        SelectedInstructionKind::SaturatingMultiply { carrier } => {
            MachineSemanticKind::SaturatingMultiply(carrier)
        }
        SelectedInstructionKind::TrappingInteger { form } => {
            MachineSemanticKind::TrappingInteger(form)
        }
        SelectedInstructionKind::FloatResultPolicy { form } => {
            MachineSemanticKind::FloatResultPolicy(form)
        }
        SelectedInstructionKind::ExactAddI64Immediate { .. } => {
            MachineSemanticKind::ExactAddI64Immediate
        }
        SelectedInstructionKind::ExactSubtractI64 { .. } => MachineSemanticKind::ExactSubtractI64,
        SelectedInstructionKind::ExactMultiplyI64Immediate { .. } => MachineSemanticKind::ExactMultiplyI64Immediate,
        SelectedInstructionKind::WrappingMultiplyI64Immediate { .. } => MachineSemanticKind::WrappingMultiplyI64Immediate,
        SelectedInstructionKind::ExactSubtractI64Immediate { .. } => {
            MachineSemanticKind::ExactSubtractI64Immediate
        }
        SelectedInstructionKind::WrappingSubtractI64Immediate { .. } => {
            MachineSemanticKind::WrappingSubtractI64Immediate
        }
        SelectedInstructionKind::ShiftLeftI64Immediate { .. } => {
            MachineSemanticKind::ShiftLeftI64Immediate
        }
        SelectedInstructionKind::ShiftRightU64Immediate { .. } => {
            MachineSemanticKind::ShiftRightU64Immediate
        }
        SelectedInstructionKind::ShiftRightI64Immediate { .. } => {
            MachineSemanticKind::ShiftRightI64Immediate
        }
        SelectedInstructionKind::RotateRightI64Immediate { .. } => {
            MachineSemanticKind::RotateRightI64Immediate
        }
        SelectedInstructionKind::RotateRightI32Immediate { .. } => {
            MachineSemanticKind::RotateRightI32Immediate
        }
        SelectedInstructionKind::BitwiseAndI64Mask { .. } => MachineSemanticKind::BitwiseAndI64Mask,
        SelectedInstructionKind::ExtractBitsU64 { .. } => MachineSemanticKind::ExtractBitsU64,
        SelectedInstructionKind::WrappingAddI64Immediate { .. } => {
            MachineSemanticKind::WrappingAddI64Immediate
        }
        SelectedInstructionKind::BitwiseAndI64Immediate { .. } => {
            MachineSemanticKind::BitwiseAndI64Immediate
        }
        SelectedInstructionKind::BitwiseOrI64Immediate { .. } => {
            MachineSemanticKind::BitwiseOrI64Immediate
        }
        SelectedInstructionKind::BitwiseXorI64Immediate { .. } => {
            MachineSemanticKind::BitwiseXorI64Immediate
        }
        SelectedInstructionKind::ExactMultiplyI64 { .. } => MachineSemanticKind::ExactMultiplyI64,
        SelectedInstructionKind::ExactRemainderU64 { .. } => MachineSemanticKind::ExactRemainderU64,
        SelectedInstructionKind::WrappingSubtractI64 => MachineSemanticKind::WrappingSubtractI64,
        SelectedInstructionKind::WrappingMultiplyI64 => MachineSemanticKind::WrappingMultiplyI64,
        SelectedInstructionKind::WrappingDivideI64 { .. } => MachineSemanticKind::WrappingDivideI64,
        SelectedInstructionKind::ExactDivideI64 { .. } => MachineSemanticKind::ExactDivideI64,
        SelectedInstructionKind::ExactRemainderI64 { .. } => MachineSemanticKind::ExactRemainderI64,
        SelectedInstructionKind::WrappingShiftLeftI64 => MachineSemanticKind::WrappingShiftLeftI64,
        SelectedInstructionKind::WrappingShiftRightI64 => {
            MachineSemanticKind::WrappingShiftRightI64
        }
        SelectedInstructionKind::WrappingShiftRightU64 => {
            MachineSemanticKind::WrappingShiftRightU64
        }
        SelectedInstructionKind::Bmi2WrappingShiftI64 { .. } => {
            MachineSemanticKind::Bmi2WrappingShiftI64
        }
        SelectedInstructionKind::Bmi2ExactShiftI64 { .. } => MachineSemanticKind::Bmi2ExactShiftI64,
        SelectedInstructionKind::ExactShiftLeftI64 { .. } => MachineSemanticKind::ExactShiftLeftI64,
        SelectedInstructionKind::ExactShiftRightI64 { .. } => {
            MachineSemanticKind::ExactShiftRightI64
        }
        SelectedInstructionKind::ExactShiftRightU64 { .. } => {
            MachineSemanticKind::ExactShiftRightU64
        }
        SelectedInstructionKind::BitwiseOrI64 => MachineSemanticKind::BitwiseOrI64,
        SelectedInstructionKind::BitwiseNotI64 => MachineSemanticKind::BitwiseNotI64,
        SelectedInstructionKind::Bmi1TrailingZerosU64 => MachineSemanticKind::Bmi1TrailingZerosU64,
        SelectedInstructionKind::Bmi1TrailingZerosU32 => MachineSemanticKind::Bmi1TrailingZerosU32,
        SelectedInstructionKind::CountOnesU64 => MachineSemanticKind::CountOnesU64,
        SelectedInstructionKind::CountOnesU32 => MachineSemanticKind::CountOnesU32,
        SelectedInstructionKind::Sse42CountOnesU64 => MachineSemanticKind::Sse42CountOnesU64,
        SelectedInstructionKind::Sse42CountOnesU32 => MachineSemanticKind::Sse42CountOnesU32,
        SelectedInstructionKind::TrailingZerosU64 => MachineSemanticKind::TrailingZerosU64,
        SelectedInstructionKind::TrailingZerosU32 => MachineSemanticKind::TrailingZerosU32,
        SelectedInstructionKind::LeadingZerosU64 => MachineSemanticKind::LeadingZerosU64,
        SelectedInstructionKind::LeadingZerosU32 => MachineSemanticKind::LeadingZerosU32,
        SelectedInstructionKind::SwapBytesU64 => MachineSemanticKind::SwapBytesU64,
        SelectedInstructionKind::SwapBytesU32 => MachineSemanticKind::SwapBytesU32,
        SelectedInstructionKind::ConditionalBranchNonZero => {
            MachineSemanticKind::ConditionalBranchNonZero
        }
        SelectedInstructionKind::ConditionalBranchZero => {
            MachineSemanticKind::ConditionalBranchZero
        }
        SelectedInstructionKind::BranchIfNonZeroI64 => MachineSemanticKind::BranchIfNonZeroI64,
        SelectedInstructionKind::BranchIfZeroI64 => MachineSemanticKind::BranchIfZeroI64,
        SelectedInstructionKind::ConditionalBranchU64LessThan => {
            MachineSemanticKind::ConditionalBranchU64LessThan
        }
        SelectedInstructionKind::ConditionalBranchI64LessThan => {
            MachineSemanticKind::ConditionalBranchI64LessThan
        }
        SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual => {
            MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
        }
        SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual => {
            MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
        }
        SelectedInstructionKind::ConditionalBranchU64LessOrEqual => {
            MachineSemanticKind::ConditionalBranchU64LessOrEqual
        }
        SelectedInstructionKind::ConditionalBranchU64GreaterThan => {
            MachineSemanticKind::ConditionalBranchU64GreaterThan
        }
        SelectedInstructionKind::Jump => MachineSemanticKind::Jump,
        SelectedInstructionKind::ReturnScalar => MachineSemanticKind::ReturnScalar,
        SelectedInstructionKind::Crash => MachineSemanticKind::Crash,
        SelectedInstructionKind::PrivilegedCrash => MachineSemanticKind::PrivilegedCrash,
        SelectedInstructionKind::ReturnUnit => MachineSemanticKind::ReturnUnit,
        SelectedInstructionKind::CallScalar { .. } => MachineSemanticKind::CallScalar,
        SelectedInstructionKind::Load64 { .. } => MachineSemanticKind::Load64,
        SelectedInstructionKind::Load64Pair { .. } => MachineSemanticKind::Load64Pair,
        SelectedInstructionKind::Store64Pair { .. } => MachineSemanticKind::Store64Pair,
        SelectedInstructionKind::LoadPacked { width, .. } => match width {
            selected_instructions::PackedByteWidth::Three => MachineSemanticKind::LoadPacked3,
            selected_instructions::PackedByteWidth::Five => MachineSemanticKind::LoadPacked5,
            selected_instructions::PackedByteWidth::Six => MachineSemanticKind::LoadPacked6,
            selected_instructions::PackedByteWidth::Seven => MachineSemanticKind::LoadPacked7,
        },
        SelectedInstructionKind::StorePacked { .. } => MachineSemanticKind::StorePacked,
        SelectedInstructionKind::Load8 { .. } => MachineSemanticKind::Load8,
        SelectedInstructionKind::Load16 { .. } => MachineSemanticKind::Load16,
        SelectedInstructionKind::Load32 { .. } => MachineSemanticKind::Load32,
        SelectedInstructionKind::Load8Indexed => MachineSemanticKind::Load8Indexed,
        SelectedInstructionKind::Load16Indexed => MachineSemanticKind::Load16Indexed,
        SelectedInstructionKind::Load32Indexed => MachineSemanticKind::Load32Indexed,
        SelectedInstructionKind::Load64Indexed => MachineSemanticKind::Load64Indexed,
        SelectedInstructionKind::LoadIndexed { byte_size, .. } => match byte_size {
            1 => MachineSemanticKind::LoadIndexed8,
            2 => MachineSemanticKind::LoadIndexed16,
            4 => MachineSemanticKind::LoadIndexed32,
            _ => MachineSemanticKind::LoadIndexed64,
        },
        SelectedInstructionKind::StoreIndexed { .. } => MachineSemanticKind::StoreIndexed,
        SelectedInstructionKind::CompareMemI64 { .. } => MachineSemanticKind::CompareMemI64,
        SelectedInstructionKind::CompareMemI64Immediate { byte_size, .. } => {
            if byte_size == 1 {
                MachineSemanticKind::CompareMemByteImmediate
            } else {
                MachineSemanticKind::CompareMemI64Immediate
            }
        }
        SelectedInstructionKind::AddMemI64 { .. } => MachineSemanticKind::AddMemI64,
        SelectedInstructionKind::Load8Frame { .. } => MachineSemanticKind::Load8Frame,
        SelectedInstructionKind::Load16Frame { .. } => MachineSemanticKind::Load16Frame,
        SelectedInstructionKind::Load32Frame { .. } => MachineSemanticKind::Load32Frame,
        SelectedInstructionKind::Load64Frame { .. } => MachineSemanticKind::Load64Frame,
        SelectedInstructionKind::Store8Frame { .. } => MachineSemanticKind::Store8Frame,
        SelectedInstructionKind::Store16Frame { .. } => MachineSemanticKind::Store16Frame,
        SelectedInstructionKind::Store32Frame { .. } => MachineSemanticKind::Store32Frame,
        SelectedInstructionKind::PackedLoad256Frame { .. } => {
            MachineSemanticKind::PackedLoad256Frame
        }
        SelectedInstructionKind::PackedLoad512Frame { .. } => {
            MachineSemanticKind::PackedLoad512Frame
        }
        SelectedInstructionKind::PackedLoad128Frame { .. } => {
            MachineSemanticKind::PackedLoad128Frame
        }
        SelectedInstructionKind::PackedStore256Frame { .. } => {
            MachineSemanticKind::PackedStore256Frame
        }
        SelectedInstructionKind::PackedStore512Frame { .. } => {
            MachineSemanticKind::PackedStore512Frame
        }
        SelectedInstructionKind::PackedStore128Frame { .. } => {
            MachineSemanticKind::PackedStore128Frame
        }
        SelectedInstructionKind::PackedLoad128FramePair { .. } => {
            MachineSemanticKind::PackedLoad128FramePair
        }
        SelectedInstructionKind::PackedStore128FramePair { .. } => {
            MachineSemanticKind::PackedStore128FramePair
        }
        SelectedInstructionKind::LoadFloat64Frame { .. } => MachineSemanticKind::LoadFloat64Frame,
        SelectedInstructionKind::StoreFloat64Frame { .. } => MachineSemanticKind::StoreFloat64Frame,
        SelectedInstructionKind::PackedAddI16x8 => MachineSemanticKind::PackedAddI16x8,
        SelectedInstructionKind::PackedSubI16x8 => MachineSemanticKind::PackedSubI16x8,
        SelectedInstructionKind::PackedShuffleI16x8 { .. } => {
            MachineSemanticKind::PackedShuffleI16x8
        }
        SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. } => {
            MachineSemanticKind::PackedShuffleGeneralI16x8
        }
        SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. } => {
            MachineSemanticKind::PackedShiftRightArithmeticI16x8
        }
        SelectedInstructionKind::PackedWidenU8x8ToI16x8 => {
            MachineSemanticKind::PackedWidenU8x8ToI16x8
        }
        SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating => {
            MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
        }
        SelectedInstructionKind::PackedLoadI16x4ZeroExtend => {
            MachineSemanticKind::PackedLoadI16x4ZeroExtend
        }
        SelectedInstructionKind::PackedWidenU8x4ToI16x8 => {
            MachineSemanticKind::PackedWidenU8x4ToI16x8
        }
        SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating => {
            MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating
        }
        SelectedInstructionKind::PackedAddU8x16 => MachineSemanticKind::PackedAddU8x16,
        SelectedInstructionKind::PackedMinI16x8 => MachineSemanticKind::PackedMinI16x8,
        SelectedInstructionKind::PackedCmpGtI16x8 => MachineSemanticKind::PackedCmpGtI16x8,
        SelectedInstructionKind::PackedBitAndI16x8 => MachineSemanticKind::PackedBitAndI16x8,
        SelectedInstructionKind::PackedBitAndNotI16x8 => MachineSemanticKind::PackedBitAndNotI16x8,
        SelectedInstructionKind::PackedAddU32x4 => MachineSemanticKind::PackedAddU32x4,
        SelectedInstructionKind::PackedUdotU8x16ToU32x4 => {
            MachineSemanticKind::PackedUdotU8x16ToU32x4
        }
        SelectedInstructionKind::PackedBitXorU64x2 => MachineSemanticKind::PackedBitXorU64x2,
        SelectedInstructionKind::PackedClmulStepU64x2 => MachineSemanticKind::PackedClmulStepU64x2,
        SelectedInstructionKind::PackedAesEncryptRound => MachineSemanticKind::PackedAesEncryptRound,
        SelectedInstructionKind::PackedAesEncryptLastRound => MachineSemanticKind::PackedAesEncryptLastRound,
        SelectedInstructionKind::PackedAesDecryptRound => MachineSemanticKind::PackedAesDecryptRound,
        SelectedInstructionKind::PackedAesDecryptLastRound => MachineSemanticKind::PackedAesDecryptLastRound,
        SelectedInstructionKind::PackedSha256Message1 => MachineSemanticKind::PackedSha256Message1,
        SelectedInstructionKind::PackedSha256Message2 => MachineSemanticKind::PackedSha256Message2,
        SelectedInstructionKind::PackedAddF32x4 => MachineSemanticKind::PackedAddF32x4,
        SelectedInstructionKind::PackedIntegerBinary512 { .. } => MachineSemanticKind::PackedIntegerBinary512,
        SelectedInstructionKind::PackedIntegerUnary512 { .. } => MachineSemanticKind::PackedIntegerUnary512,
        SelectedInstructionKind::PackedInsertHigh256Of512Reg => MachineSemanticKind::PackedInsertHigh256Of512Reg,
        SelectedInstructionKind::PackedExtract256Of512Reg { .. } => MachineSemanticKind::PackedExtract256Of512Reg,
        SelectedInstructionKind::PackedWidenU8x32ToI16x32Reg => MachineSemanticKind::PackedWidenU8x32ToI16x32Reg,
        SelectedInstructionKind::PackedBroadcastGpr512 { .. } => MachineSemanticKind::PackedBroadcastGpr512,
        SelectedInstructionKind::PackedAddF32x16 => MachineSemanticKind::PackedAddF32x16,
        SelectedInstructionKind::PackedSubF32x4 => MachineSemanticKind::PackedSubF32x4,
        SelectedInstructionKind::PackedMulF32x4 => MachineSemanticKind::PackedMulF32x4,
        SelectedInstructionKind::PackedMulF32x16 => MachineSemanticKind::PackedMulF32x16,
        SelectedInstructionKind::PackedFmaF32x4 => MachineSemanticKind::PackedFmaF32x4,
        SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16 => MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16,
        SelectedInstructionKind::Vpternlogd128 { .. } => MachineSemanticKind::Vpternlogd128,
        SelectedInstructionKind::Vpternlogd256 { .. } => MachineSemanticKind::Vpternlogd256,
        SelectedInstructionKind::Vpternlogd512 { .. } => MachineSemanticKind::Vpternlogd512,
        SelectedInstructionKind::PackedFmaF32x16 => MachineSemanticKind::PackedFmaF32x16,
        SelectedInstructionKind::PackedSha256Rounds2 => MachineSemanticKind::PackedSha256Rounds2,
        SelectedInstructionKind::PackedFmaF64x2 => MachineSemanticKind::PackedFmaF64x2,
        SelectedInstructionKind::PackedTableLookup2U8x16 => {
            MachineSemanticKind::PackedTableLookup2U8x16
        }
        SelectedInstructionKind::PackedAbsDiffI16x8 => MachineSemanticKind::PackedAbsDiffI16x8,
        SelectedInstructionKind::PackedMulI16x8 => MachineSemanticKind::PackedMulI16x8,
        SelectedInstructionKind::PackedTblU8x16 => MachineSemanticKind::PackedTblU8x16,
        SelectedInstructionKind::PackedBitOrU8x16 => MachineSemanticKind::PackedBitOrU8x16,
        SelectedInstructionKind::PackedCmpEqU8x16 => MachineSemanticKind::PackedCmpEqU8x16,
        SelectedInstructionKind::PackedCmpGtI8x16 => MachineSemanticKind::PackedCmpGtI8x16,
        SelectedInstructionKind::PackedBitAndU8x16 => MachineSemanticKind::PackedBitAndU8x16,
        SelectedInstructionKind::PackedMovemaskU8x16 => MachineSemanticKind::PackedMovemaskU8x16,
        SelectedInstructionKind::PackedMovemaskU32x4 => MachineSemanticKind::PackedMovemaskU32x4,
        SelectedInstructionKind::PackedMovemaskU64x2 => MachineSemanticKind::PackedMovemaskU64x2,
        SelectedInstructionKind::PackedShiftLeftU32x4 { .. } => {
            MachineSemanticKind::PackedShiftLeftU32x4
        }
        SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. } => {
            MachineSemanticKind::PackedShiftRightLogicalU32x4
        }
        SelectedInstructionKind::PackedShiftLeftI16x8 { .. } => {
            MachineSemanticKind::PackedShiftLeftI16x8
        }
        SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. } => {
            MachineSemanticKind::PackedShiftRightLogicalI16x8
        }
        SelectedInstructionKind::PackedShiftLeftU64x2 { .. } => {
            MachineSemanticKind::PackedShiftLeftU64x2
        }
        SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. } => {
            MachineSemanticKind::PackedShiftRightLogicalU64x2
        }
        SelectedInstructionKind::PackedBitAndU32x4 => MachineSemanticKind::PackedBitAndU32x4,
        SelectedInstructionKind::PackedBitAndNotU32x4 => MachineSemanticKind::PackedBitAndNotU32x4,
        SelectedInstructionKind::PackedBitXorU32x4 => MachineSemanticKind::PackedBitXorU32x4,
        SelectedInstructionKind::PackedBitOrU32x4 => MachineSemanticKind::PackedBitOrU32x4,
        SelectedInstructionKind::PackedSubU8x16 => MachineSemanticKind::PackedSubU8x16,
        SelectedInstructionKind::PackedMinU8x16 => MachineSemanticKind::PackedMinU8x16,
        SelectedInstructionKind::PackedMaxU8x16 => MachineSemanticKind::PackedMaxU8x16,
        SelectedInstructionKind::PackedCmpEqU32x4 => MachineSemanticKind::PackedCmpEqU32x4,
        SelectedInstructionKind::PackedCmpGtI32x4 => MachineSemanticKind::PackedCmpGtI32x4,
        SelectedInstructionKind::PackedDivF32x4 => MachineSemanticKind::PackedDivF32x4,
        SelectedInstructionKind::PackedAddF64x2 => MachineSemanticKind::PackedAddF64x2,
        SelectedInstructionKind::PackedSubF64x2 => MachineSemanticKind::PackedSubF64x2,
        SelectedInstructionKind::PackedMulF64x2 => MachineSemanticKind::PackedMulF64x2,
        SelectedInstructionKind::PackedDivF64x2 => MachineSemanticKind::PackedDivF64x2,
        SelectedInstructionKind::PackedMinF32x4 => MachineSemanticKind::PackedMinF32x4,
        SelectedInstructionKind::PackedMaxF32x4 => MachineSemanticKind::PackedMaxF32x4,
        SelectedInstructionKind::PackedMinF64x2 => MachineSemanticKind::PackedMinF64x2,
        SelectedInstructionKind::PackedMaxF64x2 => MachineSemanticKind::PackedMaxF64x2,
        SelectedInstructionKind::PackedNegF32x4 => MachineSemanticKind::PackedNegF32x4,
        SelectedInstructionKind::PackedBitSelectF32x4 => MachineSemanticKind::PackedBitSelectF32x4,
        SelectedInstructionKind::PackedCmpEqF32x4 => MachineSemanticKind::PackedCmpEqF32x4,
        SelectedInstructionKind::PackedCmpLtF32x4 => MachineSemanticKind::PackedCmpLtF32x4,
        SelectedInstructionKind::PackedCmpLeF32x4 => MachineSemanticKind::PackedCmpLeF32x4,
        SelectedInstructionKind::PackedCmpEqF64x2 => MachineSemanticKind::PackedCmpEqF64x2,
        SelectedInstructionKind::PackedCmpLtF64x2 => MachineSemanticKind::PackedCmpLtF64x2,
        SelectedInstructionKind::PackedCmpLeF64x2 => MachineSemanticKind::PackedCmpLeF64x2,
        SelectedInstructionKind::PackedMulHighI16x8 => MachineSemanticKind::PackedMulHighI16x8,
        SelectedInstructionKind::PackedMulHighRoundScaleI16x8 => {
            MachineSemanticKind::PackedMulHighRoundScaleI16x8
        }
        SelectedInstructionKind::PackedAddU64x2 => MachineSemanticKind::PackedAddU64x2,
        SelectedInstructionKind::PackedSubU64x2 => MachineSemanticKind::PackedSubU64x2,
        SelectedInstructionKind::PackedMaxI16x8 => MachineSemanticKind::PackedMaxI16x8,
        SelectedInstructionKind::PackedCmpEqI16x8 => MachineSemanticKind::PackedCmpEqI16x8,
        SelectedInstructionKind::PackedSaturatingAddU8x16 => {
            MachineSemanticKind::PackedSaturatingAddU8x16
        }
        SelectedInstructionKind::PackedSaturatingSubU8x16 => {
            MachineSemanticKind::PackedSaturatingSubU8x16
        }
        SelectedInstructionKind::PackedSaturatingAddI8x16 => {
            MachineSemanticKind::PackedSaturatingAddI8x16
        }
        SelectedInstructionKind::PackedSaturatingSubI8x16 => {
            MachineSemanticKind::PackedSaturatingSubI8x16
        }
        SelectedInstructionKind::PackedSaturatingAddI16x8 => {
            MachineSemanticKind::PackedSaturatingAddI16x8
        }
        SelectedInstructionKind::PackedSaturatingSubI16x8 => {
            MachineSemanticKind::PackedSaturatingSubI16x8
        }
        SelectedInstructionKind::PackedSaturatingAddU16x8 => {
            MachineSemanticKind::PackedSaturatingAddU16x8
        }
        SelectedInstructionKind::PackedSaturatingSubU16x8 => {
            MachineSemanticKind::PackedSaturatingSubU16x8
        }
        SelectedInstructionKind::PackedMinI8x16 => MachineSemanticKind::PackedMinI8x16,
        SelectedInstructionKind::PackedMaxI8x16 => MachineSemanticKind::PackedMaxI8x16,
        SelectedInstructionKind::PackedMinU16x8 => MachineSemanticKind::PackedMinU16x8,
        SelectedInstructionKind::PackedMaxU16x8 => MachineSemanticKind::PackedMaxU16x8,
        SelectedInstructionKind::PackedMinI32x4 => MachineSemanticKind::PackedMinI32x4,
        SelectedInstructionKind::PackedMaxI32x4 => MachineSemanticKind::PackedMaxI32x4,
        SelectedInstructionKind::PackedMinU32x4 => MachineSemanticKind::PackedMinU32x4,
        SelectedInstructionKind::PackedMaxU32x4 => MachineSemanticKind::PackedMaxU32x4,
        SelectedInstructionKind::PackedAvgU8x16 => MachineSemanticKind::PackedAvgU8x16,
        SelectedInstructionKind::PackedAvgU16x8 => MachineSemanticKind::PackedAvgU16x8,
        SelectedInstructionKind::PackedMulHighU16x8 => MachineSemanticKind::PackedMulHighU16x8,
        SelectedInstructionKind::PackedMulAddWordsToI32x4 => {
            MachineSemanticKind::PackedMulAddWordsToI32x4
        }
        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8 => {
            MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8
        }
        SelectedInstructionKind::PackedCmpEqU64x2 => MachineSemanticKind::PackedCmpEqU64x2,
        SelectedInstructionKind::PackedCmpGtI64x2 => MachineSemanticKind::PackedCmpGtI64x2,
        SelectedInstructionKind::PackedMulI32x4 => MachineSemanticKind::PackedMulI32x4,
        SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. } => {
            MachineSemanticKind::PackedShiftRightArithmeticI32x4
        }
        SelectedInstructionKind::PackedWidenI16x4ToI32x4 => {
            MachineSemanticKind::PackedWidenI16x4ToI32x4
        }
        SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating => {
            MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating
        }
        SelectedInstructionKind::PackedSubI32x4 => MachineSemanticKind::PackedSubI32x4,
        SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating => {
            MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
        }
        SelectedInstructionKind::PackedDeinterleave3U8x16 => {
            MachineSemanticKind::PackedDeinterleave3U8x16
        }
        SelectedInstructionKind::PackedInterleave3U8x16 => {
            MachineSemanticKind::PackedInterleave3U8x16
        }
        SelectedInstructionKind::PackedDeinterleave4U8x16 => {
            MachineSemanticKind::PackedDeinterleave4U8x16
        }
        SelectedInstructionKind::PackedInterleave4U8x16 => {
            MachineSemanticKind::PackedInterleave4U8x16
        }
        SelectedInstructionKind::PackedInterleave4U8x8 => {
            MachineSemanticKind::PackedInterleave4U8x8
        }
        SelectedInstructionKind::PackedConcatU8x8 => MachineSemanticKind::PackedConcatU8x8,
        SelectedInstructionKind::PackedWidenAddU8x8ToI16x8 => {
            MachineSemanticKind::PackedWidenAddU8x8ToI16x8
        }
        SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8 => {
            MachineSemanticKind::PackedWidenAddLowU8x16ToI16x8
        }
        SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8 => {
            MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8
        }
        SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating => {
            MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating
        }
        SelectedInstructionKind::PackedWidenDupU8x4ToI16x8 => {
            MachineSemanticKind::PackedWidenDupU8x4ToI16x8
        }
        SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. } => {
            MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
        }
        SelectedInstructionKind::PackedWidenLowI16x8ToI32x4 => {
            MachineSemanticKind::PackedWidenLowI16x8ToI32x4
        }
        SelectedInstructionKind::PackedWidenHighI16x8ToI32x4 => {
            MachineSemanticKind::PackedWidenHighI16x8ToI32x4
        }
        SelectedInstructionKind::PackedAbsI16x8 => MachineSemanticKind::PackedAbsI16x8,
        SelectedInstructionKind::PackedAbsI8x16 => MachineSemanticKind::PackedAbsI8x16,
        SelectedInstructionKind::PackedAbsI32x4 => MachineSemanticKind::PackedAbsI32x4,
        SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. } => {
            MachineSemanticKind::PackedShiftLeftBytesU8x16
        }
        SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. } => {
            MachineSemanticKind::PackedShiftRightBytesU8x16
        }
        SelectedInstructionKind::PackedShuffleU32x4 { .. } => {
            MachineSemanticKind::PackedShuffleU32x4
        }
        SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. } => {
            MachineSemanticKind::PackedAlignRightBytesU8x16
        }
        SelectedInstructionKind::PackedSqrtF32x4 => MachineSemanticKind::PackedSqrtF32x4,
        SelectedInstructionKind::PackedSqrtF64x2 => MachineSemanticKind::PackedSqrtF64x2,
        SelectedInstructionKind::PackedConvertI32x4ToF32x4 => {
            MachineSemanticKind::PackedConvertI32x4ToF32x4
        }
        SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating => {
            MachineSemanticKind::PackedConvertF32x4ToI32x4Saturating
        }
        SelectedInstructionKind::PackedLoad128 { .. } => MachineSemanticKind::PackedLoad128,
        SelectedInstructionKind::PackedStore128 { .. } => MachineSemanticKind::PackedStore128,
        SelectedInstructionKind::PackedStore128Streaming { .. } => {
            MachineSemanticKind::PackedStore128Streaming
        }
        SelectedInstructionKind::PackedUdotAddU8x16ToU32x4 => {
            MachineSemanticKind::PackedUdotAddU8x16ToU32x4
        }
        SelectedInstructionKind::PackedSdotAddI8x16ToI32x4 => {
            MachineSemanticKind::PackedSdotAddI8x16ToI32x4
        }
        SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4 => {
            MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4
        }
        SelectedInstructionKind::PackedLoad64ZeroExtend { .. } => {
            MachineSemanticKind::PackedLoad64ZeroExtend
        }
        SelectedInstructionKind::PackedStore64 { .. } => MachineSemanticKind::PackedStore64,
        SelectedInstructionKind::PackedLoad32ZeroExtend { .. } => {
            MachineSemanticKind::PackedLoad32ZeroExtend
        }
        SelectedInstructionKind::PackedStore32 { .. } => MachineSemanticKind::PackedStore32,
        SelectedInstructionKind::PackedLoad32ZeroExtendIndexed => {
            MachineSemanticKind::PackedLoad32ZeroExtendIndexed
        }
        SelectedInstructionKind::PackedLoad32ScaledIndexed { .. } => {
            MachineSemanticKind::PackedLoad32ScaledIndexed
        }
        SelectedInstructionKind::PackedStore32Indexed => MachineSemanticKind::PackedStore32Indexed,
        SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. } => {
            MachineSemanticKind::PackedLoad64ZeroExtendIndexed
        }
        SelectedInstructionKind::PackedLoad128Indexed { .. } => {
            MachineSemanticKind::PackedLoad128Indexed
        }
        SelectedInstructionKind::PackedStore128Indexed { .. } => {
            MachineSemanticKind::PackedStore128Indexed
        }
        SelectedInstructionKind::PackedLoad256Indexed { .. } => {
            MachineSemanticKind::PackedLoad256Indexed
        }
        SelectedInstructionKind::PackedStore256Indexed { .. } => {
            MachineSemanticKind::PackedStore256Indexed
        }
        SelectedInstructionKind::PackedStore64Indexed { .. } => {
            MachineSemanticKind::PackedStore64Indexed
        }
        SelectedInstructionKind::PackedLoad128Pair { .. } => {
            MachineSemanticKind::PackedLoad128Pair
        }
        SelectedInstructionKind::PackedStore128Pair { .. } => {
            MachineSemanticKind::PackedStore128Pair
        }
        SelectedInstructionKind::PackedMaterializeZero => {
            MachineSemanticKind::PackedMaterializeZero
        }
        SelectedInstructionKind::PackedFromGpr64ZeroExtend => {
            MachineSemanticKind::PackedFromGpr64ZeroExtend
        }
        SelectedInstructionKind::PackedBroadcastGpr { .. } => {
            MachineSemanticKind::PackedBroadcastGpr
        }
        SelectedInstructionKind::PackedToGpr64 => MachineSemanticKind::PackedToGpr64,
        SelectedInstructionKind::PackedHighToGpr64 => MachineSemanticKind::PackedHighToGpr64,
        SelectedInstructionKind::PackedLaneToGpr { .. } => MachineSemanticKind::PackedLaneToGpr,
        SelectedInstructionKind::PackedMovemaskU8x16Reg => {
            MachineSemanticKind::PackedMovemaskU8x16Reg
        }
        SelectedInstructionKind::PackedMovemaskU8x32Reg => {
            MachineSemanticKind::PackedMovemaskU8x32Reg
        }
        SelectedInstructionKind::PackedMovemaskU32x4Reg => {
            MachineSemanticKind::PackedMovemaskU32x4Reg
        }
        SelectedInstructionKind::PackedMovemaskU64x2Reg => {
            MachineSemanticKind::PackedMovemaskU64x2Reg
        }
        SelectedInstructionKind::Float64ToVector128 => MachineSemanticKind::Float64ToVector128,
        SelectedInstructionKind::Vector128ToFloat64 => MachineSemanticKind::Vector128ToFloat64,
        SelectedInstructionKind::MaterializeScalarFloatImmediate { .. } => {
            MachineSemanticKind::MaterializeScalarFloatImmediate
        }
        SelectedInstructionKind::PackedFromGpr64Pair => MachineSemanticKind::PackedFromGpr64Pair,
        SelectedInstructionKind::PackedAddI16x8Reg => MachineSemanticKind::PackedAddI16x8Reg,
        SelectedInstructionKind::PackedSubI16x8Reg => MachineSemanticKind::PackedSubI16x8Reg,
        SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. } => {
            MachineSemanticKind::PackedShiftRightArithmeticI16x8Reg
        }
        SelectedInstructionKind::PackedShuffleI16x8Reg { .. } => {
            MachineSemanticKind::PackedShuffleI16x8Reg
        }
        SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => {
            MachineSemanticKind::PackedWidenU8x8ToI16x8Reg
        }
        SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg => {
            MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg
        }
        SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
            MachineSemanticKind::PackedNarrowI16x8ToU8x8SaturatingReg
        }
        SelectedInstructionKind::PackedAddU8x16Reg => MachineSemanticKind::PackedAddU8x16Reg,
        SelectedInstructionKind::PackedMinI16x8Reg => MachineSemanticKind::PackedMinI16x8Reg,
        SelectedInstructionKind::PackedCmpGtI16x8Reg => MachineSemanticKind::PackedCmpGtI16x8Reg,
        SelectedInstructionKind::PackedBitAndI16x8Reg => MachineSemanticKind::PackedBitAndI16x8Reg,
        SelectedInstructionKind::PackedBitAndNotI16x8Reg => {
            MachineSemanticKind::PackedBitAndNotI16x8Reg
        }
        SelectedInstructionKind::PackedAddU32x4Reg => MachineSemanticKind::PackedAddU32x4Reg,
        SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg => {
            MachineSemanticKind::PackedUdotU8x16ToU32x4Reg
        }
        SelectedInstructionKind::PackedBitXorU64x2Reg => MachineSemanticKind::PackedBitXorU64x2Reg,
        SelectedInstructionKind::PackedClmulStepU64x2Reg => {
            MachineSemanticKind::PackedClmulStepU64x2Reg
        }
        SelectedInstructionKind::PackedClmulXorU64x2Reg => {
            MachineSemanticKind::PackedClmulXorU64x2Reg
        }
        SelectedInstructionKind::PackedAddF32x4Reg => MachineSemanticKind::PackedAddF32x4Reg,
        SelectedInstructionKind::ScalarFloatBinaryReg { .. } => {
            MachineSemanticKind::ScalarFloatBinaryReg
        }
        SelectedInstructionKind::ScalarFloatUnaryReg { .. } => {
            MachineSemanticKind::ScalarFloatUnaryReg
        }
        SelectedInstructionKind::ScalarFloatCompareReg { .. } => {
            MachineSemanticKind::ScalarFloatCompareReg
        }
        SelectedInstructionKind::ScalarFloatCompareFlags { .. } => {
            MachineSemanticKind::ScalarFloatCompareFlags
        }
        SelectedInstructionKind::SelectTransformedI64 { .. } | SelectedInstructionKind::SelectI64 { .. } => MachineSemanticKind::SelectI64,
        SelectedInstructionKind::CopyFloat64 => MachineSemanticKind::CopyFloat64,
        SelectedInstructionKind::PackedSubF32x4Reg => MachineSemanticKind::PackedSubF32x4Reg,
        SelectedInstructionKind::PackedMulF32x4Reg => MachineSemanticKind::PackedMulF32x4Reg,
        SelectedInstructionKind::PackedFmaF32x4Reg => MachineSemanticKind::PackedFmaF32x4Reg,
        SelectedInstructionKind::PackedFmaF64x2Reg => MachineSemanticKind::PackedFmaF64x2Reg,
        SelectedInstructionKind::PackedTableLookup2U8x16Reg => {
            MachineSemanticKind::PackedTableLookup2U8x16Reg
        }
        SelectedInstructionKind::PackedDifferenceReg { .. } => MachineSemanticKind::PackedDifferenceReg,
        SelectedInstructionKind::PackedAbsDiffI16x8Reg => {
            MachineSemanticKind::PackedAbsDiffI16x8Reg
        }
        SelectedInstructionKind::PackedBitSelectI16x8Reg => {
            MachineSemanticKind::PackedBitSelectI16x8Reg
        }
        SelectedInstructionKind::PackedMulI16x8Reg => MachineSemanticKind::PackedMulI16x8Reg,
        SelectedInstructionKind::PackedTblU8x16Reg => MachineSemanticKind::PackedTblU8x16Reg,
        SelectedInstructionKind::PackedSanitizeTblIndicesU8x16Reg => {
            MachineSemanticKind::PackedSanitizeTblIndicesU8x16Reg
        }
        SelectedInstructionKind::PackedTblU8x16RawReg => MachineSemanticKind::PackedTblU8x16RawReg,
        SelectedInstructionKind::PackedBitOrU8x16Reg => MachineSemanticKind::PackedBitOrU8x16Reg,
        SelectedInstructionKind::PackedCmpEqU8x16Reg => MachineSemanticKind::PackedCmpEqU8x16Reg,
        SelectedInstructionKind::PackedCmpGtI8x16Reg => MachineSemanticKind::PackedCmpGtI8x16Reg,
        SelectedInstructionKind::PackedBitAndU8x16Reg => MachineSemanticKind::PackedBitAndU8x16Reg,
        SelectedInstructionKind::PackedVexShiftLeftU32x4Reg { .. } | SelectedInstructionKind::PackedShiftLeftU32x4Reg { .. } => {
            MachineSemanticKind::PackedShiftLeftU32x4Reg
        }
        SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { .. } => {
            MachineSemanticKind::PackedShiftRightLogicalU32x4Reg
        }
        SelectedInstructionKind::PackedShiftLeftI16x8Reg { .. } => {
            MachineSemanticKind::PackedShiftLeftI16x8Reg
        }
        SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { .. } => {
            MachineSemanticKind::PackedShiftRightLogicalI16x8Reg
        }
        SelectedInstructionKind::PackedShiftLeftU64x2Reg { .. } => {
            MachineSemanticKind::PackedShiftLeftU64x2Reg
        }
        SelectedInstructionKind::PackedShiftRightLogicalU64x2Reg { .. } => {
            MachineSemanticKind::PackedShiftRightLogicalU64x2Reg
        }
        SelectedInstructionKind::PackedBitAndU32x4Reg => MachineSemanticKind::PackedBitAndU32x4Reg,
        SelectedInstructionKind::PackedBitAndNotU32x4Reg => {
            MachineSemanticKind::PackedBitAndNotU32x4Reg
        }
        SelectedInstructionKind::PackedBitXorU32x4Reg => MachineSemanticKind::PackedBitXorU32x4Reg,
        SelectedInstructionKind::PackedBitOrU32x4Reg => MachineSemanticKind::PackedBitOrU32x4Reg,
        SelectedInstructionKind::PackedSubU8x16Reg => MachineSemanticKind::PackedSubU8x16Reg,
        SelectedInstructionKind::PackedMinU8x16Reg => MachineSemanticKind::PackedMinU8x16Reg,
        SelectedInstructionKind::PackedMaxU8x16Reg => MachineSemanticKind::PackedMaxU8x16Reg,
        SelectedInstructionKind::PackedCmpEqU32x4Reg => MachineSemanticKind::PackedCmpEqU32x4Reg,
        SelectedInstructionKind::PackedCmpGtI32x4Reg => MachineSemanticKind::PackedCmpGtI32x4Reg,
        SelectedInstructionKind::PackedDivF32x4Reg => MachineSemanticKind::PackedDivF32x4Reg,
        SelectedInstructionKind::PackedAddF64x2Reg => MachineSemanticKind::PackedAddF64x2Reg,
        SelectedInstructionKind::PackedSubF64x2Reg => MachineSemanticKind::PackedSubF64x2Reg,
        SelectedInstructionKind::PackedMulF64x2Reg => MachineSemanticKind::PackedMulF64x2Reg,
        SelectedInstructionKind::PackedDivF64x2Reg => MachineSemanticKind::PackedDivF64x2Reg,
        SelectedInstructionKind::PackedMinF32x4Reg => MachineSemanticKind::PackedMinF32x4Reg,
        SelectedInstructionKind::PackedMaxF32x4Reg => MachineSemanticKind::PackedMaxF32x4Reg,
        SelectedInstructionKind::PackedMinF64x2Reg => MachineSemanticKind::PackedMinF64x2Reg,
        SelectedInstructionKind::PackedMaxF64x2Reg => MachineSemanticKind::PackedMaxF64x2Reg,
        SelectedInstructionKind::PackedNegF32x4Reg => MachineSemanticKind::PackedNegF32x4Reg,
        SelectedInstructionKind::PackedBitSelectF32x4Reg => {
            MachineSemanticKind::PackedBitSelectF32x4Reg
        }
        SelectedInstructionKind::PackedCmpEqF32x4Reg => MachineSemanticKind::PackedCmpEqF32x4Reg,
        SelectedInstructionKind::PackedCmpLtF32x4Reg => MachineSemanticKind::PackedCmpLtF32x4Reg,
        SelectedInstructionKind::PackedCmpLeF32x4Reg => MachineSemanticKind::PackedCmpLeF32x4Reg,
        SelectedInstructionKind::PackedCmpEqF64x2Reg => MachineSemanticKind::PackedCmpEqF64x2Reg,
        SelectedInstructionKind::PackedCmpLtF64x2Reg => MachineSemanticKind::PackedCmpLtF64x2Reg,
        SelectedInstructionKind::PackedCmpLeF64x2Reg => MachineSemanticKind::PackedCmpLeF64x2Reg,
        SelectedInstructionKind::PackedMulHighI16x8Reg => {
            MachineSemanticKind::PackedMulHighI16x8Reg
        }
        SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg => {
            MachineSemanticKind::PackedMulHighRoundScaleI16x8Reg
        }
        SelectedInstructionKind::PackedMulHighRoundScaleI16x8RawReg => {
            MachineSemanticKind::PackedMulHighRoundScaleI16x8RawReg
        }
        SelectedInstructionKind::PackedAddU64x2Reg => MachineSemanticKind::PackedAddU64x2Reg,
        SelectedInstructionKind::PackedSubU64x2Reg => MachineSemanticKind::PackedSubU64x2Reg,
        SelectedInstructionKind::PackedMaxI16x8Reg => MachineSemanticKind::PackedMaxI16x8Reg,
        SelectedInstructionKind::PackedCmpEqI16x8Reg => MachineSemanticKind::PackedCmpEqI16x8Reg,
        SelectedInstructionKind::PackedSaturatingAddU8x16Reg => {
            MachineSemanticKind::PackedSaturatingAddU8x16Reg
        }
        SelectedInstructionKind::PackedSaturatingSubU8x16Reg => {
            MachineSemanticKind::PackedSaturatingSubU8x16Reg
        }
        SelectedInstructionKind::PackedSaturatingAddI8x16Reg => {
            MachineSemanticKind::PackedSaturatingAddI8x16Reg
        }
        SelectedInstructionKind::PackedSaturatingSubI8x16Reg => {
            MachineSemanticKind::PackedSaturatingSubI8x16Reg
        }
        SelectedInstructionKind::PackedSaturatingAddI16x8Reg => {
            MachineSemanticKind::PackedSaturatingAddI16x8Reg
        }
        SelectedInstructionKind::PackedSaturatingSubI16x8Reg => {
            MachineSemanticKind::PackedSaturatingSubI16x8Reg
        }
        SelectedInstructionKind::PackedSaturatingAddU16x8Reg => {
            MachineSemanticKind::PackedSaturatingAddU16x8Reg
        }
        SelectedInstructionKind::PackedSaturatingSubU16x8Reg => {
            MachineSemanticKind::PackedSaturatingSubU16x8Reg
        }
        SelectedInstructionKind::PackedMinI8x16Reg => MachineSemanticKind::PackedMinI8x16Reg,
        SelectedInstructionKind::PackedMaxI8x16Reg => MachineSemanticKind::PackedMaxI8x16Reg,
        SelectedInstructionKind::PackedMinU16x8Reg => MachineSemanticKind::PackedMinU16x8Reg,
        SelectedInstructionKind::PackedMaxU16x8Reg => MachineSemanticKind::PackedMaxU16x8Reg,
        SelectedInstructionKind::PackedMinI32x4Reg => MachineSemanticKind::PackedMinI32x4Reg,
        SelectedInstructionKind::PackedMaxI32x4Reg => MachineSemanticKind::PackedMaxI32x4Reg,
        SelectedInstructionKind::PackedMinU32x4Reg => MachineSemanticKind::PackedMinU32x4Reg,
        SelectedInstructionKind::PackedMaxU32x4Reg => MachineSemanticKind::PackedMaxU32x4Reg,
        SelectedInstructionKind::PackedAvgU8x16Reg => MachineSemanticKind::PackedAvgU8x16Reg,
        SelectedInstructionKind::PackedAvgU16x8Reg => MachineSemanticKind::PackedAvgU16x8Reg,
        SelectedInstructionKind::PackedMulHighU16x8Reg => {
            MachineSemanticKind::PackedMulHighU16x8Reg
        }
        SelectedInstructionKind::PackedMulAddWordsToI32x4Reg => {
            MachineSemanticKind::PackedMulAddWordsToI32x4Reg
        }
        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg => {
            MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8Reg
        }
        SelectedInstructionKind::PackedCmpEqU64x2Reg => MachineSemanticKind::PackedCmpEqU64x2Reg,
        SelectedInstructionKind::PackedCmpGtI64x2Reg => MachineSemanticKind::PackedCmpGtI64x2Reg,
        SelectedInstructionKind::PackedMulI32x4Reg => MachineSemanticKind::PackedMulI32x4Reg,
        SelectedInstructionKind::PackedVexShiftRightArithmeticI32x4Reg { .. } | SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. } => {
            MachineSemanticKind::PackedShiftRightArithmeticI32x4Reg
        }
        SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg => {
            MachineSemanticKind::PackedWidenI16x4ToI32x4Reg
        }
        SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg => {
            MachineSemanticKind::PackedNarrowI32x4ToI16x4SaturatingReg
        }
        SelectedInstructionKind::PackedNarrowI32x4ToI16x4WrappingReg => {
            MachineSemanticKind::PackedNarrowI32x4ToI16x4WrappingReg
        }
        SelectedInstructionKind::PackedSubI32x4Reg => MachineSemanticKind::PackedSubI32x4Reg,
        SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => {
            MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg
        }
        SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
            MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        }
        SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg => {
            MachineSemanticKind::PackedWidenDupU8x4ToI16x8Reg
        }
        SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { .. } => {
            MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4Reg
        }
        SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg => {
            MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg
        }
        SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => {
            MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg
        }
        SelectedInstructionKind::PackedAbsI16x8Reg => MachineSemanticKind::PackedAbsI16x8Reg,
        SelectedInstructionKind::PackedAbsI8x16Reg => MachineSemanticKind::PackedAbsI8x16Reg,
        SelectedInstructionKind::PackedAbsI32x4Reg => MachineSemanticKind::PackedAbsI32x4Reg,
        SelectedInstructionKind::PackedShiftLeftBytesU8x16Reg { .. } => {
            MachineSemanticKind::PackedShiftLeftBytesU8x16Reg
        }
        SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { .. } => {
            MachineSemanticKind::PackedShiftRightBytesU8x16Reg
        }
        SelectedInstructionKind::PackedShuffleU32x4Reg { .. } => {
            MachineSemanticKind::PackedShuffleU32x4Reg
        }
        SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { .. } => {
            MachineSemanticKind::PackedAlignRightBytesU8x16Reg
        }
        SelectedInstructionKind::PackedSqrtF32x4Reg => MachineSemanticKind::PackedSqrtF32x4Reg,
        SelectedInstructionKind::PackedSqrtF64x2Reg => MachineSemanticKind::PackedSqrtF64x2Reg,
        SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg => {
            MachineSemanticKind::PackedConvertI32x4ToF32x4Reg
        }
        SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg => {
            MachineSemanticKind::PackedConvertF16x4ToF32x4Reg
        }
        SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg => {
            MachineSemanticKind::PackedConvertF32x4ToF16x4Reg
        }
        SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg => {
            MachineSemanticKind::PackedConvertF32x4ToI32x4SaturatingReg
        }
        SelectedInstructionKind::PackedMulAddI32x4Reg => MachineSemanticKind::PackedMulAddI32x4Reg,
        SelectedInstructionKind::PackedMulSubI32x4Reg => MachineSemanticKind::PackedMulSubI32x4Reg,
        SelectedInstructionKind::PackedMulAddI16x8Reg => MachineSemanticKind::PackedMulAddI16x8Reg,
        SelectedInstructionKind::PackedMulSubI16x8Reg => MachineSemanticKind::PackedMulSubI16x8Reg,
        SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. } => {
            MachineSemanticKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg
        }
        SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
            ..
        } => MachineSemanticKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
        SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
            ..
        } => MachineSemanticKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
        SelectedInstructionKind::PackedCopy128Reg => MachineSemanticKind::PackedCopy128Reg,
        SelectedInstructionKind::VZeroUpper => MachineSemanticKind::VZeroUpper,
        SelectedInstructionKind::PackedLoad512 { .. } | SelectedInstructionKind::PackedLoadInteger512 { .. } => MachineSemanticKind::PackedLoad512,
        SelectedInstructionKind::PackedLoad256 { .. } => MachineSemanticKind::PackedLoad256,
        SelectedInstructionKind::PackedBroadcastLoad64To256 { .. } => {
            MachineSemanticKind::PackedBroadcastLoad64To256
        }
        SelectedInstructionKind::PackedBroadcastLoad128To256 { .. } => {
            MachineSemanticKind::PackedBroadcastLoad128To256
        }
        SelectedInstructionKind::PackedExtractLow128Of256Reg => {
            MachineSemanticKind::PackedExtractLow128Of256Reg
        }
        SelectedInstructionKind::PackedExtractHigh128Of256Reg => {
            MachineSemanticKind::PackedExtractHigh128Of256Reg
        }
        SelectedInstructionKind::PackedStore512 { .. } | SelectedInstructionKind::PackedStoreInteger512 { .. } => MachineSemanticKind::PackedStore512,
        SelectedInstructionKind::PackedStore256 { .. } => MachineSemanticKind::PackedStore256,
        SelectedInstructionKind::PackedCopy512Reg => MachineSemanticKind::PackedCopy512Reg,
        SelectedInstructionKind::PackedCopy256Reg => MachineSemanticKind::PackedCopy256Reg,
        SelectedInstructionKind::PackedMaterializeZero256 => {
            MachineSemanticKind::PackedMaterializeZero256
        }
        SelectedInstructionKind::PackedMaterializeZero512 => {
            MachineSemanticKind::PackedMaterializeZero512
        }
        SelectedInstructionKind::PackedBroadcastGpr256 { .. } => {
            MachineSemanticKind::PackedBroadcastGpr256
        }
        SelectedInstructionKind::PackedSplatF32x8Reg => MachineSemanticKind::PackedSplatF32x8Reg,
        SelectedInstructionKind::PackedAddF32x8Reg => MachineSemanticKind::PackedAddF32x8Reg,
        SelectedInstructionKind::PackedSubF32x8Reg => MachineSemanticKind::PackedSubF32x8Reg,
        SelectedInstructionKind::PackedMulF32x8Reg => MachineSemanticKind::PackedMulF32x8Reg,
        SelectedInstructionKind::PackedFmaF32x8Reg => MachineSemanticKind::PackedFmaF32x8Reg,
        SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { .. } => MachineSemanticKind::PackedSdotAddI8x32ToI32x8Reg,
        SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg => MachineSemanticKind::PackedUsdotAddU8I8x32ToI32x8Reg,
        SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. } => MachineSemanticKind::PackedAvxVnniDotAddU8I8x32Reg,
        SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg => MachineSemanticKind::PackedConvertF16x8ToF32x8Reg,
        SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg => MachineSemanticKind::PackedConvertF32x8ToF16x8Reg,
        SelectedInstructionKind::PackedHsumF32x8ToF32Reg => {
            MachineSemanticKind::PackedHsumF32x8ToF32Reg
        }
        SelectedInstructionKind::PackedAddI16x16Reg => MachineSemanticKind::PackedAddI16x16Reg,
        SelectedInstructionKind::PackedSubI16x16Reg => MachineSemanticKind::PackedSubI16x16Reg,
        SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg => {
            MachineSemanticKind::PackedMaddI16x16ToI32x8Reg
        }
        SelectedInstructionKind::PackedAddI32x8Reg => MachineSemanticKind::PackedAddI32x8Reg,
        SelectedInstructionKind::PackedSubI32x8Reg => MachineSemanticKind::PackedSubI32x8Reg,
        SelectedInstructionKind::PackedMulI32x8Reg => MachineSemanticKind::PackedMulI32x8Reg,
        SelectedInstructionKind::PackedPackI32x8ToI16x16Reg => {
            MachineSemanticKind::PackedPackI32x8ToI16x16Reg
        }
        SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg => {
            MachineSemanticKind::PackedNarrowI16x16ToU8x32Reg
        }
        SelectedInstructionKind::PackedSraI16x16Reg { .. } => {
            MachineSemanticKind::PackedSraI16x16Reg
        }
        SelectedInstructionKind::PackedSraI32x8Reg { .. } => MachineSemanticKind::PackedSraI32x8Reg,
        SelectedInstructionKind::PackedSllI32x8Reg { .. } => MachineSemanticKind::PackedSllI32x8Reg,
        SelectedInstructionKind::PackedMinI32x8Reg => MachineSemanticKind::PackedMinI32x8Reg,
        SelectedInstructionKind::PackedMaxI32x8Reg => MachineSemanticKind::PackedMaxI32x8Reg,
        SelectedInstructionKind::PackedSrlI32x8Reg { .. } => MachineSemanticKind::PackedSrlI32x8Reg,
        SelectedInstructionKind::PackedPermuteVarI32x8Reg => {
            MachineSemanticKind::PackedPermuteVarI32x8Reg
        }
        SelectedInstructionKind::PackedMinI16x16Reg => MachineSemanticKind::PackedMinI16x16Reg,
        SelectedInstructionKind::PackedMaxI16x16Reg => MachineSemanticKind::PackedMaxI16x16Reg,
        SelectedInstructionKind::PackedCmpGtI16x16Reg => MachineSemanticKind::PackedCmpGtI16x16Reg,
        SelectedInstructionKind::PackedCmpF32x8Reg { .. } => {
            MachineSemanticKind::PackedCmpF32x8Reg
        }
        SelectedInstructionKind::PackedAndNotU8x32Reg => MachineSemanticKind::PackedAndNotU8x32Reg,
        SelectedInstructionKind::PackedAbsDiffI16x16Reg => {
            MachineSemanticKind::PackedAbsDiffI16x16Reg
        }
        SelectedInstructionKind::PackedSllI16x16Reg { .. } => {
            MachineSemanticKind::PackedSllI16x16Reg
        }
        SelectedInstructionKind::PackedSrlI16x16Reg { .. } => {
            MachineSemanticKind::PackedSrlI16x16Reg
        }
        SelectedInstructionKind::PackedMinF32x8Reg => MachineSemanticKind::PackedMinF32x8Reg,
        SelectedInstructionKind::PackedMaxF32x8Reg => MachineSemanticKind::PackedMaxF32x8Reg,
        SelectedInstructionKind::PackedConvertF32x8ToI32x8SaturatingReg => {
            MachineSemanticKind::PackedConvertF32x8ToI32x8SaturatingReg
        }
        SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg => {
            MachineSemanticKind::PackedConvertI32x8ToF32x8Reg
        }
        SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg => {
            MachineSemanticKind::PackedWidenU8x16ToI16x16Reg
        }
        SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg => {
            MachineSemanticKind::PackedWidenI16x8ToI32x8Reg
        }
        SelectedInstructionKind::PackedAddU8x32Reg => MachineSemanticKind::PackedAddU8x32Reg,
        SelectedInstructionKind::PackedSubU8x32Reg => MachineSemanticKind::PackedSubU8x32Reg,
        SelectedInstructionKind::PackedSaturatingAddU8x32Reg => {
            MachineSemanticKind::PackedSaturatingAddU8x32Reg
        }
        SelectedInstructionKind::PackedSaturatingAddI16x16Reg => {
            MachineSemanticKind::PackedSaturatingAddI16x16Reg
        }
        SelectedInstructionKind::PackedSaturatingSubU8x32Reg => {
            MachineSemanticKind::PackedSaturatingSubU8x32Reg
        }
        SelectedInstructionKind::PackedSaturatingSubI16x16Reg => {
            MachineSemanticKind::PackedSaturatingSubI16x16Reg
        }
        SelectedInstructionKind::PackedXorU8x32Reg => MachineSemanticKind::PackedXorU8x32Reg,
        SelectedInstructionKind::PackedAndU8x32Reg => MachineSemanticKind::PackedAndU8x32Reg,
        SelectedInstructionKind::PackedOrU8x32Reg => MachineSemanticKind::PackedOrU8x32Reg,
        SelectedInstructionKind::PackedSaturatingAddI8x32Reg => MachineSemanticKind::PackedSaturatingAddI8x32Reg,
        SelectedInstructionKind::PackedSaturatingAddU16x16Reg => MachineSemanticKind::PackedSaturatingAddU16x16Reg,
        SelectedInstructionKind::PackedSaturatingSubU16x16Reg => MachineSemanticKind::PackedSaturatingSubU16x16Reg,
        SelectedInstructionKind::PackedCmpEqI16x16Reg => MachineSemanticKind::PackedCmpEqI16x16Reg,
        SelectedInstructionKind::PackedAddI64x4Reg => MachineSemanticKind::PackedAddI64x4Reg,
        SelectedInstructionKind::PackedSubI64x4Reg => MachineSemanticKind::PackedSubI64x4Reg,
        SelectedInstructionKind::PackedCmpEqI64x4Reg => MachineSemanticKind::PackedCmpEqI64x4Reg,
        SelectedInstructionKind::PackedCmpGtI64x4Reg => MachineSemanticKind::PackedCmpGtI64x4Reg,
        SelectedInstructionKind::PackedSaturatingSubI8x32Reg => MachineSemanticKind::PackedSaturatingSubI8x32Reg,
        SelectedInstructionKind::PackedMinI8x32Reg => MachineSemanticKind::PackedMinI8x32Reg,
        SelectedInstructionKind::PackedMaxI8x32Reg => MachineSemanticKind::PackedMaxI8x32Reg,
        SelectedInstructionKind::PackedCmpGtI8x32Reg => MachineSemanticKind::PackedCmpGtI8x32Reg,
        SelectedInstructionKind::PackedMinU8x32Reg => MachineSemanticKind::PackedMinU8x32Reg,
        SelectedInstructionKind::PackedShuffleBytesU8x32Reg => MachineSemanticKind::PackedShuffleBytesU8x32Reg,
        SelectedInstructionKind::PackedMaxU8x32Reg => MachineSemanticKind::PackedMaxU8x32Reg,
        SelectedInstructionKind::PackedEqualU8x32Reg => MachineSemanticKind::PackedEqualU8x32Reg,
        SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg => {
            MachineSemanticKind::PackedUnpackLowWordsI16x16Reg
        }
        SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg => {
            MachineSemanticKind::PackedUnpackHighWordsI16x16Reg
        }
        SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg => {
            MachineSemanticKind::PackedPackInLanesI32x8ToI16x16Reg
        }
        SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg => {
            MachineSemanticKind::PackedUnpackLowDoublewordsI16x16Reg
        }
        SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg => {
            MachineSemanticKind::PackedUnpackHighDoublewordsI16x16Reg
        }
        SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg => {
            MachineSemanticKind::PackedUnpackLowQuadwordsI16x16Reg
        }
        SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg => {
            MachineSemanticKind::PackedUnpackHighQuadwordsI16x16Reg
        }
        SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg => {
            MachineSemanticKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
        }
        SelectedInstructionKind::PackedBlendHalvesI256Reg => {
            MachineSemanticKind::PackedBlendHalvesI256Reg
        }
        SelectedInstructionKind::PackedInsertHigh128Of256Reg => {
            MachineSemanticKind::PackedInsertHigh128Of256Reg
        }
        SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg => {
            MachineSemanticKind::PackedWidenLowInLanesU8x32Reg
        }
        SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg => {
            MachineSemanticKind::PackedWidenHighInLanesU8x32Reg
        }
        SelectedInstructionKind::PackedMulI16x16Reg => MachineSemanticKind::PackedMulI16x16Reg,
        SelectedInstructionKind::PackedMulHighI16x16Reg => {
            MachineSemanticKind::PackedMulHighI16x16Reg
        }
        SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg => {
            MachineSemanticKind::PackedMulHighRoundScaleI16x16Reg
        }
        SelectedInstructionKind::PackedMulHighRoundScaleI16x16RawReg => {
            MachineSemanticKind::PackedMulHighRoundScaleI16x16RawReg
        }
        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg => {
            MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x16Reg
        }
        SelectedInstructionKind::PackedAlignRightBytesU8x32Reg { .. } => {
            MachineSemanticKind::PackedAlignRightBytesU8x32Reg
        }
        SelectedInstructionKind::PackedPermute2x128I16x16Reg { .. } => {
            MachineSemanticKind::PackedPermute2x128I16x16Reg
        }
        SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg => {
            MachineSemanticKind::PackedWidenU8x8ToI32x8Reg
        }
        SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg => {
            MachineSemanticKind::PackedUnpackLowBytesU8x32Reg
        }
        SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg => {
            MachineSemanticKind::PackedUnpackHighBytesU8x32Reg
        }
        SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg => {
            MachineSemanticKind::PackedUnpackLowBytesU8x16Reg
        }
        SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg => {
            MachineSemanticKind::PackedUnpackHighBytesU8x16Reg
        }
        SelectedInstructionKind::PackedConcatU8x8Reg => MachineSemanticKind::PackedConcatU8x8Reg,
        SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg => {
            MachineSemanticKind::PackedWidenAddU8x8ToI16x8Reg
        }
        SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg => {
            MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8Reg
        }
        SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg => {
            MachineSemanticKind::PackedWidenMulU8x8ToU16x8Reg
        }
        SelectedInstructionKind::PackedWidenMulHighU8x16ToU16x8Reg => {
            MachineSemanticKind::PackedWidenMulHighU8x16ToU16x8Reg
        }
        SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg => {
            MachineSemanticKind::PackedWidenMulAddU8x8ToU16x8Reg
        }
        SelectedInstructionKind::PackedWidenMulAddHighU8x16ToU16x8Reg => {
            MachineSemanticKind::PackedWidenMulAddHighU8x16ToU16x8Reg
        }
        SelectedInstructionKind::PackedWidenMulI16x4ToI32x4Reg => {
            MachineSemanticKind::PackedWidenMulI16x4ToI32x4Reg
        }
        SelectedInstructionKind::PackedWidenMulHighI16x8ToI32x4Reg => {
            MachineSemanticKind::PackedWidenMulHighI16x8ToI32x4Reg
        }
        SelectedInstructionKind::PackedWidenMulAddI16x4ToI32x4Reg => {
            MachineSemanticKind::PackedWidenMulAddI16x4ToI32x4Reg
        }
        SelectedInstructionKind::PackedWidenMulAddHighI16x8ToI32x4Reg => {
            MachineSemanticKind::PackedWidenMulAddHighI16x8ToI32x4Reg
        }
        SelectedInstructionKind::PackedWidenMulI32x2ToI64x2Reg => MachineSemanticKind::PackedWidenMulI32x2ToI64x2Reg,
        SelectedInstructionKind::PackedWidenMulHighI32x4ToI64x2Reg => MachineSemanticKind::PackedWidenMulHighI32x4ToI64x2Reg,
        SelectedInstructionKind::PackedWidenMulU32x2ToU64x2Reg => MachineSemanticKind::PackedWidenMulU32x2ToU64x2Reg,
        SelectedInstructionKind::PackedWidenMulHighU32x4ToU64x2Reg => MachineSemanticKind::PackedWidenMulHighU32x4ToU64x2Reg,
        SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg => MachineSemanticKind::PackedWidenMulAddI32x2ToI64x2Reg,
        SelectedInstructionKind::PackedWidenMulAddHighI32x4ToI64x2Reg => MachineSemanticKind::PackedWidenMulAddHighI32x4ToI64x2Reg,
        SelectedInstructionKind::PackedWidenMulAddU32x2ToU64x2Reg => MachineSemanticKind::PackedWidenMulAddU32x2ToU64x2Reg,
        SelectedInstructionKind::PackedWidenMulAddHighU32x4ToU64x2Reg => MachineSemanticKind::PackedWidenMulAddHighU32x4ToU64x2Reg,
        SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg => {
            MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg
        }
        SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg => {
            MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg
        }
        SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg => {
            MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4Reg
        }
        SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg {
            ..
        } => MachineSemanticKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
        SelectedInstructionKind::PackedCmpGeU16x8Reg => MachineSemanticKind::PackedCmpGeU16x8Reg,
        SelectedInstructionKind::PackedCmpGtU16x8Reg => MachineSemanticKind::PackedCmpGtU16x8Reg,
        SelectedInstructionKind::PackedSubHalvingU16x8Reg => {
            MachineSemanticKind::PackedSubHalvingU16x8Reg
        }
        SelectedInstructionKind::PackedShiftLanesI16x8Reg => {
            MachineSemanticKind::PackedShiftLanesI16x8Reg
        }
        SelectedInstructionKind::PackedShiftLanesU16x8Reg => {
            MachineSemanticKind::PackedShiftLanesU16x8Reg
        }
        SelectedInstructionKind::PackedVexShiftLeftUniformI16x8Reg => MachineSemanticKind::PackedVexShiftLeftUniformI16x8Reg,
        SelectedInstructionKind::PackedShiftLeftUniformI16x8Reg => {
            MachineSemanticKind::PackedShiftLeftUniformI16x8Reg
        }
        SelectedInstructionKind::PackedSseBinary128Reg { .. } => MachineSemanticKind::PackedSseBinary128Reg,
        SelectedInstructionKind::PackedSseUnary128Reg { .. } => MachineSemanticKind::PackedSseUnary128Reg,
        SelectedInstructionKind::PackedSseMaterializeZero => MachineSemanticKind::PackedSseMaterializeZero,
        SelectedInstructionKind::PackedSadU8x32Reg => MachineSemanticKind::PackedSadU8x32Reg,
        SelectedInstructionKind::PackedAbsI8x32Reg => MachineSemanticKind::PackedAbsI8x32Reg,
        SelectedInstructionKind::PackedAbsI16x16Reg => MachineSemanticKind::PackedAbsI16x16Reg,
        SelectedInstructionKind::PackedAbsI32x8Reg => MachineSemanticKind::PackedAbsI32x8Reg,
        SelectedInstructionKind::PackedMinU16x16Reg => MachineSemanticKind::PackedMinU16x16Reg,
        SelectedInstructionKind::PackedMaxU16x16Reg => MachineSemanticKind::PackedMaxU16x16Reg,
        SelectedInstructionKind::PackedMinU32x8Reg => MachineSemanticKind::PackedMinU32x8Reg,
        SelectedInstructionKind::PackedMaxU32x8Reg => MachineSemanticKind::PackedMaxU32x8Reg,
        SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
            ..
        } => MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
        SelectedInstructionKind::PackedAbsF32x4Reg => MachineSemanticKind::PackedAbsF32x4Reg,
        SelectedInstructionKind::PackedAbsF64x2Reg => MachineSemanticKind::PackedAbsF64x2Reg,
        SelectedInstructionKind::PackedNegF64x2Reg => MachineSemanticKind::PackedNegF64x2Reg,
        SelectedInstructionKind::PackedReduceIntReg { .. } => {
            MachineSemanticKind::PackedReduceIntReg
        }
        SelectedInstructionKind::PackedReduceFloatReg { .. } => {
            MachineSemanticKind::PackedReduceFloatReg
        }
        SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { .. } => {
            MachineSemanticKind::PackedShuffleGeneralI16x8Reg
        }
        SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs => {
            MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
        }
        SelectedInstructionKind::PackedInterleave3U8x16RegsToMem => {
            MachineSemanticKind::PackedInterleave3U8x16RegsToMem
        }
        SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs => {
            MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs
        }
        SelectedInstructionKind::PackedInterleave4U8x16RegsToMem => {
            MachineSemanticKind::PackedInterleave4U8x16RegsToMem
        }
        SelectedInstructionKind::PackedInterleave4U8x8RegsToMem => {
            MachineSemanticKind::PackedInterleave4U8x8RegsToMem
        }
        SelectedInstructionKind::CopyBytes => MachineSemanticKind::CopyBytes,
        SelectedInstructionKind::VectorCopyBytes => MachineSemanticKind::VectorCopyBytes,
        SelectedInstructionKind::StreamingCopy => MachineSemanticKind::StreamingCopy,
        SelectedInstructionKind::LoadEncodedScalar => MachineSemanticKind::LoadEncodedScalar,
        SelectedInstructionKind::StoreEncodedScalar => MachineSemanticKind::StoreEncodedScalar,
        SelectedInstructionKind::ZeroBytes => MachineSemanticKind::ZeroBytes,
        SelectedInstructionKind::VectorZeroBytes => MachineSemanticKind::VectorZeroBytes,
        SelectedInstructionKind::ScanByteSequence { .. } => MachineSemanticKind::ScanByteSequence,
        SelectedInstructionKind::Store { .. } => MachineSemanticKind::Store,
        SelectedInstructionKind::AddressOffset { .. } => MachineSemanticKind::AddressOffset,
        SelectedInstructionKind::Store64 { .. } => MachineSemanticKind::Store64,
        SelectedInstructionKind::FrameAddress { .. } => MachineSemanticKind::FrameAddress,
        SelectedInstructionKind::ImageAddress { .. } => MachineSemanticKind::ImageAddress,
        SelectedInstructionKind::CallUnit { .. } => MachineSemanticKind::CallUnit,
        SelectedInstructionKind::NormalizedForeignCall { .. } => {
            MachineSemanticKind::NormalizedForeignCall
        }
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
