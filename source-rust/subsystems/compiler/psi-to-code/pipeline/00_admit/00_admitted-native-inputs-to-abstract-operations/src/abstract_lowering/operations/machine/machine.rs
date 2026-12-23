// Mechanism:
// We lower a single `TerminalMachine` into an `AbstractFunction`. Before
// walking blocks, we precompute the per-machine lookup tables that individual
// operation lowerers need: a `BlockTable` for terminator targets, a dense
// `ValueTypeTable` covering machine parameters, scalar results, block
// parameters, and operation results, side lists of `ByteSequenceLiteral` and
// `TrivialAffineLocal` places, and `AtomicStorageTypes` derived from the
// module's structural type declarations. Each block is then lowered in order
// through `operation::lower_operation` followed by `terminator::lower_terminator`,
// and finally `assembly_adjacency::physical_blocks` folds any required-adjacent
// assembly block chain into a single physical block.
//
// Scope boundary:
// We lower one machine at a time without cross-machine inlining or post-lowering
// CFG transforms; loop hoisting and loop fusion run later at the `operations`
// module level on the completed `AbstractFunction`.

use super::{BlockTable, LoweredAffineLocal, StructuralLiteral, ValueTypeTable};
use crate::abstract_lowering::operations::LoweringError;
#[path = "operation/operation.rs"]
mod operation;
mod terminator;
use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractParameter,
};
use operation::lower_operation;
use semantic_vocabulary::StructuralPlaceKind;
use terminal_psi::{StructuralTypeDeclaration, TerminalMachine};
use terminator::lower_terminator;

pub(super) fn lower_machine(
    module: &terminal_psi::TerminalModule,
    machine: &TerminalMachine,
    structural_types: &[StructuralTypeDeclaration],
    inhabitation: &std::sync::OnceLock<Option<terminal_semantics::inhabitation::Inhabitation>>,
    scalar_applications: Option<&psi_scalar_applications::ScalarApplicationValues>,
    packages: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<AbstractFunction, LoweringError> {
    let result = machine.result.scalar();
    let blocks = BlockTable::from_blocks(&machine.blocks);
    let mut lowered_blocks = Vec::with_capacity(machine.blocks.len());
    let scalar_value_capacity = machine.parameters.len()
        + usize::from(result.is_some())
        + machine
            .blocks
            .iter()
            .map(|block| block.parameters.len() + block.operations.len())
            .sum::<usize>();
    let mut value_type_rows = Vec::with_capacity(scalar_value_capacity);
    for value in machine
        .parameters
        .iter()
        .chain(result.iter())
        .chain(machine.block_parameters())
        .chain(machine.blocks.iter().flat_map(|block| {
            block
                .operations
                .iter()
                .filter_map(|operation| operation.result.scalar_ref())
        }))
    {
        value_type_rows.push((value.id, value.scalar_type));
    }
    let value_types = ValueTypeTable::from_rows(value_type_rows);
    let mut byte_sequence_literals = Vec::new();
    let mut unit_affine_locals = Vec::new();
    for place in &machine.structural_places {
        match place.kind {
            StructuralPlaceKind::ByteSequenceLiteral {
                declaration_ordinal,
                structural_type,
            } => byte_sequence_literals.push((place, declaration_ordinal, structural_type)),
            StructuralPlaceKind::TrivialAffineLocal {
                declaration_ordinal,
                structural_type,
                ..
            } => unit_affine_locals.push((place, declaration_ordinal, structural_type)),
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ProviderAttachment { .. } => {}
        }
    }
    let mut lowered_unit_affine_locals = Vec::new();
    let mut return_sources = None;
    let storage_types = abstract_operations::atomic::AtomicStorageTypes::new(structural_types);

    for block in &machine.blocks {
        let mut operations = Vec::with_capacity(block.operations.len() + 1);
        for operation in &block.operations {
            lower_operation(
                operation,
                block,
                machine,
                module,
                packages,
                &storage_types,
                scalar_applications,
                &module.access.access_view_plans,
                &value_types,
                &byte_sequence_literals,
                &unit_affine_locals,
                &mut lowered_unit_affine_locals,
                &mut operations,
            )?;
        }
        lower_terminator(
            module,
            block,
            machine,
            &blocks,
            result,
            structural_types,
            inhabitation,
            &mut return_sources,
            &mut operations,
        )?;
        lowered_blocks.push(AbstractBlock {
            block: block.id,
            structural_parameters: block.structural_parameters.clone(),
            parameters: block
                .parameters
                .iter()
                .map(|parameter| AbstractParameter {
                    value: parameter.id,
                    scalar_type: parameter.scalar_type,
                })
                .collect(),
            operations,
        });
    }

    let lowered_blocks = super::assembly_adjacency::physical_blocks(machine, lowered_blocks)?;
    let mut function = AbstractFunction {
        machine: machine.id,
        attachment: machine.attachment,
        entry: machine.entry,
        parameters: machine
            .parameters
            .iter()
            .map(|parameter| AbstractParameter {
                value: parameter.id,
                scalar_type: parameter.scalar_type,
            })
            .collect(),
        structural_parameters: machine.structural_parameters.clone(),
        result: match &machine.result {
            terminal_psi::TerminalMachineResult::Unit => AbstractFunctionResult::Unit,
            terminal_psi::TerminalMachineResult::Scalar(result) => {
                AbstractFunctionResult::Scalar((*result).into())
            }
            terminal_psi::TerminalMachineResult::Structural(result) => {
                AbstractFunctionResult::Structural(result.clone())
            }
        },
        entry_claims: machine.entry_claims.clone(),
        block_entry_claims: machine.block_entry_claims.clone(),
        published_service_ceiling: machine.published_service_ceiling.clone(),
        blocks: lowered_blocks,
        place_facts: Vec::new(),
        inlined_origins: abstract_operations::InlinedProvenanceOrigins::default(),
    };
    function.place_facts =
        abstract_operations::compute_function_place_facts(&function, structural_types);
    Ok(function)
}
