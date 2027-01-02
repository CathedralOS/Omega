// Mechanism:
// We lower a single `TerminalMachine` into an `AbstractFunction`. Before
// walking blocks, we precompute the per-machine lookup tables that individual
// operation lowerers need: a recycled
// `ValueTypeTable` covering machine parameters, scalar results, block
// parameters, and operation results, side lists of `ByteSequenceLiteral` and
// `TrivialAffineLocal` places, and prepared atomic events. Each block is then lowered in order
// through `operation::lower_operation` followed by `terminator::lower_terminator`,
// and finally `assembly_adjacency::physical_blocks` folds any required-adjacent
// assembly block chain into a single physical block.
//
// Scope boundary:
// We lower one machine at a time without cross-machine inlining or post-lowering
// CFG transforms; loop hoisting and loop fusion run later at the `operations`
// module level on the completed `AbstractFunction`.

use super::{LoweredAffineLocal, StructuralLiteral, ValueTypeTable};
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

#[derive(Default)]
pub(super) struct MachineLoweringScratch<'module> {
    byte_sequence_literals: Vec<StructuralLiteral<'module>>,
    unit_affine_locals: Vec<StructuralLiteral<'module>>,
    lowered_unit_affine_locals: Vec<LoweredAffineLocal>,
    place_facts: abstract_operations::PlaceFactsScratch,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_machine<'module>(
    module: &'module terminal_psi::TerminalModule,
    machine: &'module TerminalMachine,
    live_blocks: Option<&native_execution_scope::live_blocks::LiveBlocks>,
    structural_types: &[StructuralTypeDeclaration],
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    atomics: &mut crate::abstract_lowering::operations::storage::atomic_events::PreparedEvents,
    place_type_table: &abstract_operations::PlaceTypeClassificationTable,
    inhabitation: &std::sync::OnceLock<Option<terminal_semantics::inhabitation::Inhabitation>>,
    scalar_applications: Option<&psi_scalar_applications::ScalarApplicationValues>,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    value_types: &ValueTypeTable,
    scratch: &mut MachineLoweringScratch<'module>,
) -> Result<AbstractFunction, LoweringError> {
    let result = machine.result.scalar();
    let mut lowered_blocks = Vec::with_capacity(machine.blocks.len());
    scratch.byte_sequence_literals.clear();
    scratch.unit_affine_locals.clear();
    scratch.lowered_unit_affine_locals.clear();
    for place in &machine.structural_places {
        match place.kind {
            StructuralPlaceKind::ByteSequenceLiteral {
                declaration_ordinal,
                structural_type,
            } => scratch
                .byte_sequence_literals
                .push((place, declaration_ordinal, structural_type)),
            StructuralPlaceKind::TrivialAffineLocal {
                declaration_ordinal,
                structural_type,
                ..
            } => scratch
                .unit_affine_locals
                .push((place, declaration_ordinal, structural_type)),
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ProviderAttachment { .. } => {}
        }
    }
    let mut return_sources = None;

    for (block_index, block) in machine.blocks.iter().enumerate() {
        if live_blocks.is_some_and(|live| !live.reachable[block_index]) {
            continue;
        }
        let mut operations = Vec::with_capacity(block.operations.len() + 1);
        for operation in &block.operations {
            lower_operation(
                operation,
                block,
                machine,
                module,
                packages,
                type_index,
                structural_types,
                atomics,
                scalar_applications,
                &module.access.access_view_plans,
                value_types,
                &scratch.byte_sequence_literals,
                &scratch.unit_affine_locals,
                &mut scratch.lowered_unit_affine_locals,
                &mut operations,
            )?;
        }
        lower_terminator(
            module,
            block,
            machine,
            result,
            structural_types,
            value_types,
            inhabitation,
            live_blocks.and_then(|live| live.folded_conditionals[block_index]),
            &mut return_sources,
            &mut operations,
        )?;
        lowered_blocks.push(AbstractBlock {
            block: block.id,
            structural_parameters: block.structural_parameters.to_vec(),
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
    let mut packed_types = Vec::new();
    let mut secret_values: Vec<semantic_vocabulary::ValueId> = Vec::new();
    for parameter in &machine.parameters {
        if parameter.secrecy == semantic_vocabulary::ScalarSecrecy::Secret {
            secret_values.push(parameter.id);
        }
    }
    if let Some(scalar_result) = machine.result.scalar()
        && scalar_result.secrecy == semantic_vocabulary::ScalarSecrecy::Secret
    {
        secret_values.push(scalar_result.id);
    }
    for (block_index, block) in machine.blocks.iter().enumerate() {
        if live_blocks.is_some_and(|live| !live.reachable[block_index]) {
            continue;
        }
        for parameter in &block.parameters {
            if parameter.secrecy == semantic_vocabulary::ScalarSecrecy::Secret {
                secret_values.push(parameter.id);
            }
        }
        for operation in &block.operations {
            if let Some(scalar_result) = operation.result.scalar()
                && scalar_result.secrecy == semantic_vocabulary::ScalarSecrecy::Secret
            {
                secret_values.push(scalar_result.id);
            } else if matches!(
                operation.kind,
                terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
            ) {
                let result = operation
                    .result
                    .structural()
                    .ok_or(LoweringError::UnsupportedSecretOperation(operation.id))?;
                let Some(terminal_psi::StructuralTypeShape::FixedArray { element, .. }) =
                    type_index
                        .find(result.structural_type)
                        .map(|decl| &decl.shape)
                else {
                    return Err(LoweringError::UnsupportedSecretOperation(operation.id));
                };
                if terminal_semantics::scalar_qualifications::primitive_secrecy(module, *element)
                    .is_secret()
                {
                    packed_types.push(result.structural_type);
                }
            }
        }
    }
    secret_values.sort_unstable();
    secret_values.dedup();
    packed_types.sort_unstable();
    packed_types.dedup();
    fn collect_entry_aarch64_features(
        proposition: &semantic_vocabulary::Proposition,
        features: &mut target::Aarch64FeatureSet,
    ) {
        if let semantic_vocabulary::Proposition::CpuSupports(target::CpuFeature::Aarch64(feature)) =
            proposition
        {
            *features = features.with(*feature);
        } else if let semantic_vocabulary::Proposition::Conjunction(parts) = proposition {
            for part in parts {
                collect_entry_aarch64_features(part, features);
            }
        }
    }
    let mut entry_aarch64_features = target::Aarch64FeatureSet::EMPTY;
    for clause in &machine.requires {
        collect_entry_aarch64_features(clause, &mut entry_aarch64_features);
    }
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
        structural_parameters: std::sync::Arc::from(machine.structural_parameters.as_slice()),
        result: match &machine.result {
            terminal_psi::TerminalMachineResult::Unit => AbstractFunctionResult::Unit,
            terminal_psi::TerminalMachineResult::Scalar(result) => {
                AbstractFunctionResult::Scalar((*result).into())
            }
            terminal_psi::TerminalMachineResult::Structural(result) => {
                AbstractFunctionResult::Structural(result.clone())
            }
        },
        entry_claims: std::sync::Arc::from(machine.entry_claims.as_slice()),
        block_entry_claims: std::sync::Arc::from(machine.block_entry_claims.as_ref()),
        published_service_ceiling: std::sync::Arc::from(
            machine.published_service_ceiling.as_slice(),
        ),
        blocks: lowered_blocks,
        place_facts: Default::default(),
        inlined_origins: abstract_operations::InlinedProvenanceOrigins::default(),
        secret_values: abstract_operations::SecretValues {
            scalars: secret_values.into(),
            packed_types: packed_types.into(),
            entry_aarch64_features_bits: entry_aarch64_features.raw_bits(),
        },
    };
    function.place_facts = abstract_operations::compute_function_place_facts_with_table(
        &function,
        structural_types,
        place_type_table,
        &mut scratch.place_facts,
    );
    Ok(function)
}
