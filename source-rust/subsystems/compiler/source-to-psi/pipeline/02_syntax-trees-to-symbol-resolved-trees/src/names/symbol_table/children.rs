/*
    Child symbols for each kind of top-level declaration.

    `build_symbol_table` and `extend_symbol_table` (in `symbol_table`)
    insert one root symbol per declaration, then call the matching
    `insert_*_symbol_children` function to add that declaration's parameters,
    fields, states and other named children beneath it. Machine children are
    inserted later, by `insert_selected_machine_children`, once all root
    identities exist. A qualified machine does not inherit its carrier's fields.

    The child modules hold the insertion for builtin types, data, machines,
    mathematical definitions, domains and operators (both in `operators`),
    propositions and traits. This file holds the two small cases, measures and
    named conformances, and `insert_callable_signature_children`,
    which the conformance, data, machine and trait insertions use for
    machine-parameter signatures.

    `symbols::top_level` matches these children to declarations by position,
    walking them in the order they are inserted here, so the insertion order
    and the assignment order must agree.
*/

mod builtin;
mod data;
mod machines;
mod mathematical;
mod operators;
mod propositions;
mod traits;
mod type_aliases;

pub(super) use builtin::insert_builtin_type_symbol_children;
pub(super) use data::insert_data_symbol_children;
pub(super) use machines::insert_machine_symbol_children;
pub(super) use mathematical::insert_mathematical_symbol_children;
pub(super) use operators::{insert_domain_symbol_children, insert_operator_symbol_children};
pub(super) use propositions::insert_proposition_symbol_children;
pub(super) use traits::insert_trait_symbol_children;
pub(super) use type_aliases::insert_type_alias_symbol_children;

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::{SymbolTableAppender, SymbolTableBuilder};
use symbols::SymbolHandle;

use super::names::{parameter_seeds, type_parameter_seeds};
use crate::source_resolved::data::TypeParameterKind;

pub(super) fn insert_measure_symbol_children(
    builder: &mut impl SymbolTableAppender,
    measure_symbol: SymbolHandle,
    measure: &crate::source_resolved::measure::MeasureDefinition,
    has_sources: bool,
) {
    builder.insert_children(
        measure_symbol,
        parameter_seeds(measure.parameter.iter(), has_sources),
    );
}

/*
    Insert the lexical children owned by a machine-parameter signature. Its
    generic parameters precede its value parameters, mirroring ordinary
    machine symbol layout. Nested machine parameters recursively own their
    own signature children.
    Every declaration's generic parameters own their nested callable,
    proposition or explicit evidence namespace through this same walk.
*/
fn insert_generic_parameter_children(
    builder: &mut impl SymbolTableAppender,
    evidence: &mut crate::resolution::names::requirement_namespaces::PendingEvidence,
    program: &SymbolResolvedTrees,
    parameters: &[crate::source_resolved::data::TypeParameter],
    bounds: &[crate::source_resolved::machine::GenericConformanceBound],
    children: &mut impl Iterator<Item = SymbolHandle>,
    has_sources: bool,
) {
    for parameter in parameters {
        let Some(parameter_symbol) = children.next() else {
            break;
        };
        if let Some(contract) = parameter.kind.contract_signature() {
            insert_callable_signature_children(
                builder,
                evidence,
                program,
                parameter_symbol,
                contract,
                has_sources,
            );
        }
        match &parameter.kind {
            TypeParameterKind::Implementation => {
                if let Some(bound) = bounds
                    .iter()
                    .find(|bound| bound.binder_name == parameter.name)
                {
                    evidence.push((parameter_symbol, bound.trait_name.clone()));
                }
            }
            TypeParameterKind::Proposition { contract } => {
                builder.insert_children(
                    parameter_symbol,
                    parameter_seeds(program.state_parameters(contract.parameters), has_sources),
                );
            }
            _ => {}
        }
    }
}

pub(super) fn insert_callable_signature_children(
    builder: &mut impl SymbolTableAppender,
    evidence: &mut crate::resolution::names::requirement_namespaces::PendingEvidence,
    program: &SymbolResolvedTrees,
    owner_symbol: SymbolHandle,
    signature: &crate::source_resolved::signature::StateSignature,
    has_sources: bool,
) {
    let children = builder.insert_children(
        owner_symbol,
        type_parameter_seeds(
            program.data_type_parameters(signature.type_parameters),
            false,
            has_sources,
        )
        .chain(parameter_seeds(
            program.state_parameters(signature.parameters),
            has_sources,
        )),
    );

    let mut children = SymbolTableBuilder::child_handles(children);
    insert_generic_parameter_children(
        builder,
        evidence,
        program,
        program.data_type_parameters(signature.type_parameters),
        &signature.conformance_bounds,
        &mut children,
        has_sources,
    );
}

pub(in crate::resolution::names::symbol_table) fn insert_conformance_symbol_children(
    builder: &mut impl SymbolTableAppender,
    evidence: &mut crate::resolution::names::requirement_namespaces::PendingEvidence,
    program: &SymbolResolvedTrees,
    conformance_symbol: SymbolHandle,
    conformance: &crate::source_resolved::trait_definition::Conformance,
    has_sources: bool,
) {
    let children = builder.insert_children(
        conformance_symbol,
        type_parameter_seeds(
            program.data_type_parameters(conformance.type_parameters),
            true,
            has_sources,
        ),
    );

    let mut children = SymbolTableBuilder::child_handles(children);
    for parameter in program.data_type_parameters(conformance.type_parameters) {
        let Some(parameter_symbol) = children.next() else {
            break;
        };
        if let Some(contract) = parameter.kind.contract_signature() {
            insert_callable_signature_children(
                builder,
                evidence,
                program,
                parameter_symbol,
                contract,
                has_sources,
            );
        }
        if let TypeParameterKind::Proposition { contract } = &parameter.kind {
            builder.insert_children(
                parameter_symbol,
                parameter_seeds(program.state_parameters(contract.parameters), has_sources),
            );
        }
    }
}
