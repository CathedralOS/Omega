//! A quotient declared for every type `T` (OWNER_QUESTIONS.md, "Generic
//! quotients name the applied relation and its proof"):
//!
//! ```omega
//! data SequenceLength<T> = Seq<T> % same_length<T>
//!     requires same_length<T> satisfies MereEquivalence<Seq<T>, same_length<T>>
//!     as SameLength<T>;
//! ```
//!
//! Each closed application, `SequenceLength<u8>`, is its own data
//! declaration from resolution on, whose carrier, relation and conformance
//! are applied at `u8`. Here the application selects what they name: the
//! relation `same_length` at `u8` ([`super::mathematical_definitions`]), and the
//! conformance `SameLength` at `u8`, a closed conformance whose rows are the
//! machines `SameLength`'s rows are with `u8` in place of `T`. Its schema
//! arguments are `SameLength`'s, applied at `u8`, so the lowering reader can
//! reject a conformance that proves its laws for another carrier or
//! relation. A conformance that does not close at the written arguments
//! (another count, a binder other than a type, an argument that is not a
//! named type) is unserved and refused by name on the application.

use super::GeneratedMachines;
use super::mathematical_definitions::relation;
use crate::source_state::TypedTrees;
use crate::source_state::data::{QuotientDefinition, TypeParameterKind};
use crate::source_state::expression::StaticMachineArgument;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::HandleSpan;
use symbols::SymbolHandle;
use typed_trees::static_operand_binding::{Operand, Served, unserved};

/// Closes every quotient application in the program. A quotient whose
/// application cannot be closed keeps its arguments, and the lowering
/// reader refuses it by name.
pub(super) fn close(program: &mut TypedTrees, generated: &mut GeneratedMachines) {
    // Every declaration, the applications resolution made among them.
    // Filter before collecting so programs without generic quotients allocate nothing.
    let handles = program
        .tables
        .data_definitions
        .iter()
        .filter_map(|(handle, definition)| {
            let quotient = definition.quotient.as_deref()?;
            if !definition.type_parameters.is_empty()
                || (quotient.relation_arguments.is_empty()
                    && quotient
                        .equivalence
                        .as_ref()
                        .is_none_or(|selection| selection.conformance_arguments.is_empty()))
            {
                return None;
            }
            Some(handle)
        })
        .collect::<Vec<_>>();
    for handle in handles {
        let definition = program.tables.data_definitions.get(handle);
        let Some(quotient) = definition.quotient.clone() else {
            continue;
        };
        let symbol = definition.symbol;
        if let Ok(quotient) = closed(program, symbol, *quotient, generated) {
            program
                .tables
                .data_definitions
                .mutate_handle(handle, |row| row.quotient = Some(Box::new(quotient)));
        }
    }
}

fn closed(
    program: &mut TypedTrees,
    owner: SymbolHandle,
    mut quotient: QuotientDefinition,
    generated: &mut GeneratedMachines,
) -> Served<QuotientDefinition> {
    quotient.relation_symbol = relation(
        program,
        quotient.relation_symbol,
        quotient.relation_arguments,
        &mut generated.definitions,
    )?;
    quotient.relation_arguments = HandleSpan::empty();
    let Some(selection) = &mut quotient.equivalence else {
        return Ok(quotient);
    };
    selection.relation_symbol = relation(
        program,
        selection.relation_symbol,
        selection.relation_arguments,
        &mut generated.definitions,
    )?;
    selection.relation_arguments = HandleSpan::empty();
    if !selection.conformance_arguments.is_empty() {
        selection.conformance_symbol = conformance(
            program,
            owner,
            selection.conformance_symbol,
            selection.conformance_arguments,
            generated,
        )?;
        selection.conformance_arguments = HandleSpan::empty();
    }
    Ok(quotient)
}

/// The closed conformance `declared` applied at `arguments` selects.
fn conformance(
    program: &mut TypedTrees,
    owner: SymbolHandle,
    declared: SymbolHandle,
    arguments: HandleSpan<TypeReferenceHandle>,
    generated: &mut GeneratedMachines,
) -> Served<SymbolHandle> {
    let (parameters, arguments) = {
        let template = program.conformance_by_symbol(declared).ok_or(unserved(
            "a generic quotient's equivalence is no declared conformance",
        ))?;
        let param_slice = program.conformance_type_parameters(template);
        let actual_slice = program
            .type_reference_table
            .type_reference_handles(arguments);
        if param_slice.len() != actual_slice.len() || !template.lifetime_parameters.is_empty() {
            return Err(unserved(
                "a generic quotient's conformance does not close at the arguments written for it",
            ));
        }
        let mut static_arguments = Vec::with_capacity(param_slice.len());
        for (parameter, &actual) in param_slice.iter().zip(actual_slice) {
            let TypeReferenceNode::Named { symbol, name } =
                program.type_reference_table.type_reference(actual)
            else {
                return Err(unserved(
                    "a generic quotient's conformance is applied at a type that is not a closed named type",
                ));
            };
            if parameter.kind != TypeParameterKind::Type {
                return Err(unserved(
                    "a generic quotient's conformance has a binder other than a type",
                ));
            }
            static_arguments.push(StaticMachineArgument {
                type_reference: actual,
                path: vec![name.clone()].into_boxed_slice(),
                symbol: *symbol,
                ..StaticMachineArgument::default()
            });
        }
        (param_slice.to_vec(), static_arguments)
    };
    let mut operands = Vec::with_capacity(parameters.len());
    for (parameter, argument) in parameters.iter().zip(&arguments) {
        operands.push(Operand::read(program, parameter, argument, owner)?);
    }
    super::applied_conformances::specialize_conformance(
        program, declared, &arguments, &operands, owner, generated,
    )
}
