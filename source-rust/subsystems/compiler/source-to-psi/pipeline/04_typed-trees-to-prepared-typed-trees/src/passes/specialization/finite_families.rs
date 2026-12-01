//! Specialize finite generic value-family contracts and machine values.
//!
//! Each finite-family callable contract (`machine<const Width: u32>() -> ... requires Width == 16 || Width == 32`)
//! expands to one closed row contract per canonical tuple in its declared
//! roster, and each `MachineValue` constructing that family specializes the
//! selected machine family at every tuple so stage 05 can lower the family to
//! a fixed record of ordinary closed callable descriptors.

use crate::source_state::TypedTrees;
use crate::source_state::callable_values::RuntimeCallableContractHandle;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::types::TypeReferenceNode;
use typed_trees::callables::finite_family::{FiniteCallableFamily, FiniteFamilyMachineRow};
use typed_trees::static_operand_binding::{Served, unserved};

use super::GeneratedMachines;
use super::application::specialize_application;
use super::sites::entered_machine;

pub(super) fn ensure_contract_rows(
    program: &mut TypedTrees,
    contract: RuntimeCallableContractHandle,
    family: &FiniteCallableFamily,
) -> Served<Vec<RuntimeCallableContractHandle>> {
    if let Some(existing) = program.finite_family_tables.contract_rows(contract) {
        return Ok(existing.to_vec());
    }
    let mut rows = Vec::with_capacity(family.rows.len());
    for row in &family.rows {
        let row_contract = program
            .instantiate_finite_family_row_contract(contract, family, row)
            .map_err(unserved)?;
        rows.push(row_contract);
    }
    program
        .finite_family_tables
        .retain_contract_rows(contract, rows.clone());
    Ok(rows)
}

pub(super) fn specialize_machine_value(
    program: &mut TypedTrees,
    expr_handle: ExpressionHandle,
    generated: &mut GeneratedMachines,
) -> Served<bool> {
    let ExpressionNode::MachineValue(value) = program.expression_table.expression(expr_handle).clone()
    else {
        return Ok(false);
    };
    let mut carrier = value.type_reference;
    let contract = loop {
        if !program.type_reference_table.contains_type_reference(carrier) {
            return Ok(false);
        }
        match program.type_reference_table.type_reference(carrier) {
            TypeReferenceNode::Constrained { base_type, .. } => carrier = *base_type,
            TypeReferenceNode::Callable { contract } => break *contract,
            _ => return Ok(false),
        }
    };
    let Ok(Some(family)) = program.finite_callable_family(contract) else {
        return Ok(false);
    };
    if program
        .finite_family_tables
        .machine_value_rows(expr_handle)
        .is_some()
    {
        return Ok(true);
    }
    let row_contracts = ensure_contract_rows(program, contract, &family)?;
    let target = value.selected.symbol;
    let Some((declaration, _)) = entered_machine(program, target) else {
        return Err(unserved(
            "finite-family machine value target is not a declared machine",
        ));
    };
    let parameters = program
        .machine_callable_parameters(program.machine_by_symbol(declaration).ok_or_else(|| {
            unserved("finite-family machine value lost its target declaration")
        })?)
        .to_vec();
    let (outer_args, outer_lifetimes, lexical_owner) = if value.application.is_valid() {
        let app = program
            .expression_table
            .static_machine_application(value.application);
        let owner = app.lexical_owner;
        let lifetimes = program
            .expression_table
            .static_machine_application_lifetimes(value.application)
            .to_vec();
        let args = program
            .expression_table
            .static_machine_application_arguments(value.application)
            .to_vec();
        (args, lifetimes, owner)
    } else {
        (Vec::new(), Vec::new(), declaration)
    };
    let target_name = program.symbols.name(declaration).to_owned();
    let mut specialized_rows = Vec::with_capacity(family.rows.len());
    for (row_contract, row) in row_contracts.into_iter().zip(&family.rows) {
        let mut row_args = outer_args.clone();
        for (fparam, val) in family.parameters.iter().zip(&row.values) {
            row_args.push(val.to_static_argument(program, fparam.carrier));
        }
        let row_app = program.expression_table.retain_static_machine_application(
            declaration,
            crate::source_state::name::Identifier::from(target_name.as_str()),
            &row_args,
            &outer_lifetimes,
            lexical_owner,
        );
        let Some((_entry, specialized_machine)) = specialize_application(
            program,
            declaration,
            &parameters,
            row_app,
            &mut row_args,
            generated,
        )?
        else {
            return Err(unserved(
                "finite-family machine value row could not be closed",
            ));
        };
        specialized_rows.push(FiniteFamilyMachineRow {
            contract: row_contract,
            machine: specialized_machine,
            application: row_app,
        });
    }
    program
        .finite_family_tables
        .retain_machine_value_rows(expr_handle, specialized_rows);
    Ok(true)
}

/// Ensure every finite-family `RuntimeCallableContract` in `program` has its
/// closed row contracts instantiated, even when no `MachineValue` constructs
/// it in the same module (for example, a helper taking a finite-family
/// parameter).
pub(super) fn close_remaining_contracts(program: &mut TypedTrees) -> Served<()> {
    let handles = program
        .runtime_callable_contracts
        .iter()
        .map(|(handle, _)| handle)
        .collect::<Vec<_>>();
    for handle in handles {
        if program.finite_family_tables.contract_rows(handle).is_some() {
            continue;
        }
        if let Ok(Some(family)) = program.finite_callable_family(handle) {
            ensure_contract_rows(program, handle, &family)?;
        }
    }
    Ok(())
}
