//! Specialize and lower finite generic value-family contracts and machine values.
//!
//! Each finite-family callable contract (`machine<const Width: u32>() -> ... requires Width == 16 || Width == 32`)
//! expands to one closed row contract per canonical tuple in its declared
//! roster. Each `MachineValue` constructing that family specializes the
//! selected machine family at every tuple and lowers to a `[copy]` record of
//! ordinary closed callable descriptors (`row_0`, `row_1`, ...).
//!
//! Calls through a finite-family value lower after specialization completes:
//! - Static calls (`f::<16>(args)`) project `f.row_k` and invoke it directly
//!   under its closed row contract.
//! - Runtime calls (`f::<width>(args)`) call a generated dispatch machine that
//!   retains the family's `requires`/`ensures`/operational contracts and
//!   dispatches by value match over the declared canonical tuple roster.

use crate::source_state::SubtreeEdges;
use crate::source_state::TypedTrees;
use crate::source_state::callable_values::{
    MachineValue, RuntimeCallBinding, RuntimeCallableContractHandle,
};
use crate::source_state::data::{DataDefinition, DataField, DataMember, DataProperties};
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, MatchPattern, MemberSelection, NamePath,
    StaticMachineArgument, TableCallExpression, TableMatchArm, TableMatchExpression,
    TableMemberExpression, TableStructLiteral, TableStructLiteralField,
};
use crate::source_state::machine::{Machine, MachineBodyStatus};
use crate::source_state::name::Identifier;
use crate::source_state::signature::StateParameter;
use crate::source_state::state::State;
use crate::source_state::statement::StatementNode;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::HandleSpan;
use symbols::{SymbolHandle, SymbolKind};
use typed_trees::finite_family::{
    FiniteCallableFamily, FiniteFamilyCarrier, FiniteFamilyMachineRow, FiniteFamilyValue,
};
use typed_trees::static_operand_binding::{Served, Stop, unserved};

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
    let ExpressionNode::MachineValue(value) = program.expression_table.expression(expr_handle)
    else {
        return Ok(false);
    };
    let (carrier, target, value_application) = (
        value.type_reference,
        value.selected.symbol,
        value.application,
    );
    let Some(contract) = callable_contract_of(&program.type_reference_table, carrier) else {
        return Ok(false);
    };
    if !program.runtime_callable_contracts.is_valid(contract)
        || program
            .runtime_callable_contracts
            .get(contract)
            .signature
            .type_parameters
            .is_empty()
    {
        return Ok(false);
    }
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
    let Some((declaration, _)) = entered_machine(program, target) else {
        return Err(unserved(
            "finite-family machine value target is not a declared machine",
        ));
    };
    let parameters =
        program
            .machine_callable_parameters(program.machine_by_symbol(declaration).ok_or_else(
                || unserved("finite-family machine value lost its target declaration"),
            )?)
            .to_vec();
    let (outer_args, lexical_owner) = if value_application.is_valid() {
        let app = program
            .expression_table
            .static_machine_application(value_application);
        let owner = app.lexical_owner;
        let args = program
            .expression_table
            .static_machine_application_arguments(value_application)
            .to_vec();
        (args, owner)
    } else {
        (Vec::new(), declaration)
    };
    let target_name = Identifier::from(program.symbols.name(declaration));
    let mut row_args = Vec::with_capacity(outer_args.len() + family.parameters.len());
    let mut specialized_rows = Vec::with_capacity(family.rows.len());
    for (row_contract, row) in row_contracts.into_iter().zip(&family.rows) {
        row_args.clear();
        row_args.extend_from_slice(&outer_args);
        for (fparam, val) in family.parameters.iter().zip(&row.values) {
            row_args.push(val.to_static_argument(program, fparam.carrier));
        }
        let row_app = program.expression_table.retain_static_machine_application(
            declaration,
            target_name.clone(),
            &row_args,
        );
        let app_row = program
            .expression_table
            .static_machine_application_mut(row_app);
        app_row.lexical_owner = lexical_owner;
        app_row.binding_declaration = declaration;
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

struct LoweredRecord {
    record_symbol: SymbolHandle,
    record_name: Identifier,
    field_symbols: Vec<SymbolHandle>,
    field_names: Vec<Identifier>,
    row_contracts: Vec<RuntimeCallableContractHandle>,
}

struct LoweredFamily {
    record_index: usize,
    free_lifetimes: Vec<(
        Identifier,
        Option<typed_trees::source_state::type_identity::LifetimeParameterIdentity>,
    )>,
    family: FiniteCallableFamily,
}

struct ContractTable<T> {
    slots: Vec<Option<T>>,
    count: usize,
}

impl<T> Default for ContractTable<T> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            count: 0,
        }
    }
}

impl<T> ContractTable<T> {
    fn is_empty(&self) -> bool {
        self.count == 0
    }

    fn len(&self) -> usize {
        self.count
    }

    fn contains(&self, handle: RuntimeCallableContractHandle) -> bool {
        self.get(handle).is_some()
    }

    fn get(&self, handle: RuntimeCallableContractHandle) -> Option<&T> {
        self.slots
            .get(handle.arena_index() as usize)
            .and_then(Option::as_ref)
    }

    fn insert(&mut self, handle: RuntimeCallableContractHandle, value: T) {
        let index = handle.arena_index() as usize;
        if index >= self.slots.len() {
            self.slots.resize_with(index + 1, || None);
        }
        if self.slots[index].is_none() {
            self.count += 1;
        }
        self.slots[index] = Some(value);
    }
}

#[inline]
fn identity_key_hash(bytes: &[u8]) -> u64 {
    let mut hash = (bytes.len() as u64) ^ 0x9E37_79B9_7F4A_7C15u64;
    for &byte in bytes {
        let low = byte as u64;
        let mixed = ((hash & 0x01FF_FFFF_FFFF_FFFF) << 7) ^ (hash >> 11) ^ (low << 13) ^ low;
        hash = mixed ^ (mixed >> 31);
    }
    hash ^ (hash >> 33) ^ (hash >> 16)
}

/// Open-addressed power-of-two linear-probing index mapping canonical
/// finite-family identity strings to `LoweredRecord` indices in O(1) amortized
/// time without heap allocation when no finite families are lowered.
#[derive(Default)]
struct IdentityRecordIndex {
    entries: Vec<(u64, String, usize)>,
    slots: Vec<Option<usize>>,
}

impl IdentityRecordIndex {
    fn lookup(&self, key: &str) -> Result<usize, u64> {
        let key_hash = identity_key_hash(key.as_bytes());
        if self.slots.is_empty() {
            return Err(key_hash);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        loop {
            match self.slots[slot_index] {
                None => return Err(key_hash),
                Some(entry_index) => {
                    let (existing_hash, existing_key, record_index) = &self.entries[entry_index];
                    if *existing_hash == key_hash && existing_key == key {
                        return Ok(*record_index);
                    }
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn insert_with_hash(&mut self, key_hash: u64, key: String, record_index: usize) {
        let entry_index = self.entries.len();
        self.entries.push((key_hash, key, record_index));
        if self.slots.is_empty() {
            self.rehash(8);
        } else if self.entries.len() * 2 > self.slots.len() {
            self.rehash(self.slots.len() * 2);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        while self.slots[slot_index].is_some() {
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Some(entry_index);
    }

    fn rehash(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for entry_index in self.slots.drain(..).flatten() {
            let key_hash = self.entries[entry_index].0;
            let mut slot_index = (key_hash as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }
}

/// Lower every finite-family callable contract, `MachineValue`, and call site
/// in `program` into ordinary closed callable descriptor records and dispatch
/// machines. Runs after specialization finishes so generic bodies have already
/// substituted their static value parameters.
pub(super) fn lower_all(program: &mut TypedTrees) -> Served<()> {
    if program.runtime_callable_contracts.is_empty() {
        return Ok(());
    }
    // Phase 1: synthesize (and deduplicate by canonical identity) one `[copy]`
    // descriptor record per finite-family callable contract. Iterate by index
    // so nested finite-family contracts cloned while instantiating row
    // contracts are also discovered and mapped to the same descriptor record.
    let mut records: Vec<LoweredRecord> = Vec::new();
    let mut by_identity = IdentityRecordIndex::default();
    let mut lowered: ContractTable<LoweredFamily> = ContractTable::default();
    let mut family_counter = 0usize;
    let mut visited = 0usize;

    loop {
        let total = program.runtime_callable_contracts.len();
        if visited >= total {
            break;
        }
        let handles: Vec<(RuntimeCallableContractHandle, FiniteCallableFamily)> = program
            .runtime_callable_contracts
            .iter()
            .skip(visited)
            .filter_map(|(handle, contract)| {
                if contract.signature.type_parameters.is_empty() {
                    return None;
                }
                program
                    .finite_callable_family(handle)
                    .ok()
                    .flatten()
                    .map(|family| (handle, family))
            })
            .collect();
        visited = total;
        if handles.is_empty() {
            break;
        }

        for (contract, family) in handles {
            let free_lifetimes = program.collect_finite_family_free_lifetimes(contract);
            let identity_key = if free_lifetimes.is_empty() {
                program
                    .runtime_callable_contract_identity_with_lifetimes(contract, &[], &[])
                    .ok()
            } else {
                let lexical_owner = program
                    .runtime_callable_contracts
                    .get(contract)
                    .lexical_owner;
                let lifetime_binders: Vec<(
                    typed_trees::source_state::type_identity::LifetimeParameterIdentity,
                    usize,
                )> = free_lifetimes
                    .iter()
                    .enumerate()
                    .filter_map(|(ordinal, (lt, retained_region))| {
                        retained_region
                            .or_else(|| {
                                typed_trees::source_state::type_identity::lifetime_parameter_identity(
                                    program,
                                    lexical_owner,
                                    lt.as_str(),
                                )
                            })
                            .map(|region| (region, ordinal))
                    })
                    .collect();
                if lifetime_binders.len() == free_lifetimes.len() {
                    program
                        .runtime_callable_contract_identity_with_lifetimes(
                            contract,
                            &[],
                            &lifetime_binders,
                        )
                        .ok()
                } else {
                    program
                        .runtime_callable_contract_identity(contract, &[])
                        .ok()
                }
            };
            let identity_lookup = identity_key.as_deref().map(|key| by_identity.lookup(key));
            let record_index =
                if let Some(Ok(existing_record_index)) = identity_lookup {
                    existing_record_index
                } else {
                    let row_contracts =
                        if free_lifetimes.is_empty() {
                            ensure_contract_rows(program, contract, &family)?
                        } else {
                            let lifetime_remapping: Vec<(
                        Identifier,
                        Option<typed_trees::source_state::type_identity::LifetimeParameterIdentity>,
                        Identifier,
                    )> = free_lifetimes
                        .iter()
                        .enumerate()
                        .map(|(idx, (lt, src))| {
                            (lt.clone(), *src, Identifier::generated(format!("'$lt{idx}")))
                        })
                        .collect();
                            let mut rows = Vec::with_capacity(family.rows.len());
                            for row in &family.rows {
                                rows.push(
                                    program
                                        .instantiate_finite_family_row_contract_with_lifetimes(
                                            contract,
                                            &family,
                                            row,
                                            &lifetime_remapping,
                                        )
                                        .map_err(unserved)?,
                                );
                            }
                            rows
                        };
                    let declared_symbol = program
                        .runtime_callable_contracts
                        .get(contract)
                        .signature
                        .symbol;
                    let spelling = format!("$finite_family_{family_counter}");
                    family_counter += 1;
                    let record_symbol = program.symbols.insert_generated_root_from(
                        declared_symbol,
                        SymbolKind::Data,
                        &spelling,
                    );
                    let record_name = Identifier::generated(&spelling);
                    let mut field_names = Vec::with_capacity(row_contracts.len());
                    for index in 0..row_contracts.len() {
                        field_names.push(Identifier::generated(format!("row_{index}")));
                    }
                    let field_span = program.symbols.insert_generated_children_from(
                        record_symbol,
                        field_names
                            .iter()
                            .map(|name| (declared_symbol, SymbolKind::Field, name.as_str())),
                    );
                    let field_symbols: Vec<SymbolHandle> = field_span.handles().collect();
                    let mut members = Vec::with_capacity(row_contracts.len());
                    for ((&field_symbol, field_name), &row_contract) in
                        field_symbols.iter().zip(&field_names).zip(&row_contracts)
                    {
                        let field_type =
                            program
                                .type_reference_table
                                .insert(TypeReferenceNode::Callable {
                                    contract: row_contract,
                                });
                        members.push(DataMember::Field(DataField {
                            symbol: field_symbol,
                            name: field_name.clone(),
                            type_reference: field_type,
                            ..Default::default()
                        }));
                    }
                    let members_span = program.data_members.insert_many(members);
                    program.push_data_definition(DataDefinition {
                        symbol: record_symbol,
                        name: record_name.clone(),
                        properties: DataProperties {
                            multiplicity: language_core::Multiplicity::Unrestricted,
                        },
                        members: members_span,
                        ..Default::default()
                    });
                    program
                        .finite_family_tables
                        .retain_record_fields(record_symbol, field_names.clone());
                    let index = records.len();
                    records.push(LoweredRecord {
                        record_symbol,
                        record_name,
                        field_symbols,
                        field_names,
                        row_contracts,
                    });
                    if let (Some(key), Some(Err(key_hash))) = (identity_key, identity_lookup) {
                        by_identity.insert_with_hash(key_hash, key, index);
                    }
                    index
                };
            lowered.insert(
                contract,
                LoweredFamily {
                    record_index,
                    free_lifetimes,
                    family,
                },
            );
        }
    }

    if lowered.is_empty() {
        return Ok(());
    }

    // Phase 2: rewrite each specialized finite-family `MachineValue` into a
    // `StructLiteral` constructing its descriptor record from closed row
    // `MachineValue`s.
    if !program.finite_family_tables.machine_values.is_empty() {
        let machine_value_entries =
            std::mem::take(&mut program.finite_family_tables.machine_values);
        for entry in &machine_value_entries {
            let Some((type_reference, conformance, requirement, requirement_binding, record_index)) =
                (match program.expression_table.expression(entry.expression) {
                    ExpressionNode::MachineValue(value) => {
                        callable_contract_of(&program.type_reference_table, value.type_reference)
                            .and_then(|contract| lowered.get(contract))
                            .map(|info| {
                                (
                                    value.type_reference,
                                    value.conformance,
                                    value.requirement,
                                    value.requirement_binding.clone(),
                                    info.record_index,
                                )
                            })
                    }
                    _ => None,
                })
            else {
                continue;
            };
            let record = &records[record_index];
            let mut fields = Vec::with_capacity(entry.rows.len());
            for (((row, &row_contract), &field_symbol), field_name) in entry
                .rows
                .iter()
                .zip(&record.row_contracts)
                .zip(&record.field_symbols)
                .zip(&record.field_names)
            {
                let row_type = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Callable {
                        contract: row_contract,
                    });
                let row_target_name = Identifier::generated(program.symbols.name(row.machine));
                let row_selected = StaticMachineArgument {
                    path: Box::new([row_target_name]),
                    symbol: row.machine,
                    requirement_binding: requirement_binding.clone(),
                    ..Default::default()
                };
                let row_expr = program
                    .expression_table
                    .insert(ExpressionNode::MachineValue(Box::new(MachineValue {
                        type_reference: row_type,
                        selected: row_selected,
                        application: Default::default(),
                        conformance,
                        requirement,
                        requirement_binding: requirement_binding.clone(),
                    })));
                fields.push(TableStructLiteralField {
                    name: field_name.clone(),
                    field_symbol,
                    value: row_expr,
                });
            }
            let fields_span = program.expression_table.insert_struct_fields(fields);
            *program.expression_table.expression_mut(entry.expression) =
                ExpressionNode::StructLiteral(TableStructLiteral {
                    application_type: type_reference,
                    type_name: record.record_name.clone(),
                    type_symbol: record.record_symbol,
                    fields: fields_span,
                    ..Default::default()
                });
        }
        program.finite_family_tables.machine_values = machine_value_entries;
    }

    // Phase 3: replace every `TypeReferenceNode::Callable { contract }` for a
    // lowered finite family with a reference pointing to its synthetic `[copy]`
    // descriptor record (applying any free outer lifetime arguments). Run before
    // synthesizing dispatch machines so remapping a dispatch signature sees
    // the lowered descriptor record rather than cloning an open family contract.
    let replacements: Vec<(TypeReferenceHandle, TypeReferenceNode)> = program
        .type_reference_table
        .type_reference_rows()
        .filter_map(|(handle, node)| {
            let TypeReferenceNode::Callable { contract } = node else {
                return None;
            };
            let info = lowered.get(*contract)?;
            let record = &records[info.record_index];
            Some((
                handle,
                TypeReferenceNode::Named {
                    symbol: record.record_symbol,
                    name: record.record_name.clone(),
                },
            ))
        })
        .collect();
    for (handle, replacement) in replacements {
        program
            .type_reference_table
            .replace_type_reference(handle, replacement);
    }

    // Phase 4: lower finite-family call expressions and call statements in
    // non-deferred machines (including generic templates checked under their
    // binders, where enclosing generic value/const parameters remain valid
    // arguments for `const` family parameters).
    let mut dispatch_machines: ContractTable<(SymbolHandle, Identifier)> = ContractTable::default();
    let machine_count = program.machines().len();
    let mut enclosing_static_params_pool: Vec<Vec<SymbolHandle>> = Vec::new();
    let mut expr_calls: Vec<(ExpressionHandle, RuntimeCallBinding, Option<usize>)> = Vec::new();
    let mut stmt_calls: Vec<(
        crate::source_state::statement::StatementHandle,
        RuntimeCallBinding,
        Option<usize>,
    )> = Vec::new();
    for position in 0..machine_count {
        let machine = &program.machines()[position];
        if machine.body_status == MachineBodyStatus::Deferred {
            continue;
        }
        let mut enclosing_slot: Option<Option<usize>> = None;
        let mut get_enclosing_slot = || -> Option<usize> {
            *enclosing_slot.get_or_insert_with(|| {
                let params: Vec<SymbolHandle> = program
                    .machine_callable_parameters(machine)
                    .iter()
                    .filter(|param| {
                        matches!(
                            param.kind,
                            crate::source_state::data::TypeParameterKind::Const { .. }
                                | crate::source_state::data::TypeParameterKind::Value { .. }
                        )
                    })
                    .map(|param| param.symbol)
                    .collect();
                if params.is_empty() {
                    None
                } else {
                    let index = enclosing_static_params_pool.len();
                    enclosing_static_params_pool.push(params);
                    Some(index)
                }
            })
        };
        for state in program.machine_states(machine) {
            for stmt_handle in state.statement_nodes.handles() {
                let statement = program.statement_table.statement(stmt_handle);
                if let StatementNode::Call(call) = statement
                    && let Some(binding) = call.runtime_call
                    && lowered.contains(binding.contract)
                {
                    stmt_calls.push((stmt_handle, binding, get_enclosing_slot()));
                }
                for (_, root) in program.tables.expression_roots(statement) {
                    if !root.is_valid() {
                        continue;
                    }
                    program.subtree_for_each(root, SubtreeEdges::default(), |expr_handle, node| {
                        if let ExpressionNode::Call(call) = node
                            && let Some(binding) = call.runtime_call
                            && lowered.contains(binding.contract)
                        {
                            expr_calls.push((expr_handle, binding, get_enclosing_slot()));
                        }
                    });
                }
            }
        }
    }

    for (expr_handle, binding, enclosing_slot) in expr_calls {
        let Some(info) = lowered.get(binding.contract) else {
            continue;
        };
        let record = &records[info.record_index];
        let (machine_arguments, orig_args_span) = {
            let ExpressionNode::Call(call) = program.expression_table.expression(expr_handle)
            else {
                continue;
            };
            if call.machine_arguments.len() != info.family.parameters.len() {
                return Err(Stop::Rejected(format!(
                    "finite-family callable expects {} family argument(s), got {}",
                    info.family.parameters.len(),
                    call.machine_arguments.len()
                )));
            }
            (call.machine_arguments.to_vec(), call.arguments)
        };
        let enclosing_static_params: &[SymbolHandle] = enclosing_slot
            .map(|index| enclosing_static_params_pool[index].as_slice())
            .unwrap_or(&[]);
        match classify_call_arguments(
            program,
            &info.family,
            &machine_arguments,
            enclosing_static_params,
        )? {
            CallDispatchKind::StaticRow(row_index) => {
                let member_expr = program.expression_table.insert(ExpressionNode::Member(
                    TableMemberExpression {
                        receiver: binding.callee,
                        selection: MemberSelection::Field(record.field_symbols[row_index]),
                        member: record.field_names[row_index].clone(),
                        case_variant: None,
                    },
                ));
                let ExpressionNode::Call(call) =
                    program.expression_table.expression_mut(expr_handle)
                else {
                    continue;
                };
                if let Some(rc) = &mut call.runtime_call {
                    rc.callee = member_expr;
                    rc.contract = record.row_contracts[row_index];
                }
                call.authored_machine_application = Default::default();
                call.machine_arguments = Box::default();
            }
            CallDispatchKind::RuntimeValues(index_exprs) => {
                let (dispatch_symbol, dispatch_name) = ensure_dispatch_machine(
                    program,
                    binding.contract,
                    info,
                    record,
                    &mut dispatch_machines,
                )?;
                let orig_arguments = program.expression_table.expression_handles(orig_args_span);
                let mut new_args = Vec::with_capacity(1 + index_exprs.len() + orig_arguments.len());
                new_args.push(binding.callee);
                new_args.extend(index_exprs);
                new_args.extend_from_slice(orig_arguments);
                let args_span = program.expression_table.insert_expression_handles(new_args);
                let selection = {
                    let ExpressionNode::Call(call) =
                        program.expression_table.expression_mut(expr_handle)
                    else {
                        continue;
                    };
                    call.runtime_call = None;
                    call.authored_call_binding = None;
                    call.target_symbol = dispatch_symbol;
                    call.target = dispatch_name;
                    call.authored_machine_application = Default::default();
                    call.machine_arguments = Box::default();
                    call.arguments = args_span;
                    call.authored_call_selection
                };
                if let Some(occurrence) = selection {
                    let _ = program.finalize_authored_declaration_selection(
                        occurrence,
                        source_declarations::declaration_selection::AuthoredDeclarationSelectionLateBinding::CheckedCall,
                        dispatch_symbol,
                    );
                }
            }
        }
    }

    for (stmt_handle, binding, enclosing_slot) in stmt_calls {
        let Some(info) = lowered.get(binding.contract) else {
            continue;
        };
        let record = &records[info.record_index];
        let (machine_arguments, orig_args_span) = {
            let StatementNode::Call(call) = program.statement_table.statement(stmt_handle) else {
                continue;
            };
            if call.machine_arguments.len() != info.family.parameters.len() {
                return Err(Stop::Rejected(format!(
                    "finite-family callable expects {} family argument(s), got {}",
                    info.family.parameters.len(),
                    call.machine_arguments.len()
                )));
            }
            (call.machine_arguments.to_vec(), call.arguments)
        };
        let enclosing_static_params: &[SymbolHandle] = enclosing_slot
            .map(|index| enclosing_static_params_pool[index].as_slice())
            .unwrap_or(&[]);
        match classify_call_arguments(
            program,
            &info.family,
            &machine_arguments,
            enclosing_static_params,
        )? {
            CallDispatchKind::StaticRow(row_index) => {
                let member_expr = program.expression_table.insert(ExpressionNode::Member(
                    TableMemberExpression {
                        receiver: binding.callee,
                        selection: MemberSelection::Field(record.field_symbols[row_index]),
                        member: record.field_names[row_index].clone(),
                        case_variant: None,
                    },
                ));
                let Some(call) = program.statement_table.call_mut(stmt_handle) else {
                    continue;
                };
                if let Some(rc) = &mut call.runtime_call {
                    rc.callee = member_expr;
                    rc.contract = record.row_contracts[row_index];
                }
                call.authored_machine_application = Default::default();
                call.machine_arguments = Box::default();
            }
            CallDispatchKind::RuntimeValues(index_exprs) => {
                let (dispatch_symbol, dispatch_name) = ensure_dispatch_machine(
                    program,
                    binding.contract,
                    info,
                    record,
                    &mut dispatch_machines,
                )?;
                let orig_arguments = program.expression_table.expression_handles(orig_args_span);
                let mut new_args = Vec::with_capacity(1 + index_exprs.len() + orig_arguments.len());
                new_args.push(binding.callee);
                new_args.extend(index_exprs);
                new_args.extend_from_slice(orig_arguments);
                let args_span = program.expression_table.insert_expression_handles(new_args);
                let selection = {
                    let Some(call) = program.statement_table.call_mut(stmt_handle) else {
                        continue;
                    };
                    call.runtime_call = None;
                    call.target_symbol = dispatch_symbol;
                    call.target = dispatch_name;
                    call.authored_machine_application = Default::default();
                    call.machine_arguments = Box::default();
                    call.arguments = args_span;
                    call.authored_call_selection
                };
                if let Some(occurrence) = selection {
                    let _ = program.finalize_authored_declaration_selection(
                        occurrence,
                        source_declarations::declaration_selection::AuthoredDeclarationSelectionLateBinding::CheckedCall,
                        dispatch_symbol,
                    );
                }
            }
        }
    }

    Ok(())
}

enum CallDispatchKind {
    StaticRow(usize),
    RuntimeValues(Vec<ExpressionHandle>),
}

fn classify_call_arguments(
    program: &mut TypedTrees,
    family: &FiniteCallableFamily,
    arguments: &[StaticMachineArgument],
    enclosing_static_params: &[SymbolHandle],
) -> Served<CallDispatchKind> {
    if arguments.len() != family.parameters.len() {
        return Err(Stop::Rejected(format!(
            "finite-family callable expects {} family argument(s), got {}",
            family.parameters.len(),
            arguments.len()
        )));
    }
    let mut static_tuple: Vec<FiniteFamilyValue> = Vec::new();
    let mut runtime_exprs: Option<Vec<ExpressionHandle>> = None;
    for (arg_index, (arg, fparam)) in arguments.iter().zip(&family.parameters).enumerate() {
        let resolved = extract_argument_static_value(program, arg, fparam.carrier);
        let is_enclosing_static_param =
            arg.symbol.is_valid() && enclosing_static_params.contains(&arg.symbol);
        if resolved.is_none() && fparam.is_const && !is_enclosing_static_param {
            return Err(Stop::Rejected(format!(
                "cannot pass a runtime value to `const` finite-family parameter `{}`",
                fparam.name.as_str()
            )));
        }
        if let Some(exprs) = runtime_exprs.as_mut() {
            exprs.push(materialize_runtime_family_argument(
                program, arg, fparam, resolved,
            )?);
            continue;
        }
        if let Some(val) = resolved {
            if static_tuple.is_empty() {
                static_tuple.reserve(arguments.len());
            }
            static_tuple.push(val);
            continue;
        }
        let mut exprs = Vec::with_capacity(arguments.len());
        for (prefix_param, prefix_val) in family.parameters[..arg_index]
            .iter()
            .zip(static_tuple.drain(..))
        {
            exprs.push(prefix_val.to_expression(program, prefix_param.carrier));
        }
        exprs.push(materialize_runtime_family_argument(
            program, arg, fparam, None,
        )?);
        runtime_exprs = Some(exprs);
    }
    if let Some(exprs) = runtime_exprs {
        return Ok(CallDispatchKind::RuntimeValues(exprs));
    }
    let Some(index) = family.row_index(&static_tuple) else {
        return Err(Stop::Rejected(
            "static argument tuple is not in the declared finite family roster".to_owned(),
        ));
    };
    Ok(CallDispatchKind::StaticRow(index))
}

fn materialize_runtime_family_argument(
    program: &mut TypedTrees,
    arg: &StaticMachineArgument,
    fparam: &typed_trees::finite_family::FiniteFamilyParameter,
    static_val: Option<FiniteFamilyValue>,
) -> Served<ExpressionHandle> {
    if let Some(val) = static_val {
        return Ok(val.to_expression(program, fparam.carrier));
    }
    if arg.symbol.is_valid() {
        let name = arg
            .path
            .last()
            .cloned()
            .unwrap_or_else(|| Identifier::generated(program.symbols.name(arg.symbol)));
        let path = NamePath::resolved(vec![name], arg.symbol, arg.symbol);
        return Ok(program.expression_table.insert_name_path(&path));
    }
    if arg.type_reference.is_valid()
        && let TypeReferenceNode::ConstExpression(expr) = *program
            .type_reference_table
            .type_reference(arg.type_reference)
    {
        return Ok(expr);
    }
    Err(Stop::Rejected(format!(
        "finite-family runtime argument for `{}` is not a valid value expression",
        fparam.name.as_str()
    )))
}

fn extract_argument_static_value(
    program: &TypedTrees,
    arg: &StaticMachineArgument,
    carrier: FiniteFamilyCarrier,
) -> Option<FiniteFamilyValue> {
    if let Some(literal) = &arg.const_literal
        && let FiniteFamilyCarrier::Integer(landed) = carrier
    {
        let value = literal.value_bignum()?;
        if landed.admits(&value) {
            return Some(FiniteFamilyValue::Integer(value));
        }
        return None;
    }
    if arg.type_reference.is_valid()
        && let Some(val) = program.extract_static_family_value(arg.type_reference, carrier)
    {
        return Some(val);
    }
    if let Some(val) = program.extract_const_symbol_family_value(arg.symbol, carrier) {
        return Some(val);
    }
    if carrier == FiniteFamilyCarrier::Boolean && arg.path.len() == 1 {
        match arg.path[0].as_str() {
            "true" => return Some(FiniteFamilyValue::Boolean(true)),
            "false" => return Some(FiniteFamilyValue::Boolean(false)),
            _ => {}
        }
    }
    None
}

fn ensure_dispatch_machine(
    program: &mut TypedTrees,
    contract: RuntimeCallableContractHandle,
    info: &LoweredFamily,
    record: &LoweredRecord,
    dispatch_machines: &mut ContractTable<(SymbolHandle, Identifier)>,
) -> Served<(SymbolHandle, Identifier)> {
    if let Some(existing) = dispatch_machines.get(contract) {
        return Ok(existing.clone());
    }
    let (origin, orig_params, declared_lifetimes) = {
        let declared = program.runtime_callable_contracts.get(contract);
        (
            declared.signature.symbol,
            program
                .state_signature_parameters(&declared.signature)
                .to_vec(),
            declared.signature.lifetime_parameters.clone(),
        )
    };
    let spelling = format!("$finite_dispatch_{}", dispatch_machines.len());
    let machine_symbol =
        program
            .symbols
            .insert_generated_root_from(origin, SymbolKind::Machine, &spelling);
    let machine_name = Identifier::generated(&spelling);
    let entry_symbol = program
        .symbols
        .insert_generated_children_from(machine_symbol, [(origin, SymbolKind::State, "entry")])
        .handle_at(0);

    let callee_type = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: record.record_symbol,
            name: record.record_name.clone(),
        });

    let total_params = 1 + info.family.parameters.len() + orig_params.len();
    let mut param_names: Vec<String> = Vec::with_capacity(total_params);
    param_names.push("$callee".to_owned());
    for idx in 0..info.family.parameters.len() {
        param_names.push(format!("$idx_{idx}"));
    }
    for param in &orig_params {
        param_names.push(param.name.as_str().to_owned());
    }

    let param_symbols: Vec<SymbolHandle> = program
        .symbols
        .insert_generated_children_from(
            entry_symbol,
            param_names
                .iter()
                .map(|name| (origin, SymbolKind::Parameter, name.as_str())),
        )
        .handles()
        .collect();

    let callee_sym = param_symbols[0];
    let idx_syms = &param_symbols[1..1 + info.family.parameters.len()];
    let orig_param_syms = &param_symbols[1 + info.family.parameters.len()..];

    // Substitute the contract's signature (contracts, return_type, reaches,
    // invokes, crashes) replacing family parameters with `$idx_k` and ordinary
    // parameters with the dispatch machine's parameters.
    let mut symbol_pairs: Vec<(SymbolHandle, SymbolHandle)> = Vec::with_capacity(total_params);
    symbol_pairs.push((origin, entry_symbol));
    for (fparam, &idx_sym) in info.family.parameters.iter().zip(idx_syms) {
        symbol_pairs.push((fparam.symbol, idx_sym));
    }
    for (orig_param, &new_sym) in orig_params.iter().zip(orig_param_syms) {
        symbol_pairs.push((orig_param.symbol, new_sym));
    }

    let substituted = program
        .remap_finite_family_dispatch_signature(
            contract,
            machine_symbol,
            symbol_pairs,
            &info.free_lifetimes,
        )
        .map_err(unserved)?;

    let mut param_types: Vec<TypeReferenceHandle> = Vec::with_capacity(total_params);
    param_types.push(callee_type);
    for fparam in &info.family.parameters {
        param_types.push(fparam.type_reference);
    }
    for sub_param in program.state_signature_parameters(&substituted) {
        param_types.push(sub_param.type_reference);
    }

    let origin_span = program
        .symbols
        .symbol_provenance_source_span(origin)
        .unwrap_or_default();

    // Build the body expression: match over `($idx_0, ...)` dispatching to
    // `($callee.row_i)(p_0, ...)`.
    let make_row_call = |program: &mut TypedTrees, row_idx: usize| -> ExpressionHandle {
        let callee_path = NamePath::resolved(
            vec![Identifier::generated("$callee")],
            callee_sym,
            callee_sym,
        );
        let callee_expr = program.expression_table.insert_name_path(&callee_path);
        let member_expr =
            program
                .expression_table
                .insert(ExpressionNode::Member(TableMemberExpression {
                    receiver: callee_expr,
                    selection: MemberSelection::Field(record.field_symbols[row_idx]),
                    member: record.field_names[row_idx].clone(),
                    case_variant: None,
                }));
        let mut call_args = Vec::with_capacity(orig_params.len());
        for (orig_param, &new_sym) in orig_params.iter().zip(orig_param_syms) {
            let arg_path = NamePath::resolved(vec![orig_param.name.clone()], new_sym, new_sym);
            call_args.push(program.expression_table.insert_name_path(&arg_path));
        }
        let args_span = program
            .expression_table
            .insert_expression_handles(call_args);
        let occurrence = program
            .record_late_bound_authored_declaration_selection(
                origin_span,
                source_declarations::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
                source_declarations::declaration_selection::AuthoredDeclarationSelectionKind::Call,
                source_declarations::declaration_selection::AuthoredDeclarationSelectionLateBinding::CheckedCall,
            )
            .ok();
        let call_expr = program
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                runtime_call: Some(RuntimeCallBinding {
                    callee: member_expr,
                    contract: record.row_contracts[row_idx],
                }),
                authored_call_selection: occurrence,
                target: Identifier::generated("$callable"),
                arguments: args_span,
                ..Default::default()
            })));
        if let Some(occurrence) = occurrence {
            program
                .expression_table
                .attach_authored_selection_occurrences(call_expr, [occurrence]);
        }
        call_expr
    };

    let body_expr = if record.row_contracts.len() == 1 {
        make_row_call(program, 0)
    } else {
        let mut captures = Vec::with_capacity(idx_syms.len());
        for (i, &idx_sym) in idx_syms.iter().enumerate() {
            let idx_path = NamePath::resolved(
                vec![Identifier::generated(&param_names[1 + i])],
                idx_sym,
                idx_sym,
            );
            let idx_expr = program.expression_table.insert_name_path(&idx_path);
            captures.push(program.expression_table.insert_match_subject(idx_expr));
        }
        let subjects_span = program.expression_table.insert_match_captures(captures);
        let last_row = record.row_contracts.len() - 1;
        let mut arms = Vec::with_capacity(record.row_contracts.len());
        for (row_idx, row) in info.family.rows.iter().enumerate() {
            let patterns: Vec<MatchPattern> = if row_idx == last_row {
                vec![MatchPattern::Wildcard; info.family.parameters.len()]
            } else {
                info.family
                    .parameters
                    .iter()
                    .zip(&row.values)
                    .map(|(fparam, val)| {
                        MatchPattern::Value(val.to_expression(program, fparam.carrier))
                    })
                    .collect()
            };
            let patterns_span = program.expression_table.insert_match_patterns(patterns);
            let value = make_row_call(program, row_idx);
            arms.push(TableMatchArm {
                patterns: patterns_span,
                guard: ExpressionHandle::invalid(),
                value,
                source_span: Default::default(),
            });
        }
        let arms_span = program.expression_table.insert_match_arms(arms);
        program
            .expression_table
            .insert(ExpressionNode::Match(TableMatchExpression {
                subjects: subjects_span,
                arms: arms_span,
            }))
    };

    let mut statement_nodes = HandleSpan::empty();
    program
        .statement_table
        .push_statement(&mut statement_nodes, StatementNode::Expression(body_expr));

    let parameters = program.state_parameters.insert_many(
        param_names
            .into_iter()
            .zip(param_types)
            .zip(param_symbols)
            .map(|((name, ty), sym)| StateParameter {
                symbol: sym,
                name: Identifier::generated(&name),
                type_reference: ty,
                ..Default::default()
            }),
    );
    let entry = State {
        symbol: entry_symbol,
        name: Identifier::generated("entry"),
        parameters,
        return_type: substituted.return_type,
        statement_nodes,
        ..Default::default()
    };
    let states = program.machine_states.insert_many([entry]);
    let machine_lifetime_parameters: Vec<Identifier> = if info.free_lifetimes.is_empty() {
        declared_lifetimes
    } else {
        let mut merged: Vec<Identifier> =
            Vec::with_capacity(info.free_lifetimes.len() + declared_lifetimes.len());
        merged.extend(info.free_lifetimes.iter().map(|(lt, _)| lt.clone()));
        for lt in declared_lifetimes {
            if !merged.contains(&lt) {
                merged.push(lt);
            }
        }
        merged
    };
    program.push_machine(Machine {
        symbol: machine_symbol,
        name: machine_name.clone(),
        body_is_present: true,
        lifetime_parameters: machine_lifetime_parameters,
        contracts: substituted.contracts,
        service_reach_row: substituted.service_reach_row,
        // Omit `invokes` so the lowered-form checker infers the exact union
        // of the row contracts' invocations plus `$callee.row_k` and forwards
        // them to callers.
        suspends: substituted.suspends,
        blocks: substituted.blocks,
        suspend_modality: substituted.suspend_modality,
        block_modality: substituted.block_modality,
        states,
        ..Default::default()
    });

    dispatch_machines.insert(contract, (machine_symbol, machine_name.clone()));
    Ok((machine_symbol, machine_name))
}

/// Each constrained type has one successor. A repeated handle proves a cycle.
/// Checkpoints at powers of two catch short cycles even in a large table.
pub(super) fn callable_contract_of(
    type_references: &crate::source_state::types::TypeReferenceTable,
    mut carrier: TypeReferenceHandle,
) -> Option<RuntimeCallableContractHandle> {
    let mut checkpoint = carrier;
    for step in 1..=type_references.type_reference_count() {
        if !type_references.contains_type_reference(carrier) {
            return None;
        }
        match type_references.type_reference(carrier) {
            TypeReferenceNode::Constrained { base_type, .. } => carrier = *base_type,
            TypeReferenceNode::Callable { contract } => return Some(*contract),
            _ => return None,
        }
        if carrier == checkpoint {
            return None;
        }
        if step.is_power_of_two() {
            checkpoint = carrier;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{ContractTable, callable_contract_of};
    use crate::source_state::callable_values::RuntimeCallableContractHandle;
    use crate::source_state::types::{TypeReferenceNode, TypeReferenceTable};

    #[test]
    fn contract_table_tracks_sparse_arena_indices_and_overwrites() {
        let mut table: ContractTable<u32> = ContractTable::default();
        assert!(table.is_empty());
        let first = RuntimeCallableContractHandle::from_parts(3, 1);
        let second = RuntimeCallableContractHandle::from_parts(12, 1);
        assert!(!table.contains(first));

        table.insert(first, 100);
        table.insert(second, 200);
        assert_eq!(table.len(), 2);
        assert_eq!(table.get(first), Some(&100));
        assert_eq!(table.get(second), Some(&200));

        table.insert(first, 150);
        assert_eq!(table.len(), 2);
        assert_eq!(table.get(first), Some(&150));
    }

    #[test]
    fn callable_contract_of_unwraps_constrained_chains_and_stops_on_cycles() {
        let mut table = TypeReferenceTable::default();
        let target_contract = RuntimeCallableContractHandle::from_parts(7, 1);
        let leaf = table.insert(TypeReferenceNode::Callable {
            contract: target_contract,
        });
        let mut current = leaf;
        for _ in 0..40 {
            current = table.insert(TypeReferenceNode::Constrained {
                base_type: current,
                constraints: Default::default(),
            });
        }
        assert_eq!(callable_contract_of(&table, current), Some(target_contract));
        table.replace_type_reference(
            leaf,
            TypeReferenceNode::Constrained {
                base_type: Default::default(),
                constraints: Default::default(),
            },
        );
        assert_eq!(callable_contract_of(&table, current), None);
        table.replace_type_reference(
            leaf,
            TypeReferenceNode::Constrained {
                base_type: current,
                constraints: Default::default(),
            },
        );
        assert_eq!(callable_contract_of(&table, current), None);

        let cycle_head = table.insert(TypeReferenceNode::Constrained {
            base_type: Default::default(),
            constraints: Default::default(),
        });
        table.replace_type_reference(
            cycle_head,
            TypeReferenceNode::Constrained {
                base_type: cycle_head,
                constraints: Default::default(),
            },
        );
        assert_eq!(callable_contract_of(&table, cycle_head), None);
    }

    #[test]
    fn identity_record_index_deduplicates_and_rehashes_cleanly() {
        let mut index = super::IdentityRecordIndex::default();
        let hash_a = index.lookup("family_a").unwrap_err();
        index.insert_with_hash(hash_a, "family_a".to_owned(), 0);
        let hash_b = index.lookup("family_b").unwrap_err();
        index.insert_with_hash(hash_b, "family_b".to_owned(), 1);
        assert_eq!(index.lookup("family_a"), Ok(0));
        assert_eq!(index.lookup("family_b"), Ok(1));

        for i in 2..26usize {
            let key = format!("family_{i}");
            let h = index.lookup(&key).unwrap_err();
            index.insert_with_hash(h, key.clone(), i);
            assert_eq!(index.lookup(&key), Ok(i));
        }
        assert!(index.slots.len() >= 64);
        assert_eq!(index.lookup("family_a"), Ok(0));
        assert_eq!(index.lookup("family_b"), Ok(1));
        assert!(index.lookup("missing").is_err());
    }
}
