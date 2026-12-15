//! Specialize and lower finite generic value-family contracts and machine values.
//!
//! Each finite-family callable contract (`machine<const Width: u32>() -> ... requires Width == 16 || Width == 32`)
//! expands to one closed row contract per canonical tuple in its declared
//! roster. Each `MachineValue` constructing that family specializes the
//! selected machine family at every tuple and lowers to a `[copy]` record of
//! ordinary closed callable descriptors (`row_0`, `row_1`, ...).
//!
//! Calls through a finite-family value lower after specialization completes:
//! - Static calls (`transform::<16>(input)`) project `transform.row_k` and invoke it directly
//!   under its closed row contract.
//! - Runtime calls (`transform::<width>(input)`) call a generated dispatch machine that
//!   retains the family's `requires`/`ensures`/operational contracts and
//!   dispatches by value match over the declared canonical tuple roster.

use crate::source_state::SubtreeEdges;
use crate::source_state::TypedTrees;
use crate::source_state::callable_values::{
    MachineValue, RuntimeCallBinding, RuntimeCallableContractHandle,
};
use crate::source_state::data::{
    DataDefinition, DataField, DataMember, DataProperties, TypeParameter,
};
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, MatchPattern, MemberSelection, StaticMachineArgument,
    TableCallExpression, TableMatchArm, TableMatchExpression, TableMemberExpression, TableNamePath,
    TableStructLiteral, TableStructLiteralField,
};
use crate::source_state::machine::{Machine, MachineBodyStatus};
use crate::source_state::name::Identifier;
use crate::source_state::signature::StateParameter;
use crate::source_state::state::State;
use crate::source_state::statement::StatementNode;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::HandleSpan;
use symbols::{Symbol, SymbolHandle, SymbolKind};
use typed_trees::finite_family::{
    FiniteCallableFamily, FiniteFamilyCarrier, FiniteFamilyMachineRow, FiniteFamilyValue,
};
use typed_trees::static_operand_binding::{Served, Stop, unserved};

use super::GeneratedMachines;
use super::application::specialize_application;
use super::sites::{Site, entered_machine};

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
    let contract = callable_contract_of(&program.type_reference_table, carrier);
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
    field_symbols: HandleSpan<Symbol>,
    field_names: Vec<Identifier>,
    row_contracts: Vec<RuntimeCallableContractHandle>,
}

impl LoweredRecord {
    fn row_member(&self, receiver: ExpressionHandle, row_index: usize) -> TableMemberExpression {
        let offset = u32::try_from(row_index).expect("finite family row exceeds the field span");
        TableMemberExpression {
            receiver,
            selection: MemberSelection::Field(self.field_symbols.handle_at(offset)),
            member: self.field_names[row_index].clone(),
            case_variant: None,
        }
    }
}

struct LoweredFamily {
    record_index: usize,
    free_lifetimes: Vec<(
        Identifier,
        Option<typed_trees::source_state::type_identity::LifetimeParameterIdentity>,
    )>,
    family: FiniteCallableFamily,
}

/// Only finite-family contracts have entries. Each arena slot holds a
/// one-based index into the packed rows, with zero reserved for absence.
struct ContractTable<T> {
    slots: Vec<u32>,
    entries: Vec<(RuntimeCallableContractHandle, T)>,
}

impl<T> Default for ContractTable<T> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            entries: Vec::new(),
        }
    }
}

impl<T> ContractTable<T> {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn contains(&self, handle: RuntimeCallableContractHandle) -> bool {
        self.get(handle).is_some()
    }

    fn get(&self, handle: RuntimeCallableContractHandle) -> Option<&T> {
        let slot = handle.arena_index().checked_sub(1)? as usize;
        let position = self.slots.get(slot)?.checked_sub(1)? as usize;
        let (stored, value) = &self.entries[position];
        (*stored == handle).then_some(value)
    }

    fn insert(&mut self, handle: RuntimeCallableContractHandle, value: T) {
        if !handle.is_valid() {
            return;
        }
        let slot = (handle.arena_index() - 1) as usize;
        if slot >= self.slots.len() {
            self.slots.resize(slot + 1, 0);
        }
        if let Some(position) = self.slots[slot].checked_sub(1) {
            self.entries[position as usize] = (handle, value);
        } else {
            self.entries.push((handle, value));
            self.slots[slot] = u32::try_from(self.entries.len())
                .expect("contract table exceeds arena index range");
        }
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

struct IdentityRecordEntry {
    hash: u64,
    key: String,
    record_index: usize,
}

/// Each probe slot holds a one-based entry handle. Zero is vacant, while
/// record zero is a valid result. Families without an identity skip the
/// index, so the entry position and record index can differ.
#[derive(Default)]
struct IdentityRecordIndex {
    entries: Vec<IdentityRecordEntry>,
    slots: Box<[u32]>,
}

impl IdentityRecordIndex {
    /// Reserve the next record on a miss. Records without a canonical key
    /// always get their own descriptor and consume no probe slots.
    fn record_index(&mut self, key: Option<String>, next_record: usize) -> usize {
        let Some(key) = key else {
            return next_record;
        };
        let hash = identity_key_hash(key.as_bytes());
        if self.slots.is_empty() {
            self.slots = vec![0; 8].into_boxed_slice();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.slots[slot] != 0 {
            let entry = &self.entries[(self.slots[slot] - 1) as usize];
            if entry.hash == hash && entry.key == key {
                return entry.record_index;
            }
            slot = (slot + 1) & mask;
        }

        self.entries.push(IdentityRecordEntry {
            hash,
            key,
            record_index: next_record,
        });
        if self.entries.len() <= self.slots.len() / 2 {
            // The probe already found the vacant slot for this key.
            self.slots[slot] =
                u32::try_from(self.entries.len()).expect("finite family identity handle overflow");
        } else {
            self.grow();
        }
        next_record
    }

    fn grow(&mut self) {
        self.slots = vec![0; self.slots.len() * 2].into_boxed_slice();
        let mask = self.slots.len() - 1;
        for (position, entry) in self.entries.iter().enumerate() {
            let mut slot = (entry.hash as usize) & mask;
            while self.slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] =
                u32::try_from(position + 1).expect("finite family identity handle overflow");
        }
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
                    .filter_map(|(ordinal, (lifetime, retained_region))| {
                        retained_region
                            .or_else(|| {
                                typed_trees::source_state::type_identity::lifetime_parameter_identity(
                                    program,
                                    lexical_owner,
                                    lifetime.as_str(),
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
            let record_index = by_identity.record_index(identity_key, records.len());
            if record_index == records.len() {
                let row_contracts = if free_lifetimes.is_empty() {
                    ensure_contract_rows(program, contract, &family)?
                } else {
                    let lifetime_remapping: Vec<(
                        Identifier,
                        Option<typed_trees::source_state::type_identity::LifetimeParameterIdentity>,
                        Identifier,
                    )> = free_lifetimes
                        .iter()
                        .enumerate()
                        .map(|(ordinal, (lifetime, source))| {
                            (
                                lifetime.clone(),
                                *source,
                                Identifier::generated(format!("'$lt{ordinal}")),
                            )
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
                let spelling = format!("$finite_family_{record_index}");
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
                let field_symbols = program.symbols.insert_generated_children_from(
                    record_symbol,
                    field_names
                        .iter()
                        .map(|name| (declared_symbol, SymbolKind::Field, name.as_str())),
                );
                let types = &mut program.tables.type_reference_table;
                let members = field_symbols
                    .handles()
                    .zip(&field_names)
                    .zip(&row_contracts)
                    .map(|((symbol, name), &contract)| {
                        DataMember::Field(DataField {
                            symbol,
                            name: name.clone(),
                            type_reference: types.insert(TypeReferenceNode::Callable { contract }),
                            ..Default::default()
                        })
                    });
                let members_span = program.tables.data_members.insert_many(members);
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
                records.push(LoweredRecord {
                    record_symbol,
                    record_name,
                    field_symbols,
                    field_names,
                    row_contracts,
                });
            }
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

    // Later phases use record indices and no longer need the canonical keys.
    drop(by_identity);
    if lowered.is_empty() {
        return Ok(());
    }

    // Phase 2: rewrite each specialized finite-family `MachineValue` into a
    // `StructLiteral` constructing its descriptor record from closed row
    // `MachineValue`s.
    if !program.finite_family_tables.machine_values.is_empty() {
        let machine_value_entries =
            std::mem::take(&mut program.finite_family_tables.machine_values);
        let mut fields = Vec::new();
        for entry in &machine_value_entries {
            let Some((type_reference, conformance, requirement, requirement_binding, record_index)) =
                (match program.expression_table.expression(entry.expression) {
                    ExpressionNode::MachineValue(value) => {
                        let contract = callable_contract_of(
                            &program.type_reference_table,
                            value.type_reference,
                        );
                        lowered.get(contract).map(|info| {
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
            fields.reserve(entry.rows.len());
            for (((row, &row_contract), field_symbol), field_name) in entry
                .rows
                .iter()
                .zip(&record.row_contracts)
                .zip(record.field_symbols.handles())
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
            let fields_span = program
                .expression_table
                .insert_struct_fields(fields.drain(..));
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
    let mut expression_calls = Vec::new();
    let mut statement_calls = Vec::new();
    for position in 0..machine_count {
        let machine = &program.machines()[position];
        if machine.body_status == MachineBodyStatus::Deferred {
            continue;
        }
        // Keep the declaration span across expression and statement rewrites.
        // Only unresolved const arguments need to inspect the binders.
        let enclosing_parameters = machine.type_parameters;
        for state in program.machine_states(machine) {
            for statement_handle in state.statement_nodes.handles() {
                let statement = program.statement_table.statement(statement_handle);
                if let StatementNode::Call(call) = statement
                    && let Some(binding) = call.runtime_call
                    && lowered.contains(binding.contract)
                {
                    statement_calls.push((
                        Site::Statement(statement_handle),
                        binding,
                        enclosing_parameters,
                    ));
                }
                for (_, root) in program.tables.expression_roots(statement) {
                    if !root.is_valid() {
                        continue;
                    }
                    program.subtree_for_each(
                        root,
                        SubtreeEdges::default(),
                        |expression_handle, node| {
                            if let ExpressionNode::Call(call) = node
                                && let Some(binding) = call.runtime_call
                                && lowered.contains(binding.contract)
                            {
                                expression_calls.push((
                                    Site::Expression(expression_handle),
                                    binding,
                                    enclosing_parameters,
                                ));
                            }
                        },
                    );
                }
            }
        }
    }

    // Preserve the existing expression-before-statement specialization order.
    let mut scratch = FamilyArgumentScratch::default();
    for (site, binding, enclosing_parameters) in expression_calls.into_iter().chain(statement_calls)
    {
        let Some(info) = lowered.get(binding.contract) else {
            continue;
        };
        let record = &records[info.record_index];
        match classify_site_arguments(
            program,
            site,
            &info.family,
            enclosing_parameters,
            &mut scratch,
        )? {
            CallDispatchKind::StaticRow(row_index) => {
                let member = program.expression_table.insert(ExpressionNode::Member(
                    record.row_member(binding.callee, row_index),
                ));
                let runtime_call = match site {
                    Site::Expression(handle) => {
                        let ExpressionNode::Call(call) =
                            program.expression_table.expression_mut(handle)
                        else {
                            continue;
                        };
                        call.authored_machine_application = Default::default();
                        call.machine_arguments = Box::default();
                        &mut call.runtime_call
                    }
                    Site::Statement(handle) => {
                        let Some(call) = program.statement_table.call_mut(handle) else {
                            continue;
                        };
                        call.authored_machine_application = Default::default();
                        call.machine_arguments = Box::default();
                        &mut call.runtime_call
                    }
                    Site::MachineValue(_) => continue,
                };
                if let Some(runtime_call) = runtime_call {
                    runtime_call.callee = member;
                    runtime_call.contract = record.row_contracts[row_index];
                }
            }
            CallDispatchKind::RuntimeValues(index_arguments) => {
                let (dispatch_symbol, dispatch_name) = ensure_dispatch_machine(
                    program,
                    binding.contract,
                    info,
                    record,
                    &mut dispatch_machines,
                )?;
                rewrite_runtime_dispatch(
                    program,
                    site,
                    binding.callee,
                    index_arguments,
                    dispatch_symbol,
                    dispatch_name,
                );
            }
        }
    }
    Ok(())
}

fn classify_site_arguments<'scratch>(
    program: &mut TypedTrees,
    site: Site,
    family: &FiniteCallableFamily,
    enclosing_parameters: HandleSpan<TypeParameter>,
    scratch: &'scratch mut FamilyArgumentScratch,
) -> Served<CallDispatchKind<'scratch>> {
    // Classification can insert expressions. Move the box across the mutable
    // borrow and restore it before propagating a refusal.
    let fields = site
        .static_fields_mut(program)
        .ok_or(Stop::Defect("missing finite-family call site"))?;
    let arguments = std::mem::take(fields.arguments);
    let dispatch =
        classify_call_arguments(program, family, &arguments, enclosing_parameters, scratch);
    let fields = site.static_fields_mut(program).ok_or(Stop::Defect(
        "finite-family classification lost the call site",
    ))?;
    *fields.arguments = arguments;
    dispatch
}

fn rewrite_runtime_dispatch(
    program: &mut TypedTrees,
    site: Site,
    callee: ExpressionHandle,
    index_arguments: &[ExpressionHandle],
    dispatch_symbol: SymbolHandle,
    dispatch_name: Identifier,
) {
    // The spans index separate columns even though both contain expression handles.
    let prefix = std::iter::once(callee).chain(index_arguments.iter().copied());
    let selection = match site {
        Site::Expression(handle) => {
            let table = &mut program.expression_table;
            let ExpressionNode::Call(call) = table.expression(handle) else {
                return;
            };
            let original = call.arguments;
            let mut arguments = table.insert_expression_handles(prefix);
            for position in 0..original.len() {
                let argument = table.expression_handles(original)[position];
                table.push_expression_handle(&mut arguments, argument);
            }
            let ExpressionNode::Call(call) = table.expression_mut(handle) else {
                return;
            };
            call.runtime_call = None;
            call.authored_call_binding = None;
            call.target_symbol = dispatch_symbol;
            call.target = dispatch_name;
            call.authored_machine_application = Default::default();
            call.machine_arguments = Box::default();
            call.arguments = arguments;
            call.authored_call_selection
        }
        Site::Statement(handle) => {
            let table = &mut program.statement_table;
            let Some(call) = table.statement(handle).as_call() else {
                return;
            };
            let original = call.arguments;
            let mut arguments = table.insert_expression_handles(prefix);
            for position in 0..original.len() {
                let argument = table.expression_handles(original)[position];
                table.push_expression_handle(&mut arguments, argument);
            }
            let Some(call) = table.call_mut(handle) else {
                return;
            };
            call.runtime_call = None;
            call.target_symbol = dispatch_symbol;
            call.target = dispatch_name;
            call.authored_machine_application = Default::default();
            call.machine_arguments = Box::default();
            call.arguments = arguments;
            call.authored_call_selection
        }
        Site::MachineValue(_) => return,
    };
    if let Some(occurrence) = selection {
        let _ = program.finalize_authored_declaration_selection(
            occurrence,
            source_declarations::declaration_selection::AuthoredDeclarationSelectionLateBinding::CheckedCall,
            dispatch_symbol,
        );
    }
}

// Reuse the tuple and runtime handle storage across all sites in this pass.
// An all-static call never needs runtime storage.
#[derive(Default)]
struct FamilyArgumentScratch {
    static_values: Vec<FiniteFamilyValue>,
    runtime_arguments: Vec<ExpressionHandle>,
}

enum CallDispatchKind<'scratch> {
    StaticRow(usize),
    RuntimeValues(&'scratch [ExpressionHandle]),
}

fn is_enclosing_static_parameter(
    program: &TypedTrees,
    enclosing_parameters: HandleSpan<TypeParameter>,
    symbol: SymbolHandle,
) -> bool {
    symbol.is_valid()
        && program
            .data_type_parameters
            .span_or_empty(enclosing_parameters)
            .iter()
            .any(|parameter| parameter.symbol == symbol && parameter.kind.is_const_or_value())
}

fn classify_call_arguments<'scratch>(
    program: &mut TypedTrees,
    family: &FiniteCallableFamily,
    arguments: &[StaticMachineArgument],
    enclosing_parameters: HandleSpan<TypeParameter>,
    scratch: &'scratch mut FamilyArgumentScratch,
) -> Served<CallDispatchKind<'scratch>> {
    let FamilyArgumentScratch {
        static_values,
        runtime_arguments,
    } = scratch;
    static_values.clear();
    runtime_arguments.clear();
    if arguments.len() != family.parameters.len() {
        return Err(Stop::Rejected(format!(
            "finite-family callable expects {} family argument(s), got {}",
            family.parameters.len(),
            arguments.len()
        )));
    }
    for (argument, parameter) in arguments.iter().zip(&family.parameters) {
        if let Some(value) = extract_argument_static_value(program, argument, parameter.carrier) {
            if runtime_arguments.is_empty() {
                if static_values.is_empty() {
                    static_values.reserve(arguments.len());
                }
                static_values.push(value);
            } else {
                runtime_arguments.push(value.to_expression(program, parameter.carrier));
            }
            continue;
        }
        if parameter.is_const
            && !is_enclosing_static_parameter(program, enclosing_parameters, argument.symbol)
        {
            return Err(Stop::Rejected(format!(
                "cannot pass a runtime value to `const` finite-family parameter `{}`",
                parameter.name.as_str()
            )));
        }
        let source = runtime_argument_source(program, argument).ok_or_else(|| {
            Stop::Rejected(format!(
                "finite-family runtime argument for `{}` is not a valid value expression",
                parameter.name.as_str()
            ))
        })?;
        if runtime_arguments.is_empty() {
            runtime_arguments.reserve(arguments.len());
            for (value, prefix_parameter) in static_values.drain(..).zip(&family.parameters) {
                runtime_arguments.push(value.to_expression(program, prefix_parameter.carrier));
            }
        }
        runtime_arguments.push(match source {
            RuntimeArgumentSource::Expression(expression) => expression,
            RuntimeArgumentSource::Symbol(symbol) => {
                let name = argument
                    .path
                    .last()
                    .cloned()
                    .unwrap_or_else(|| Identifier::generated(program.symbols.name(symbol)));
                insert_parameter_reference(program, name, symbol)
            }
        });
    }
    if !runtime_arguments.is_empty() {
        return Ok(CallDispatchKind::RuntimeValues(runtime_arguments));
    }
    let Some(index) = family.row_index(static_values) else {
        return Err(Stop::Rejected(
            "static argument tuple is not in the declared finite family roster".to_owned(),
        ));
    };
    Ok(CallDispatchKind::StaticRow(index))
}

fn insert_parameter_reference(
    program: &mut TypedTrees,
    name: Identifier,
    symbol: SymbolHandle,
) -> ExpressionHandle {
    let mut members = HandleSpan::empty();
    program
        .expression_table
        .push_name_path_member(&mut members, name);
    let mut member_symbols = HandleSpan::empty();
    program
        .expression_table
        .push_name_path_member_symbol(&mut member_symbols, symbol);
    program
        .expression_table
        .insert(ExpressionNode::Name(TableNamePath::new(
            members,
            member_symbols,
            symbol,
            symbol,
        )))
}

enum RuntimeArgumentSource {
    Symbol(SymbolHandle),
    Expression(ExpressionHandle),
}

fn runtime_argument_source(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
) -> Option<RuntimeArgumentSource> {
    if argument.symbol.is_valid() {
        return Some(RuntimeArgumentSource::Symbol(argument.symbol));
    }
    if program
        .type_reference_table
        .contains_type_reference(argument.type_reference)
        && let TypeReferenceNode::ConstExpression(expression) = *program
            .type_reference_table
            .type_reference(argument.type_reference)
        && program.expression_table.expression_is_valid(expression)
    {
        return Some(RuntimeArgumentSource::Expression(expression));
    }
    None
}

fn extract_argument_static_value(
    program: &TypedTrees,
    argument: &StaticMachineArgument,
    carrier: FiniteFamilyCarrier,
) -> Option<FiniteFamilyValue> {
    if let Some(literal) = &argument.const_literal
        && let FiniteFamilyCarrier::Integer(landed) = carrier
    {
        let value = literal.value_bignum()?;
        if landed.admits(&value) {
            return Some(FiniteFamilyValue::Integer(value));
        }
        return None;
    }
    if argument.type_reference.is_valid()
        && let Some(value) = program.extract_static_family_value(argument.type_reference, carrier)
    {
        return Some(value);
    }
    if let Some(value) = program.extract_const_symbol_family_value(argument.symbol, carrier) {
        return Some(value);
    }
    if carrier == FiniteFamilyCarrier::Boolean && argument.path.len() == 1 {
        match argument.path[0].as_str() {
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
    let signature = &program.runtime_callable_contracts.get(contract).signature;
    let origin = signature.symbol;
    let ordinary_start = 1 + info.family.parameters.len();
    let parameter_count = ordinary_start + signature.parameters.len();
    let mut parameters = Vec::with_capacity(parameter_count);
    parameters.push(StateParameter {
        name: Identifier::generated_static("$callee"),
        ..Default::default()
    });
    for (index, parameter) in info.family.parameters.iter().enumerate() {
        parameters.push(StateParameter {
            symbol: parameter.symbol,
            name: Identifier::generated(format!("$idx_{index}")),
            type_reference: parameter.type_reference,
            ..Default::default()
        });
    }
    for parameter in program.state_signature_parameters(signature) {
        parameters.push(StateParameter {
            symbol: parameter.symbol,
            name: parameter.name.clone(),
            ..Default::default()
        });
    }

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

    parameters[0].type_reference = program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: record.record_symbol,
            name: record.record_name.clone(),
        });

    let parameter_symbols = program.symbols.insert_generated_children_from(
        entry_symbol,
        parameters
            .iter()
            .map(|parameter| (origin, SymbolKind::Parameter, parameter.name.as_str())),
    );
    // The signature's own symbol maps to the entry state. Slot zero holds
    // the callee, which has no corresponding source parameter.
    let mut symbol_pairs = Vec::with_capacity(parameter_count);
    symbol_pairs.push((origin, entry_symbol));
    parameters[0].symbol = parameter_symbols.handle_at(0);
    for (parameter, symbol) in parameters[1..]
        .iter_mut()
        .zip(parameter_symbols.suffix(1).handles())
    {
        symbol_pairs.push((parameter.symbol, symbol));
        parameter.symbol = symbol;
    }

    let substituted = program
        .remap_finite_family_dispatch_signature(
            contract,
            machine_symbol,
            symbol_pairs,
            &info.free_lifetimes,
        )
        .map_err(unserved)?;

    let (prefix, ordinary_parameters) = parameters.split_at_mut(ordinary_start);
    let callee = &prefix[0];
    let index_parameters = &prefix[1..];
    for (parameter, substituted_parameter) in ordinary_parameters
        .iter_mut()
        .zip(program.state_signature_parameters(&substituted))
    {
        parameter.type_reference = substituted_parameter.type_reference;
    }

    let origin_span = program
        .symbols
        .symbol_provenance_source_span(origin)
        .unwrap_or_default();

    // Build the body expression: match over `($idx_0, ...)` dispatching to
    // `($callee.row_i)(p_0, ...)`.
    let make_row_call = |program: &mut TypedTrees, row_index: usize| -> ExpressionHandle {
        let callee_expression =
            insert_parameter_reference(program, callee.name.clone(), callee.symbol);
        let member_expression = program.expression_table.insert(ExpressionNode::Member(
            record.row_member(callee_expression, row_index),
        ));
        let mut arguments = HandleSpan::empty();
        for parameter in ordinary_parameters.iter() {
            let argument =
                insert_parameter_reference(program, parameter.name.clone(), parameter.symbol);
            program
                .expression_table
                .push_expression_handle(&mut arguments, argument);
        }
        let occurrence = program
            .record_late_bound_authored_declaration_selection(
                origin_span,
                source_declarations::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
                source_declarations::declaration_selection::AuthoredDeclarationSelectionKind::Call,
                source_declarations::declaration_selection::AuthoredDeclarationSelectionLateBinding::CheckedCall,
            )
            .ok();
        let call_expression = program
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                runtime_call: Some(RuntimeCallBinding {
                    callee: member_expression,
                    contract: record.row_contracts[row_index],
                }),
                authored_call_selection: occurrence,
                target: Identifier::generated_static("$callable"),
                arguments,
                ..Default::default()
            })));
        if let Some(occurrence) = occurrence {
            program
                .expression_table
                .attach_authored_selection_occurrences(call_expression, [occurrence]);
        }
        call_expression
    };

    let body_expression = if record.row_contracts.len() == 1 {
        make_row_call(program, 0)
    } else {
        let mut captures = Vec::with_capacity(index_parameters.len());
        for parameter in index_parameters {
            let index_expression =
                insert_parameter_reference(program, parameter.name.clone(), parameter.symbol);
            captures.push(
                program
                    .expression_table
                    .insert_match_subject(index_expression),
            );
        }
        let subjects_span = program.expression_table.insert_match_captures(captures);
        let last_row = record.row_contracts.len() - 1;
        let mut arms = Vec::with_capacity(record.row_contracts.len());
        // Materializing values also borrows the expression table. Stage one
        // row at a time and drain it into the arena without losing capacity.
        let mut patterns = Vec::with_capacity(index_parameters.len());
        for (row_index, row) in info.family.rows.iter().enumerate() {
            if row_index == last_row {
                patterns.resize(index_parameters.len(), MatchPattern::Wildcard);
            } else {
                for (parameter, value) in info.family.parameters.iter().zip(&row.values) {
                    let expression = value.to_expression(program, parameter.carrier);
                    patterns.push(MatchPattern::Value(expression));
                }
            }
            let patterns_span = program
                .expression_table
                .insert_match_patterns(patterns.drain(..));
            let value = make_row_call(program, row_index);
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
    program.statement_table.push_statement(
        &mut statement_nodes,
        StatementNode::Expression(body_expression),
    );

    let parameters = program.state_parameters.insert_many(parameters);
    let entry = State {
        symbol: entry_symbol,
        name: Identifier::generated_static("entry"),
        parameters,
        return_type: substituted.return_type,
        statement_nodes,
        ..Default::default()
    };
    let states = program.machine_states.insert_many([entry]);
    let machine_lifetime_parameters = dispatch_lifetime_parameters(
        info.free_lifetimes.iter().map(|(name, _)| name.clone()),
        substituted.lifetime_parameters,
    );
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

/// Rigid lifetime remapping assigns ordinals in free-lifetime order.
/// Keep that prefix and move the remaining signature binders after it.
fn dispatch_lifetime_parameters(
    free: impl ExactSizeIterator<Item = Identifier>,
    declared: Vec<Identifier>,
) -> Vec<Identifier> {
    if free.len() == 0 {
        return declared;
    }
    let mut merged = Vec::with_capacity(free.len() + declared.len());
    merged.extend(free);
    for lifetime in declared {
        if !merged.contains(&lifetime) {
            merged.push(lifetime);
        }
    }
    merged
}

/// Each constrained type has one successor. A repeated handle proves a cycle.
/// Checkpoints at powers of two catch short cycles even in a large table.
pub(super) fn callable_contract_of(
    type_references: &crate::source_state::types::TypeReferenceTable,
    mut carrier: TypeReferenceHandle,
) -> RuntimeCallableContractHandle {
    let mut checkpoint = carrier;
    for step in 1..=type_references.type_reference_count() {
        if !type_references.contains_type_reference(carrier) {
            break;
        }
        match type_references.type_reference(carrier) {
            TypeReferenceNode::Constrained { base_type, .. } => carrier = *base_type,
            TypeReferenceNode::Callable { contract } if contract.is_valid() => return *contract,
            _ => break,
        }
        if carrier == checkpoint {
            break;
        }
        if step.is_power_of_two() {
            checkpoint = carrier;
        }
    }
    RuntimeCallableContractHandle::invalid()
}

#[cfg(test)]
mod tests {
    use super::{ContractTable, callable_contract_of};
    use crate::source_state::callable_values::RuntimeCallableContractHandle;
    use crate::source_state::types::{TypeReferenceNode, TypeReferenceTable};

    #[test]
    fn row_member_preserves_field_generation_and_last_symbol() {
        use super::*;
        let field_symbols = HandleSpan::from_parts(SymbolHandle::from_parts(u32::MAX - 2, 7), 3);
        let record = LoweredRecord {
            record_symbol: SymbolHandle::invalid(),
            record_name: Identifier::generated_static("TransformFamily"),
            field_symbols,
            field_names: (0..3)
                .map(|position| Identifier::generated(format!("row_{position}")))
                .collect(),
            row_contracts: vec![RuntimeCallableContractHandle::invalid(); 3],
        };
        let receiver = ExpressionHandle::from_arena_index(1);
        for (position, symbol) in field_symbols.handles().enumerate() {
            let member = record.row_member(receiver, position);
            assert_eq!(member.receiver, receiver);
            assert_eq!(member.member.as_str(), format!("row_{position}"));
            assert_eq!(member.selection.field_symbol(), symbol);
        }
        assert_eq!(
            record.row_member(receiver, 2).selection.field_symbol(),
            SymbolHandle::from_parts(u32::MAX, 7)
        );
    }

    #[test]
    fn dispatch_parameters_keep_index_order_and_forward_ordinary_symbols() {
        check_dispatch_layout(&["row_0"]);
    }

    #[test]
    fn dispatch_patterns_keep_each_tuple_and_end_with_wildcards() {
        check_dispatch_layout(&["row_0", "row_1", "row_2"]);
    }

    fn check_dispatch_layout(row_names: &[&'static str]) {
        use super::*;
        use crate::source_state::callable_values::RuntimeCallableContract;
        use crate::source_state::signature::StateSignature;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::SymbolNameRef;
        use typed_trees::finite_family::{FiniteFamilyParameter, FiniteFamilyRow};

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = builder.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("transform")),
                (SymbolKind::Data, SymbolNameRef::Static("TransformFamily")),
                (SymbolKind::Data, SymbolNameRef::Static("bool")),
            ],
        );
        let origin = declarations.handle_at(0);
        let record_symbol = declarations.handle_at(1);
        let field_symbols = builder.insert_children(
            record_symbol,
            row_names
                .iter()
                .map(|name| (SymbolKind::Field, SymbolNameRef::Static(name))),
        );
        let names: Vec<_> = (0..322)
            .map(|position| format!("input_{position}"))
            .collect();
        let symbols = builder.insert_children(
            origin,
            names
                .iter()
                .map(|name| (SymbolKind::Parameter, SymbolNameRef::Borrowed(name))),
        );
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let boolean = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: declarations.handle_at(2),
                name: Identifier::generated_static("bool"),
            });
        let parameters = program.state_parameters.insert_many(
            symbols
                .suffix(65)
                .handles()
                .zip(&names[65..])
                .map(|(symbol, name)| StateParameter {
                    symbol,
                    name: Identifier::generated(name),
                    type_reference: unit,
                    ..Default::default()
                }),
        );
        let contract = program
            .runtime_callable_contracts
            .insert(RuntimeCallableContract {
                signature: StateSignature {
                    symbol: origin,
                    parameters,
                    return_type: unit,
                    ..Default::default()
                },
                ..Default::default()
            });
        let info = LoweredFamily {
            record_index: 0,
            free_lifetimes: Vec::new(),
            family: FiniteCallableFamily {
                parameters: symbols
                    .handles()
                    .take(65)
                    .zip(&names)
                    .map(|(symbol, name)| FiniteFamilyParameter {
                        symbol,
                        name: Identifier::generated(name),
                        carrier: FiniteFamilyCarrier::Boolean,
                        type_reference: boolean,
                        is_const: false,
                    })
                    .collect(),
                rows: (0..row_names.len())
                    .map(|row_index| FiniteFamilyRow {
                        values: (0..65)
                            .map(|position| FiniteFamilyValue::Boolean(position == row_index))
                            .collect(),
                    })
                    .collect(),
            },
        };
        let record = LoweredRecord {
            record_symbol,
            record_name: Identifier::generated_static("TransformFamily"),
            field_symbols,
            field_names: row_names
                .iter()
                .copied()
                .map(Identifier::generated_static)
                .collect(),
            row_contracts: vec![contract; row_names.len()],
        };
        let (machine_symbol, _) = ensure_dispatch_machine(
            &mut program,
            contract,
            &info,
            &record,
            &mut ContractTable::default(),
        )
        .unwrap();
        let machine = program.machine_by_symbol(machine_symbol).unwrap();
        let entry = &program.machine_states(machine)[0];
        let parameters = program.state_parameters(entry);
        assert_eq!(parameters.len(), 323);
        assert_eq!(parameters[0].name.as_str(), "$callee");
        assert_eq!(parameters[1].name.as_str(), "$idx_0");
        assert_eq!(parameters[65].name.as_str(), "$idx_64");
        assert_eq!(parameters[65].type_reference, boolean);
        let StatementNode::Expression(body) = program
            .statement_table
            .statement(entry.statement_nodes.start())
        else {
            panic!("expected dispatch body")
        };
        let expressions = &program.expression_table;
        let first_call = if row_names.len() == 1 {
            *body
        } else {
            let ExpressionNode::Match(dispatch) = expressions.expression(*body) else {
                panic!("expected a multi-row dispatch match")
            };
            let arms = expressions.match_arms(dispatch.arms);
            assert_eq!(arms.len(), row_names.len());
            for (row_index, arm) in arms.iter().enumerate() {
                let patterns = expressions.match_patterns(arm.patterns);
                assert_eq!(patterns.len(), 65);
                for (position, pattern) in patterns.iter().enumerate() {
                    if row_index + 1 == arms.len() {
                        assert!(matches!(pattern, MatchPattern::Wildcard));
                    } else {
                        let MatchPattern::Value(value) = pattern else {
                            panic!("expected a tuple value")
                        };
                        assert!(
                            matches!(expressions.expression(*value), ExpressionNode::Boolean(enabled) if *enabled == (position == row_index))
                        );
                    }
                }
            }
            arms[0].value
        };
        let ExpressionNode::Call(call) = expressions.expression(first_call) else {
            panic!("expected a row call")
        };
        assert_eq!(call.runtime_call.unwrap().contract, contract);
        let callee = call.runtime_call.unwrap().callee;
        let ExpressionNode::Member(selected) = expressions.expression(callee) else {
            panic!("expected a record field projection");
        };
        assert_eq!(selected.selection.field_symbol(), field_symbols.start());
        assert_eq!(selected.member.as_str(), "row_0");
        let arguments = expressions.expression_handles(call.arguments);
        assert_eq!(arguments.len(), 257);
        for (position, &argument) in arguments.iter().enumerate() {
            let parameter = &parameters[66 + position];
            assert_eq!(parameter.name.as_str(), names[65 + position]);
            assert!(matches!(
                program
                    .type_reference_table
                    .type_reference(parameter.type_reference),
                TypeReferenceNode::Unit
            ));
            assert_eq!(program.symbols.get(parameter.symbol).parent, entry.symbol);
            let (path, name) = expressions.single_name_member(argument).unwrap();
            assert_eq!(name, &parameter.name);
            assert_eq!(path.symbol, parameter.symbol);
            assert_eq!(path.head_symbol, parameter.symbol);
            assert_eq!(
                expressions.name_path_member_symbols(path.member_symbols),
                &[parameter.symbol]
            );
        }
    }

    #[test]
    fn dispatch_lifetime_parameters_preserve_free_ordinals_and_reuse_declared_storage() {
        use super::{Identifier, dispatch_lifetime_parameters};
        let outer = Identifier::generated("outer");
        let shared = Identifier::generated("shared");
        let local = Identifier::generated("local");
        let declared = vec![shared.clone(), local.clone(), local.clone()];
        let storage = declared.as_ptr();
        let direct = dispatch_lifetime_parameters(std::iter::empty(), declared);
        assert_eq!(direct.as_ptr(), storage);
        assert_eq!(direct, [shared.clone(), local.clone(), local.clone()]);
        let free = [outer.clone(), shared.clone()];
        let merged = dispatch_lifetime_parameters(free.into_iter(), direct);
        assert_eq!(merged, [outer, shared, local]);
    }

    #[test]
    fn enclosing_static_parameters_use_only_the_current_machine_declarations() {
        use super::*;
        use crate::source_state::data::TypeParameterKind;

        let mut program = TypedTrees::default();
        let width = SymbolHandle::from_arena_index(1);
        let height = SymbolHandle::from_arena_index(2);
        let element = SymbolHandle::from_arena_index(3);
        let implementation = SymbolHandle::from_arena_index(4);
        let other_width = SymbolHandle::from_arena_index(5);
        let type_reference = TypeReferenceHandle::invalid();
        let parameter = |symbol, kind| TypeParameter {
            symbol,
            kind,
            ..Default::default()
        };
        let declared = program.data_type_parameters.insert_many([
            parameter(element, TypeParameterKind::Type),
            parameter(width, TypeParameterKind::Const { type_reference }),
            parameter(implementation, TypeParameterKind::Implementation),
            parameter(height, TypeParameterKind::Value { type_reference }),
        ]);
        let other = program.data_type_parameters.insert_many([parameter(
            other_width,
            TypeParameterKind::Const { type_reference },
        )]);
        assert!(is_enclosing_static_parameter(&program, declared, width));
        assert!(is_enclosing_static_parameter(&program, declared, height));
        assert!(!is_enclosing_static_parameter(&program, declared, element));
        assert!(!is_enclosing_static_parameter(
            &program,
            declared,
            implementation
        ));
        assert!(!is_enclosing_static_parameter(
            &program,
            declared,
            other_width
        ));
        assert!(is_enclosing_static_parameter(&program, other, other_width));
        assert!(!is_enclosing_static_parameter(
            &program,
            HandleSpan::empty(),
            width
        ));
        assert!(!is_enclosing_static_parameter(
            &program,
            declared,
            SymbolHandle::invalid()
        ));
    }

    #[test]
    fn runtime_argument_requires_a_live_const_expression() {
        use super::*;
        let mut program = TypedTrees::default();
        let expression = program
            .expression_table
            .insert(ExpressionNode::Boolean(true));
        let stale_expression =
            ExpressionHandle::from_parts(expression.arena_index(), expression.generation() + 1);
        let mut reference_to = |handle| {
            program
                .type_reference_table
                .insert(TypeReferenceNode::ConstExpression(handle))
        };
        let absent = reference_to(ExpressionHandle::invalid());
        let stale = reference_to(stale_expression);
        let live = reference_to(expression);
        let source = |type_reference| {
            runtime_argument_source(
                &program,
                &StaticMachineArgument {
                    type_reference,
                    ..Default::default()
                },
            )
        };
        for invalid in [
            TypeReferenceHandle::invalid(),
            TypeReferenceHandle::from_parts(live.arena_index() + 1, live.generation()),
            TypeReferenceHandle::from_parts(live.arena_index(), live.generation() + 1),
            absent,
            stale,
        ] {
            assert!(source(invalid).is_none());
        }
        assert!(matches!(
            source(live),
            Some(RuntimeArgumentSource::Expression(handle)) if handle == expression
        ));
    }

    #[test]
    fn family_arguments_reuse_storage_across_wide_static_and_runtime_calls() {
        use super::*;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::SymbolNameRef;
        use typed_trees::finite_family::{FiniteFamilyParameter, FiniteFamilyRow};

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let symbol = builder
            .insert_children(
                root,
                [(SymbolKind::Parameter, SymbolNameRef::Static("visible"))],
            )
            .handle_at(0);
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let mut scratch = FamilyArgumentScratch::default();
        let parameter = FiniteFamilyParameter {
            symbol: SymbolHandle::invalid(),
            name: Identifier::generated("enabled"),
            carrier: FiniteFamilyCarrier::Boolean,
            type_reference: TypeReferenceHandle::invalid(),
            is_const: false,
        };
        let mut family = FiniteCallableFamily {
            parameters: vec![parameter; 17],
            rows: vec![FiniteFamilyRow {
                values: vec![FiniteFamilyValue::Boolean(true); 17],
            }],
        };
        let enabled = StaticMachineArgument {
            path: Box::new([Identifier::generated("true")]),
            ..Default::default()
        };
        let mut arguments = vec![enabled.clone(); 17];
        assert!(matches!(
            classify_call_arguments(
                &mut program,
                &family,
                &arguments,
                HandleSpan::empty(),
                &mut scratch
            ),
            Ok(CallDispatchKind::StaticRow(0))
        ));
        let tuple_storage = scratch.static_values.as_ptr();
        assert_eq!(scratch.runtime_arguments.capacity(), 0);
        arguments[8] = StaticMachineArgument {
            symbol,
            ..Default::default()
        };
        family.parameters[8].is_const = true;
        let enclosing_parameters = program.data_type_parameters.insert_many([TypeParameter {
            symbol,
            kind: crate::source_state::data::TypeParameterKind::Value {
                type_reference: TypeReferenceHandle::invalid(),
            },
            ..Default::default()
        }]);
        let Ok(CallDispatchKind::RuntimeValues(handles)) = classify_call_arguments(
            &mut program,
            &family,
            &arguments,
            enclosing_parameters,
            &mut scratch,
        ) else {
            panic!("enclosing parameter should select runtime dispatch");
        };
        assert_eq!(handles.len(), 17);
        assert!(matches!(
            program.expression_table.expression(handles[7]),
            ExpressionNode::Boolean(true)
        ));
        assert_eq!(
            program
                .expression_table
                .single_name_member(handles[8])
                .unwrap()
                .1
                .as_str(),
            "visible"
        );
        assert!(matches!(
            program.expression_table.expression(handles[9]),
            ExpressionNode::Boolean(true)
        ));
        let runtime_storage = handles.as_ptr();
        arguments[8] = enabled;
        assert!(matches!(
            classify_call_arguments(
                &mut program,
                &family,
                &arguments,
                HandleSpan::empty(),
                &mut scratch
            ),
            Ok(CallDispatchKind::StaticRow(0))
        ));
        assert_eq!(scratch.static_values.as_ptr(), tuple_storage);
        assert!(scratch.runtime_arguments.is_empty());
        assert_eq!(scratch.runtime_arguments.as_ptr(), runtime_storage);

        // A stale reference is the first failure, ahead of a later const violation.
        arguments[1] = StaticMachineArgument {
            type_reference: TypeReferenceHandle::from_parts(13, 1),
            ..Default::default()
        };
        arguments[8] = StaticMachineArgument::default();
        let before = program.expression_table.expression_count();
        assert!(matches!(
            classify_call_arguments(&mut program, &family, &arguments, HandleSpan::empty(), &mut scratch),
            Err(Stop::Rejected(reason)) if reason.contains("not a valid value expression")
        ));
        assert_eq!(program.expression_table.expression_count(), before);
    }

    #[test]
    fn runtime_dispatch_keeps_static_arguments_on_refusal() {
        use super::*;
        let mut program = TypedTrees::default();
        let family = FiniteCallableFamily {
            parameters: Vec::new(),
            rows: Vec::new(),
        };
        let arguments = vec![StaticMachineArgument::default()].into_boxed_slice();
        let original = arguments.as_ptr();
        let expression = program
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                machine_arguments: arguments,
                ..Default::default()
            })));
        let mut scratch = FamilyArgumentScratch::default();
        let result = classify_site_arguments(
            &mut program,
            Site::Expression(expression),
            &family,
            HandleSpan::empty(),
            &mut scratch,
        );
        assert!(matches!(result, Err(Stop::Rejected(_))));
        let call = program.expression_table.call_node(expression).unwrap();
        assert_eq!(call.machine_arguments.len(), 1);
        assert_eq!(call.machine_arguments.as_ptr(), original);
    }

    #[test]
    fn runtime_dispatch_keeps_the_ordinary_arguments_of_each_call_site() {
        use super::*;
        use crate::source_state::statement::TableCall;

        let mut program = TypedTrees::default();
        let mut integer = |value| {
            program.expression_table.insert(ExpressionNode::Integer(
                numeric_literals::IntegerLiteral::from_value(value),
            ))
        };
        let callee = integer(10);
        let width = integer(16);
        let height = integer(32);
        let first = integer(40);
        let second = integer(41);
        let expression_arguments = program
            .expression_table
            .insert_expression_handles([first, second]);
        let statement_arguments = program
            .statement_table
            .insert_expression_handles([second, first]);
        // Equal span coordinates in different columns must resolve to different values.
        assert_eq!(expression_arguments, statement_arguments);
        let binding = RuntimeCallBinding {
            callee,
            contract: RuntimeCallableContractHandle::from_parts(1, 1),
        };
        let expression = program
            .expression_table
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                arguments: expression_arguments,
                runtime_call: Some(binding),
                ..Default::default()
            })));
        let statement = program
            .statement_table
            .insert(StatementNode::Call(Box::new(TableCall {
                arguments: statement_arguments,
                runtime_call: Some(binding),
                ..Default::default()
            })));
        let target = SymbolHandle::from_parts(9, 1);
        for site in [Site::Statement(statement), Site::Expression(expression)] {
            rewrite_runtime_dispatch(
                &mut program,
                site,
                callee,
                &[width, height],
                target,
                Identifier::generated("dispatch"),
            );
        }
        let statement_call = program
            .statement_table
            .statement(statement)
            .as_call()
            .unwrap();
        assert!(statement_call.runtime_call.is_none());
        assert_eq!(statement_call.target_symbol, target);
        assert_eq!(
            program
                .statement_table
                .expression_handles(statement_call.arguments),
            &[callee, width, height, second, first]
        );
        let expression_call = program.expression_table.call_node(expression).unwrap();
        assert!(expression_call.runtime_call.is_none());
        assert_eq!(expression_call.target_symbol, target);
        assert_eq!(
            program
                .expression_table
                .expression_handles(expression_call.arguments),
            &[callee, width, height, first, second]
        );
    }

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
    fn contract_table_rejects_absent_handles_and_stale_generations() {
        let mut table = ContractTable::default();
        let absent = RuntimeCallableContractHandle::invalid();
        table.insert(absent, 88);
        assert!(table.is_empty());
        assert_eq!(table.get(absent), None);

        let original = RuntimeCallableContractHandle::from_parts(4097, 3);
        let replacement = RuntimeCallableContractHandle::from_parts(4097, 4);
        table.insert(original, 0);
        assert_eq!(table.get(original), Some(&0));
        assert!(!table.contains(replacement));
        table.insert(replacement, 91);
        assert_eq!(table.len(), 1);
        assert!(!table.contains(original));
        assert_eq!(table.get(replacement), Some(&91));
        assert_eq!(
            table.get(RuntimeCallableContractHandle::from_parts(4096, 4)),
            None
        );
    }

    #[test]
    fn callable_contract_of_unwraps_constrained_chains_and_stops_on_cycles() {
        let mut table = TypeReferenceTable::default();
        let target_contract = RuntimeCallableContractHandle::from_parts(7, 3);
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
        assert_eq!(callable_contract_of(&table, current), target_contract);
        let invalid = RuntimeCallableContractHandle::invalid();
        assert_eq!(callable_contract_of(&table, Default::default()), invalid);
        let stale =
            super::TypeReferenceHandle::from_parts(leaf.arena_index(), leaf.generation() + 1);
        assert_eq!(callable_contract_of(&table, stale), invalid);
        table.replace_type_reference(leaf, TypeReferenceNode::Callable { contract: invalid });
        assert_eq!(callable_contract_of(&table, current), invalid);
        table.replace_type_reference(
            leaf,
            TypeReferenceNode::Constrained {
                base_type: Default::default(),
                constraints: Default::default(),
            },
        );
        assert_eq!(callable_contract_of(&table, current), invalid);
        table.replace_type_reference(
            leaf,
            TypeReferenceNode::Constrained {
                base_type: current,
                constraints: Default::default(),
            },
        );
        assert_eq!(callable_contract_of(&table, current), invalid);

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
        assert_eq!(callable_contract_of(&table, cycle_head), invalid);
    }

    #[test]
    fn identity_record_index_preserves_record_zero_and_gaps_across_growth() {
        let mut index = super::IdentityRecordIndex::default();
        assert!(index.slots.is_empty());

        for position in 0..65 {
            let key = format!("family_{position}");
            assert_eq!(index.record_index(Some(key), position * 2), position * 2);
            assert_eq!(index.record_index(None, position * 2 + 1), position * 2 + 1);
        }
        for position in 0..65 {
            let key = format!("family_{position}");
            assert_eq!(index.record_index(Some(key), 130), position * 2);
        }
        assert_eq!(index.entries.len(), 65);
    }

    #[test]
    fn missing_identities_are_distinct_from_empty_keys() {
        let mut index = super::IdentityRecordIndex::default();
        assert_eq!(index.record_index(None, 0), 0);
        assert!(index.slots.is_empty());
        assert_eq!(index.record_index(Some(String::new()), 1), 1);
        assert_eq!(index.record_index(None, 2), 2);
        assert_eq!(index.record_index(Some(String::new()), 3), 1);
    }

    #[test]
    fn identity_record_index_checks_full_keys_when_hashes_collide() {
        // Same two byte sequences as the Omega wraparound regression.
        let first_key = "kfaaifaafaaaaaab";
        let second_key = "acaaacaacaaaaaab";
        assert_eq!(
            super::identity_key_hash(first_key.as_bytes()),
            16_502_894_973_319_248_347
        );
        assert_eq!(
            super::identity_key_hash(first_key.as_bytes()),
            super::identity_key_hash(second_key.as_bytes())
        );
        let mut index = super::IdentityRecordIndex::default();
        assert_eq!(index.record_index(Some(first_key.to_owned()), 0), 0);
        assert_eq!(index.record_index(None, 1), 1);
        assert_eq!(index.record_index(Some(second_key.to_owned()), 2), 2);

        // Grow the probe table before revisiting the two colliding keys.
        assert_eq!(index.record_index(Some("k".to_owned()), 3), 3);
        assert_eq!(index.record_index(Some("a".to_owned()), 4), 4);
        assert_eq!(index.record_index(Some(String::new()), 5), 5);
        assert_eq!(index.record_index(Some(second_key.to_owned()), 6), 2);
        assert_eq!(index.record_index(Some(first_key.to_owned()), 6), 0);
        assert_eq!(index.entries.len(), 5);
    }
}
