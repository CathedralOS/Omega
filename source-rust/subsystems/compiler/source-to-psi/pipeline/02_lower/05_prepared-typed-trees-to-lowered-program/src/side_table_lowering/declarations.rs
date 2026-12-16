//! Stage 05 declaration and signature lowering directly from frozen `SyntaxTrees`
//! and Stage 02–04 additive side-tables.

use arena::IdTable;
use prepared_source::side_table::SpecId;
use semantic_vocabulary::{
    ByteSequencePredicateSet, MachineId, StructuralCaseId, StructuralFieldId,
};
use syntax_trees::item::{DataDefinition, DataMember, Item, ItemHandle, Machine};
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypeId;

use super::context::{LoweredMachinePlan, LoweredRecordMetadata, SideTableContext};
use crate::body::{
    Borrowed, BorrowedReferent, CaseType, Ceiling, CrashCeiling, OperationalCeilings, RecordField,
    RecordType, Regions, Signature, StorageShape, Termination, source_multiplicity,
};
use crate::{Unserved, refuse};

/// Indexes all top-level items by their Stage 02 `SymbolId`, lowers every `Item::Data`
/// declaration into `context.records`, and builds the machine specialization plan and
/// `IdTable<MachineId, Signature>`.
pub(crate) fn lower_declarations_and_signatures(
    context: &mut SideTableContext<'_>,
) -> Checked<IdTable<MachineId, Signature>> {
    let bootstrap_machine = MachineId::new(1).expect("entry machine id");

    // Pass 1: Index all root items by Stage 02 SymbolId and collect Data / Machine handles.
    let mut data_items: Vec<(u32, ItemHandle)> = Vec::new();
    let mut machine_items: Vec<(u32, ItemHandle)> = Vec::new();

    for &item_handle in &context.syntax.roots.items {
        let Some(symbol) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let symbol_id = symbol.raw();
        context.bind_symbol_item(symbol_id, item_handle);
        match context.syntax.items.item(item_handle) {
            Item::Data(_) => data_items.push((symbol_id, item_handle)),
            Item::Machine(_) => machine_items.push((symbol_id, item_handle)),
            _ => {}
        }
    }

    // Pass 2: Reserve StructuralTypeId slots for all Data declarations so self-referential
    // or forward-referenced record/sum fields can resolve cleanly.
    let mut next_field_id: u32 = 1;
    let mut next_case_id: u32 = 1;

    for &(symbol_id, item_handle) in &data_items {
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let record_name = definition.name.as_str(context.syntax).to_owned();
        let placeholder = RecordType {
            multiplicity: source_multiplicity(definition.properties.multiplicity),
            cleanup: None,
            identity: record_name,
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: !definition.lifetime_parameters.is_empty(),
            erased: Vec::new(),
        };
        let record_id = context.records.push(placeholder);
        context.bind_symbol_record(symbol_id, record_id);
        context.record_metadata.push(LoweredRecordMetadata {
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: Vec::new(),
        });
    }

    // Pass 3: Populate fields and sum cases for each Data declaration using TypedSideTable.
    for &(symbol_id, item_handle) in &data_items {
        let Item::Data(definition) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let Some(record_id) = context.record_for_symbol(symbol_id) else {
            continue;
        };
        let (shape, field_names, case_names, case_field_names) = lower_data_shape(
            context,
            bootstrap_machine,
            definition,
            &mut next_field_id,
            &mut next_case_id,
        )?;
        if let Some(record_row) = context.records.get_mut(record_id) {
            record_row.shape = shape;
        }
        if let Some(metadata) = context.record_metadata.get_mut(record_id) {
            metadata.field_names = field_names;
            metadata.case_names = case_names;
            metadata.case_field_names = case_field_names;
        }
    }

    // Pass 4: Plan MachineIds for every registered Stage 04 specialization (or fall back
    // to monomorphic root machines if no specializations were pre-registered).
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();

    if context.prepared.specialization_count() > 0 {
        for spec_slot in 0..context.prepared.specialization_count() {
            let spec_id = SpecId::from_zero_based(spec_slot);
            let entry = context.prepared.specs[spec_slot];
            let Some(item_handle) = context.item_for_symbol(entry.declaration_symbol_id) else {
                continue;
            };
            let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
                continue;
            };
            let machine_id =
                MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id");
            let signature = lower_machine_signature(
                context,
                machine_id,
                Some(spec_id),
                entry.declaration_symbol_id,
                machine_decl,
            )?;
            let pushed_id = signatures.push(signature);
            debug_assert_eq!(pushed_id, machine_id);
            context.bind_spec_machine(spec_id, machine_id);
            if entry.type_args.is_empty() {
                context.bind_symbol_machine(entry.declaration_symbol_id, machine_id);
            }
            context.machine_plans.push(LoweredMachinePlan {
                machine_id,
                spec_id: Some(spec_id),
                item_handle,
            });
        }
    } else {
        for &(symbol_id, item_handle) in &machine_items {
            let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
                continue;
            };
            let machine_id =
                MachineId::new((signatures.len() + 1) as u64).expect("nonzero machine id");
            let signature =
                lower_machine_signature(context, machine_id, None, symbol_id, machine_decl)?;
            let pushed_id = signatures.push(signature);
            debug_assert_eq!(pushed_id, machine_id);
            context.bind_symbol_machine(symbol_id, machine_id);
            context.machine_plans.push(LoweredMachinePlan {
                machine_id,
                spec_id: None,
                item_handle,
            });
        }
    }

    Ok(signatures)
}

fn lower_data_shape(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    definition: &DataDefinition,
    next_field_id: &mut u32,
    next_case_id: &mut u32,
) -> Checked<(StorageShape, Vec<String>, Vec<String>, Vec<Vec<String>>)> {
    let members = context.syntax.items.data_members(definition.members);
    let has_variants = members
        .iter()
        .any(|member| matches!(member, DataMember::Variant(_)));

    if has_variants {
        let mut cases = Vec::new();
        let mut case_names = Vec::new();
        let mut case_field_names = Vec::new();

        for member in members {
            let DataMember::Variant(variant) = member else {
                continue;
            };
            let case_id = StructuralCaseId::new(u64::from(*next_case_id)).expect("case id nonzero");
            *next_case_id = next_case_id.checked_add(1).expect("case id overflow");
            let case_name = variant.name.as_str(context.syntax).to_owned();
            let mut payload_fields = Vec::new();
            let mut payload_names = Vec::new();

            for field in context.syntax.items.data_payload_fields(variant.payload) {
                if field.relevance == language_core::BindingRelevance::Erased {
                    continue;
                }
                let field_type_id = context
                    .type_reference_type(field.type_reference)
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("sum variant field missing TypeId in TypedSideTable"),
                        )
                    })?;
                let value_type =
                    context
                        .lower_type(machine_id, field_type_id)?
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("unit payload field in sum variant"),
                            )
                        })?;
                let field_id =
                    StructuralFieldId::new(u64::from(*next_field_id)).expect("field id nonzero");
                *next_field_id = next_field_id.checked_add(1).expect("field id overflow");
                let field_name = field.name.as_str(context.syntax).to_owned();
                payload_names.push(field_name.clone());
                payload_fields.push(RecordField {
                    id: field_id,
                    identity: field_name,
                    value_type,
                    byte_predicates: ByteSequencePredicateSet::EMPTY,
                });
            }

            case_names.push(case_name.clone());
            case_field_names.push(payload_names);
            cases.push(CaseType {
                id: case_id,
                identity: case_name,
                fields: payload_fields,
            });
        }

        Ok((
            StorageShape::Sum(cases),
            Vec::new(),
            case_names,
            case_field_names,
        ))
    } else {
        let mut fields = Vec::new();
        let mut field_names = Vec::new();

        for member in members {
            let DataMember::Field(field) = member else {
                continue;
            };
            if field.relevance == language_core::BindingRelevance::Erased {
                continue;
            }
            let field_type_id = context
                .type_reference_type(field.type_reference)
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("record field missing TypeId in TypedSideTable"),
                    )
                })?;
            let value_type = context
                .lower_type(machine_id, field_type_id)?
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("unit field in data record"),
                    )
                })?;
            let field_id =
                StructuralFieldId::new(u64::from(*next_field_id)).expect("field id nonzero");
            *next_field_id = next_field_id.checked_add(1).expect("field id overflow");
            let field_name = field.name.as_str(context.syntax).to_owned();
            field_names.push(field_name.clone());
            fields.push(RecordField {
                id: field_id,
                identity: field_name,
                value_type,
                byte_predicates: ByteSequencePredicateSet::EMPTY,
            });
        }

        Ok((
            StorageShape::Record(fields),
            field_names,
            Vec::new(),
            Vec::new(),
        ))
    }
}

fn lower_machine_signature(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    spec_id: Option<SpecId>,
    declaration_symbol_id: u32,
    machine_decl: &Machine,
) -> Checked<Signature> {
    let states = context.syntax.items.state_handles(machine_decl.states);
    let first_state = states
        .first()
        .map(|&state_handle| context.syntax.items.state(state_handle));

    // If a specialization supplies concrete type arguments, build a simple positional
    // mapping for GenericParam substitution when reading parameter/return types.
    let spec_type_args = spec_id
        .map(|id| context.prepared.specialization_type_args(id))
        .unwrap_or(&[]);

    let mut parameters = Vec::new();
    let mut erased = Vec::new();
    let mut borrowed = Vec::new();

    if let Some(state) = first_state {
        let param_handles = context.syntax.items.state_parameters(state.parameters);
        for (position, &param_handle) in param_handles.iter().enumerate() {
            let param = context.syntax.items.state_parameter(param_handle);
            let raw_type_id = context
                .type_reference_type(param.type_reference)
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Parameter("parameter missing TypeId in TypedSideTable"),
                    )
                })?;
            let concrete_type_id =
                substitute_generic_param_type(context, raw_type_id, spec_type_args);
            if let Some(access) = context.reference_access(concrete_type_id) {
                borrowed.push(Borrowed {
                    position,
                    proof_fields: Vec::new(),
                    access,
                    referent: BorrowedReferent::Value,
                    regions: Regions::NONE,
                    home: None,
                });
            }
            let value_type = context
                .lower_type(machine_id, concrete_type_id)?
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Parameter("unit parameter type not supported"),
                    )
                })?;
            if param.relevance == language_core::BindingRelevance::Erased {
                erased.push(position);
            }
            parameters.push(value_type);
        }
    } else if declaration_symbol_id != 0
        && let Some(machine_type_id) = context.typed.symbol_type(declaration_symbol_id - 1)
        && let Some(row) = context.typed.type_pool.row(machine_type_id)
        && row.kind == typed_trees::side_table::TypeKind::Machine
    {
        for &raw_param_ty in context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
        {
            if let Some(param_ty) = TypeId::new(raw_param_ty) {
                let concrete = substitute_generic_param_type(context, param_ty, spec_type_args);
                if let Some(value_type) = context.lower_type(machine_id, concrete)? {
                    parameters.push(value_type);
                }
            }
        }
    }

    let result = if let Some(state) = first_state {
        if state.return_type.is_valid() {
            let raw_return_type =
                context
                    .type_reference_type(state.return_type)
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("machine return type missing TypeId in TypedSideTable"),
                        )
                    })?;
            let concrete = substitute_generic_param_type(context, raw_return_type, spec_type_args);
            context.lower_type(machine_id, concrete)?
        } else {
            None
        }
    } else {
        None
    };

    let crashes = if machine_decl.declares_no_crash_route {
        CrashCeiling::Authored(Vec::new())
    } else {
        CrashCeiling::Inferred
    };

    let termination = if machine_decl.terminates_guarantee {
        Termination::Promised
    } else {
        Termination::Silent
    };

    let operational = OperationalCeilings {
        suspension: if machine_decl.suspends {
            Some(true)
        } else if machine_decl.is_public {
            Some(false)
        } else {
            None
        },
        blocking: if machine_decl.blocks {
            Some(true)
        } else if machine_decl.is_public {
            Some(false)
        } else {
            None
        },
        must_suspend: machine_decl.suspend_modality == language_core::OperationalModality::Must,
        must_block: machine_decl.block_modality == language_core::OperationalModality::Must,
        must_crash: false,
    };

    Ok(Signature {
        operational,
        parameters,
        erased,
        borrowed,
        result,
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        crashes,
        reaches: Ceiling::Authored(Vec::new()),
        invokes: Ceiling::Authored(Vec::new()),
        termination,
        ranking: None,
    })
}

/// Substitutes a `TypeKind::GenericParam` row using the specialization's concrete `type_args`
/// when available (0-based parameter ordinal stored in `data_second`).
pub(crate) fn substitute_generic_param_type(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_args: &[u32],
) -> TypeId {
    if spec_type_args.is_empty() {
        return type_id;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return type_id;
    };
    if row.kind == typed_trees::side_table::TypeKind::GenericParam
        && let Some(&raw_arg) = spec_type_args.get(row.data_second as usize)
        && let Some(arg_type) = TypeId::new(raw_arg)
    {
        return arg_type;
    }
    type_id
}
