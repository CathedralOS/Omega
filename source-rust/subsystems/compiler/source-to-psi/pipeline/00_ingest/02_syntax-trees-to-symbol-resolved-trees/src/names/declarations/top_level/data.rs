use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::top_level::{SignatureSymbolTables, next_child_of_kind};
use crate::source_resolved::data::DataMember;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::GenericTypeReference;
use crate::source_resolved::types::GenericTypeReferenceStorage;
use crate::source_resolved::types::TypeReference;

const TEMPLATE_SUBJECTS_INLINE_LIMIT: usize = 16;

#[inline]
fn template_subject_name_hash(name: &str) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(name)
}

#[derive(Default)]
struct TemplateSubjects {
    rows: Vec<(u64, Box<str>, SymbolHandle)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl TemplateSubjects {
    fn find_row_position(&self, name_hash: u64, name: &str) -> Option<usize> {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (name_hash as usize) & mask;
            loop {
                let row_position = slots[slot_position]?;
                let (candidate_hash, candidate_name, _) = &self.rows[row_position];
                if *candidate_hash == name_hash && candidate_name.as_ref() == name {
                    return Some(row_position);
                }
                slot_position = (slot_position + 1) & mask;
            }
        } else {
            self.rows
                .iter()
                .position(|(candidate_hash, candidate_name, _)| {
                    *candidate_hash == name_hash && candidate_name.as_ref() == name
                })
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (row_position, (entry_hash, _, _)) in self.rows.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(row_position);
        }
        self.slots = Some(slots);
    }

    fn index_new_row(&mut self, row_position: usize) {
        if let Some(slots) = &mut self.slots {
            if self.rows.len() * 2 >= slots.len() {
                let next_slot_count = slots.len() * 2;
                self.rebuild_slots(next_slot_count);
                return;
            }
            let mask = slots.len() - 1;
            let mut slot_position = (self.rows[row_position].0 as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(row_position);
        } else if self.rows.len() > TEMPLATE_SUBJECTS_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }

    fn get(&self, name: &str) -> Option<SymbolHandle> {
        let row_position = self.find_row_position(template_subject_name_hash(name), name)?;
        Some(self.rows[row_position].2)
    }

    fn insert(&mut self, name: &str, subject: SymbolHandle) {
        let name_hash = template_subject_name_hash(name);
        if let Some(row_position) = self.find_row_position(name_hash, name) {
            self.rows[row_position].2 = subject;
            return;
        }
        let row_position = self.rows.len();
        self.rows.push((name_hash, name.into(), subject));
        self.index_new_row(row_position);
    }
}

pub(in crate::names) fn assign_data_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    trait_slots: &crate::names::top_level::TraitParameterSlots,
    data_start: usize,
) {
    if data_start >= program.roots.data_definitions.len() {
        return;
    }
    let type_constraints = &program.tables.types.constraints;
    let data_type_parameters = &mut program.tables.declarations.data_type_parameters;
    let data_members = &mut program.tables.declarations.data_members;
    let data_payload_fields = &mut program.tables.declarations.data_payload_fields;
    let mathematical_types = &mut program.tables.declarations.mathematical_types;
    let state_parameters = &mut program.tables.declarations.state_parameters;
    let child_type_references = &mut program.tables.declarations.child_type_references;
    let mut template_subjects = TemplateSubjects::default();
    if data_start > 0
        && program
            .roots
            .data_definitions
            .iter()
            .skip(data_start)
            .any(|definition| definition.generic_instance.is_some())
    {
        for base_definition in program.roots.data_definitions.iter().take(data_start) {
            if base_definition.generic_instance.is_none() {
                template_subjects.insert(
                    base_definition.name.as_str(),
                    base_definition.predicate_subject_symbol,
                );
            }
        }
    }
    let mut local_type_parameters = Vec::new();
    program
        .roots
        .data_definitions
        .for_each_mut_from(data_start, |data_definition| {
            let data_symbol = data_definition.symbol;
            let mut data_children = symbols.child_handles(data_symbol).into_iter().flatten();

            for type_parameter in
                data_type_parameters.span_mut_or_empty(data_definition.type_parameters)
            {
                let kind = match type_parameter.kind {
                    TypeParameterKind::Implementation => SymbolKind::ConformanceParameter,
                    TypeParameterKind::Machine { .. } => SymbolKind::MachineParameter,
                    _ => SymbolKind::TypeParameter,
                };
                type_parameter.symbol = next_child_of_kind(&mut data_children, symbols, kind);
            }
            local_type_parameters.clear();
            local_type_parameters.extend_from_slice(
                data_type_parameters.span_or_empty(data_definition.type_parameters),
            );

            for bound in &mut data_definition.conformance_bounds {
                bound.binder = local_type_parameters
                    .iter()
                    .find(|parameter| {
                        parameter.name == bound.binder_name
                            && parameter.kind == TypeParameterKind::Implementation
                    })
                    .map_or(SymbolHandle::invalid(), |parameter| parameter.symbol);
            }
            crate::names::top_level::assign_conformance_bound_symbols(
                symbols,
                child_type_references,
                type_constraints,
                &local_type_parameters,
                &mut data_definition.conformance_bounds,
                trait_slots,
            );

            SignatureSymbolTables {
                symbols,
                data_type_parameters,
                state_parameters,
                child_type_references,
                type_constraints,
                trait_slots,
            }
            .resolve_type_parameter_kind_symbols(
                data_definition.type_parameters,
                &mut local_type_parameters,
            );

            for member in data_members.span_mut_or_empty(data_definition.members) {
                match member {
                    DataMember::Field(field) => {
                        field.symbol =
                            next_child_of_kind(&mut data_children, symbols, SymbolKind::Field);
                    }
                    DataMember::Variant(variant) => {
                        variant.symbol =
                            next_child_of_kind(&mut data_children, symbols, SymbolKind::Variant);
                        let mut variant_children =
                            symbols.child_handles(variant.symbol).into_iter().flatten();
                        for field in data_payload_fields.span_mut_or_empty(variant.payload) {
                            field.symbol = next_child_of_kind(
                                &mut variant_children,
                                symbols,
                                SymbolKind::Field,
                            );
                        }
                    }
                }
            }
            data_definition.predicate_subject_symbol = if data_definition.requires_facts.is_empty()
            {
                SymbolHandle::invalid()
            } else if let Some(TypeReference::Generic(origin)) = &data_definition.generic_instance {
                template_subjects
                    .get(origin.base_name.as_str())
                    .unwrap_or_else(|| {
                        next_child_of_kind(&mut data_children, symbols, SymbolKind::Parameter)
                    })
            } else {
                next_child_of_kind(&mut data_children, symbols, SymbolKind::Parameter)
            };
            for member in data_members.span_or_empty(data_definition.members) {
                if let DataMember::Field(field) = member
                    && let Some(root) = field.mathematical_type
                {
                    for handle in crate::names::mathematical::local_arrow_binders_in_type(
                        root,
                        mathematical_types,
                    ) {
                        let local_symbol =
                            next_child_of_kind(&mut data_children, symbols, SymbolKind::Local);
                        if let crate::source_resolved::mathematical::MathematicalType::Arrow {
                            binder: Some((_, symbol)),
                            ..
                        } = mathematical_types.get_mut(handle)
                        {
                            *symbol = local_symbol;
                        }
                    }
                }
            }
            if data_definition.generic_instance.is_none() {
                template_subjects.insert(
                    data_definition.name.as_str(),
                    data_definition.predicate_subject_symbol,
                );
            }
            let public_parameters = local_type_parameters
                .iter()
                .filter(|parameter| !matches!(parameter.kind, TypeParameterKind::SomeType));
            data_definition.predicate_subject_type =
                if !data_definition.predicate_subject_symbol.is_valid()
                    || data_definition.generic_instance.is_some()
                {
                    // An instance takes its subject type when its origin is resolved.
                    TypeReference::Unit
                } else if public_parameters.clone().next().is_none()
                    && data_definition.lifetime_parameters.is_empty()
                {
                    TypeReference::Named {
                        symbol: data_symbol,
                        name: DiagnosticName::generated(data_definition.name.as_str()),
                        supplied_operand_owner: Default::default(),
                    }
                } else {
                    let arguments = public_parameters
                        .map(|parameter| TypeReference::Named {
                            symbol: parameter.symbol,
                            name: DiagnosticName::generated(parameter.name.as_str()),
                            supplied_operand_owner: Default::default(),
                        })
                        .collect::<Vec<_>>();
                    let span = match &data_definition.predicate_subject_type {
                        TypeReference::Generic(previous)
                            if child_type_references.span_or_empty(previous.arguments)
                                == arguments.as_slice() =>
                        {
                            previous.arguments
                        }
                        _ => child_type_references.insert_many(arguments),
                    };
                    TypeReference::Generic(GenericTypeReference::new(GenericTypeReferenceStorage {
                        base_symbol: data_symbol,
                        base_name: DiagnosticName::generated(data_definition.name.as_str()),
                        lifetime_arguments: data_definition.lifetime_parameters.clone(),
                        arguments: span,
                        ..Default::default()
                    }))
                };
        });
}

#[cfg(test)]
mod template_subjects_tests {
    use super::TemplateSubjects;
    use symbols::SymbolHandle;

    #[test]
    fn template_subjects_promotes_past_inline_threshold() {
        let sym = |idx: u32| SymbolHandle::from_parts(idx, 1);
        let mut subjects = TemplateSubjects::default();
        for item_index in (0u32..32u32).rev() {
            let name = format!("Data{item_index}");
            subjects.insert(name.as_str(), sym(item_index + 10));
        }
        assert!(subjects.slots.is_some());
        for item_index in 0u32..32u32 {
            let name = format!("Data{item_index}");
            assert_eq!(subjects.get(name.as_str()), Some(sym(item_index + 10)));
        }
        subjects.insert("Data7", sym(777));
        assert_eq!(subjects.get("Data7"), Some(sym(777)));
        assert_eq!(subjects.get("Absent"), None);
    }
}
