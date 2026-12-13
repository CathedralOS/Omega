//! Close type applications of mathematical definitions through the common
//! callable substitution machinery. The selected definition retains its exact
//! template and arguments; nested machine calls are prepared with its caller.

use crate::source_state::TypedTrees;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::mathematical::MathematicalBody;
use crate::source_state::name::Identifier;
use crate::source_state::proposition::PropositionBinderArgumentKind;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::HandleSpan;
use source_text::SourceSpan;
use symbols::{SymbolHandle, SymbolKind};
use typed_trees::static_operand_binding::{Served, Stop, unserved};

#[derive(Clone, Copy)]
struct BinderArgSpec {
    kind: PropositionBinderArgumentKind,
    symbol: SymbolHandle,
    has_evidence_projection: bool,
}

fn append_arg_paths<'a>(paths: impl Iterator<Item = &'a [Identifier]>, name: &mut String) {
    for (index, path) in paths.enumerate() {
        if index > 0 {
            name.push('$');
        }
        for (segment_index, segment) in path.iter().enumerate() {
            if segment_index > 0 {
                name.push_str("::");
            }
            name.push_str(segment.as_str());
        }
    }
}

fn instance_key_hash(symbol: SymbolHandle) -> u64 {
    let arena_low = symbol.arena_index() as u64;
    let generation_part = symbol.generation() as u64;
    let mut mixed = (arena_low << 17) ^ (arena_low >> 7) ^ (generation_part << 29) ^ arena_low;
    mixed ^= mixed >> 33;
    mixed ^= mixed >> 16;
    mixed
}

fn definition_key_hash(template: SymbolHandle, actuals: &[SymbolHandle]) -> u64 {
    let template_low = template.arena_index() as u64;
    let template_gen = template.generation() as u64;
    let mut hash =
        (template_low << 17) ^ (template_low >> 7) ^ (template_gen << 29) ^ (actuals.len() as u64);
    for &symbol in actuals {
        let low = symbol.arena_index() as u64;
        let generation_part = symbol.generation() as u64;
        let mixed = ((hash & 0x01FF_FFFF_FFFF_FFFF) << 7)
            ^ (hash >> 11)
            ^ (low << 13)
            ^ (generation_part << 23)
            ^ low;
        hash = mixed ^ (mixed >> 31);
    }
    hash ^ (hash >> 33) ^ (hash >> 16)
}

struct GeneratedDefinitionEntry {
    key_hash: u64,
    template: SymbolHandle,
    actuals: Vec<SymbolHandle>,
    instance: SymbolHandle,
    formula: Option<ExpressionHandle>,
}

/// Each proposition generated so far: the generic declaration, the symbol
/// of each type it was applied at, the proposition it selects, and that
/// proposition's formula until some machine's clause serves its calls.
#[derive(Default)]
pub(super) struct GeneratedDefinitions {
    entries: Vec<GeneratedDefinitionEntry>,
    key_slots: Vec<Option<usize>>,
    instance_slots: Vec<Option<usize>>,
}

impl GeneratedDefinitions {
    fn lookup_and_take_formula(
        &mut self,
        template: SymbolHandle,
        actuals: &[SymbolHandle],
    ) -> Result<(SymbolHandle, Option<ExpressionHandle>), u64> {
        let key_hash = definition_key_hash(template, actuals);
        if self.key_slots.is_empty() {
            return Err(key_hash);
        }
        let mask = self.key_slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        loop {
            match self.key_slots[slot_index] {
                None => return Err(key_hash),
                Some(entry_index) => {
                    let entry = &mut self.entries[entry_index];
                    if entry.key_hash == key_hash
                        && entry.template == template
                        && entry.actuals.as_slice() == actuals
                    {
                        return Ok((entry.instance, entry.formula.take()));
                    }
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn insert_slot(&mut self, key_hash: u64, entry_index: usize) {
        if self.key_slots.is_empty() {
            self.rehash_key_slots(8);
        } else if self.entries.len() * 2 > self.key_slots.len() {
            self.rehash_key_slots(self.key_slots.len() * 2);
        }
        let mask = self.key_slots.len() - 1;
        let mut slot_index = (key_hash as usize) & mask;
        while self.key_slots[slot_index].is_some() {
            slot_index = (slot_index + 1) & mask;
        }
        self.key_slots[slot_index] = Some(entry_index);
    }

    fn rehash_key_slots(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for entry_index in self.key_slots.drain(..).flatten() {
            let key_hash = self.entries[entry_index].key_hash;
            let mut slot_index = (key_hash as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.key_slots = next_slots;
    }

    fn insert_instance_slot(&mut self, instance: SymbolHandle, entry_index: usize) {
        if self.instance_slots.is_empty() {
            self.rehash_instance_slots(8);
        } else if self.entries.len() * 2 > self.instance_slots.len() {
            self.rehash_instance_slots(self.instance_slots.len() * 2);
        }
        let mask = self.instance_slots.len() - 1;
        let mut slot_index = (instance_key_hash(instance) as usize) & mask;
        while self.instance_slots[slot_index].is_some() {
            slot_index = (slot_index + 1) & mask;
        }
        self.instance_slots[slot_index] = Some(entry_index);
    }

    fn rehash_instance_slots(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for entry_index in self.instance_slots.drain(..).flatten() {
            let instance_hash = instance_key_hash(self.entries[entry_index].instance);
            let mut slot_index = (instance_hash as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.instance_slots = next_slots;
    }

    fn insert_with_hash(
        &mut self,
        key_hash: u64,
        template: SymbolHandle,
        actuals: Vec<SymbolHandle>,
        instance: SymbolHandle,
    ) {
        let entry_index = self.entries.len();
        self.entries.push(GeneratedDefinitionEntry {
            key_hash,
            template,
            actuals,
            instance,
            formula: None,
        });
        self.insert_slot(key_hash, entry_index);
        self.insert_instance_slot(instance, entry_index);
    }

    /// Keeps `formula` for the first clause that applies `instance`.
    pub(super) fn defer(&mut self, instance: SymbolHandle, formula: ExpressionHandle) {
        if let Some(last) = self.entries.last_mut()
            && last.instance == instance
        {
            last.formula = Some(formula);
            return;
        }
        if self.instance_slots.is_empty() {
            return;
        }
        let mask = self.instance_slots.len() - 1;
        let mut slot_index = (instance_key_hash(instance) as usize) & mask;
        loop {
            match self.instance_slots[slot_index] {
                None => return,
                Some(entry_index) => {
                    if self.entries[entry_index].instance == instance {
                        self.entries[entry_index].formula = Some(formula);
                        return;
                    }
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }
}

/// Points each closed application of a generic proposition in the contracts
/// of the machine at `position` at the proposition it selects. Returns the
/// formula of each proposition generated here, whose calls the caller
/// serves as sites of that machine.
pub(super) fn close(
    program: &mut TypedTrees,
    position: usize,
    has_generic_definitions: bool,
    generated: &mut GeneratedDefinitions,
) -> Result<Vec<ExpressionHandle>, (Stop, SourceSpan)> {
    let machine = &program.machines()[position];
    let mut facts = Vec::new();
    for contract in program.machine_contracts(machine).into_iter().chain(
        program
            .machine_states(machine)
            .into_iter()
            .flat_map(|state| program.state_contracts(state)),
    ) {
        facts.extend(contract.facts.handles());
    }
    // The implementation and its public requirement each carry a contract.
    // Apply the same substitutions to calls inside either statement.
    if let Some((_, row)) = program.owned_conformance_realization(machine.symbol)
        && let Some(scope) = program.owned_conformance_requirement_scope(
            machine.symbol,
            row.declaring_trait,
            row.requirement,
        )
        && let Some(required) = program.conformance_requirement_header(&scope, row.requirement)
    {
        for contract in program
            .signature_contracts
            .span_or_empty(required.contracts)
        {
            facts.extend(contract.facts.handles());
        }
    }
    if facts.is_empty() {
        return Ok(Vec::new());
    }
    let mut formulas = Vec::new();
    // A generic proposition applied as an argument, or inside a formula,
    // is a call naming it (`|relation|::IsMere(same_count::<T>(a, b))`).
    if has_generic_definitions {
        let mut roots = Vec::new();
        for &handle in &facts {
            match program.proof_facts.get(handle) {
                ProofFact::Expression(root) => roots.push(*root),
                ProofFact::Proposition(application) => roots.extend(
                    program
                        .expression_table
                        .expression_handles(application.arguments)
                        .iter()
                        .copied(),
                ),
                _ => {}
            }
        }
        for root in roots {
            let span = program.expression_table.source_span(root);
            formulas.extend(close_calls(program, root, generated).map_err(|stop| (stop, span))?);
        }
    }
    let mut binder_specs = Vec::new();
    for handle in facts {
        let ProofFact::Proposition(application) = program.proof_facts.get(handle) else {
            continue;
        };
        if application.binder_arguments.is_empty() {
            continue;
        }
        let proposition = application.proposition;
        binder_specs.clear();
        binder_specs.extend(
            application
                .binder_arguments
                .iter()
                .map(|argument| BinderArgSpec {
                    kind: argument.kind,
                    symbol: argument.symbol,
                    has_evidence_projection: argument.evidence_projection.is_some(),
                }),
        );
        let span = program.proof_fact_source_span(handle).unwrap_or_default();
        let (instance, formula) = select_parts(
            program,
            proposition,
            &binder_specs,
            generated,
            |program, name| {
                if let ProofFact::Proposition(application) = program.proof_facts.get(handle) {
                    append_arg_paths(
                        application
                            .binder_arguments
                            .iter()
                            .map(|argument| argument.path.as_ref()),
                        name,
                    );
                }
            },
        )
        .map_err(|stop| (stop, span))?;
        formulas.extend(formula);
        if let ProofFact::Proposition(application) = program.proof_facts.get_mut(handle) {
            application.proposition = instance;
            application.binder_arguments = Box::default();
        }
    }
    Ok(formulas)
}

fn select_parts(
    program: &mut TypedTrees,
    proposition: SymbolHandle,
    binder_arguments: &[BinderArgSpec],
    generated: &mut GeneratedDefinitions,
    format_arg_paths: impl FnOnce(&TypedTrees, &mut String),
) -> Served<(SymbolHandle, Option<ExpressionHandle>)> {
    let (definition_symbol, binders_span) = {
        let definition = program
            .mathematical_definition_by_symbol(proposition)
            .ok_or(unserved(
                "a generic proposition applied through a parameter has no declaration to copy",
            ))?;
        (definition.symbol, definition.binders)
    };
    let binders = program.data_type_parameters.span_or_empty(binders_span);
    if binders.len() != binder_arguments.len() {
        return Err(Stop::Defect(
            "a proposition application lost its binder arguments",
        ));
    }
    let mut actuals = Vec::with_capacity(binders.len());
    let mut substitutions = Vec::with_capacity(binders.len());
    for (binder, argument) in binders.iter().zip(binder_arguments) {
        if binder.kind != TypeParameterKind::Type
            || argument.kind != PropositionBinderArgumentKind::Type
            || argument.has_evidence_projection
        {
            return Err(unserved(
                "a proposition applied at a binder other than a type",
            ));
        }
        if !argument.symbol.is_valid() {
            return Err(unserved(
                "a generic proposition applied at a type that is not a closed named type",
            ));
        }
        let actual = program
            .type_reference_table
            .find_named_type_reference(argument.symbol)
            .ok_or(unserved(
                "a generic proposition applied at a type that is not a closed named type",
            ))?;
        typed_trees::static_operand_binding::type_argument_meets_bounds(program, binder, actual)?;
        actuals.push(argument.symbol);
        substitutions.push((binder.symbol, actual));
    }
    let key_hash = match generated.lookup_and_take_formula(definition_symbol, &actuals) {
        Ok(found) => return Ok(found),
        Err(hash) => hash,
    };
    let definition = program
        .mathematical_definition_by_symbol(proposition)
        .cloned()
        .expect("mathematical definition checked above");
    let mut name = String::with_capacity(definition.name.as_str().len() + 32);
    name.push_str(definition.name.as_str());
    name.push_str("$specialized$");
    format_arg_paths(program, &mut name);
    name.push('$');
    use std::fmt::Write as _;
    let _ = write!(name, "{}", program.symbols.symbols().len() + 1);
    let instance = program.symbols.insert_generated_root_from(
        definition.symbol,
        SymbolKind::MathematicalDefinition,
        &name,
    );
    let copied = program
        .copy_mathematical_application(
            &definition,
            instance,
            Identifier::generated(name),
            &substitutions,
        )
        .map_err(unserved)?;
    let formula = match copied.body {
        MathematicalBody::Definition(body) | MathematicalBody::DependentArrow { body, .. } => body,
        MathematicalBody::Assumption => {
            return Err(unserved("a mathematical application has no definition"));
        }
    };
    program.push_mathematical_definition(copied);
    generated.insert_with_hash(key_hash, definition.symbol, actuals, instance);
    Ok((instance, Some(formula)))
}

/// Points each call under `root` that applies a generic proposition at
/// closed types at the proposition it selects. Returns the formula of each
/// proposition whose calls are not served yet.
fn close_calls(
    program: &mut TypedTrees,
    root: ExpressionHandle,
    generated: &mut GeneratedDefinitions,
) -> Served<Vec<ExpressionHandle>> {
    use crate::source_state::expression::ExpressionNode;
    if !root.is_valid() {
        return Ok(Vec::new());
    }
    let mut calls = Vec::new();
    program.subtree_for_each(
        root,
        crate::source_state::SubtreeEdges::default(),
        |handle, node| {
            if let ExpressionNode::Call(call) = node
                && program
                    .symbols
                    .symbols()
                    .nodes()
                    .is_valid(call.target_symbol)
                && program.symbols.get(call.target_symbol).kind
                    == SymbolKind::MathematicalDefinition
                && program
                    .mathematical_definition_by_symbol(call.target_symbol)
                    .is_some_and(|definition| {
                        !definition.binders.is_empty()
                            && program
                                .data_type_parameters
                                .span_or_empty(definition.binders)
                                .iter()
                                .all(|binder| binder.kind == TypeParameterKind::Type)
                    })
            {
                calls.push((
                    handle,
                    call.target_symbol,
                    call.authored_machine_application,
                ));
            }
        },
    );
    if calls.is_empty() {
        return Ok(Vec::new());
    }
    let mut formulas = Vec::new();
    let mut binder_specs = Vec::new();
    for (handle, proposition, written) in calls {
        if !program
            .expression_table
            .static_machine_application_is_valid(written)
        {
            return Err(unserved(
                "a generic proposition is applied without its type arguments",
            ));
        }
        binder_specs.clear();
        binder_specs.extend(
            program
                .expression_table
                .static_machine_application_arguments(written)
                .iter()
                .map(|argument| BinderArgSpec {
                    kind: PropositionBinderArgumentKind::Type,
                    symbol: argument.symbol,
                    has_evidence_projection: argument.evidence_projection.is_some(),
                }),
        );
        let (instance, formula) = select_parts(
            program,
            proposition,
            &binder_specs,
            generated,
            |program, name| {
                append_arg_paths(
                    program
                        .expression_table
                        .static_machine_application_arguments(written)
                        .iter()
                        .map(|argument| argument.path.as_ref()),
                    name,
                );
            },
        )?;
        formulas.extend(formula);
        if let ExpressionNode::Call(call) = program.expression_table.expression_mut(handle) {
            call.target_symbol = instance;
        }
    }
    Ok(formulas)
}

/// The proposition a relation applied at `arguments` selects.
pub(super) fn relation(
    program: &mut TypedTrees,
    relation: SymbolHandle,
    arguments: HandleSpan<TypeReferenceHandle>,
    generated: &mut GeneratedDefinitions,
) -> Served<SymbolHandle> {
    if arguments.is_empty() {
        return Ok(relation);
    }
    if !relation.is_valid()
        || program.symbols.get(relation).kind != SymbolKind::MathematicalDefinition
        || program
            .mathematical_definition_by_symbol(relation)
            .is_none()
    {
        return Err(unserved(
            "a generic quotient's relation is no declared proposition",
        ));
    }
    let handles = program
        .type_reference_table
        .type_reference_handles(arguments);
    let mut binder_specs = Vec::with_capacity(handles.len());
    for &argument in handles {
        let TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(argument)
        else {
            return Err(unserved(
                "a generic quotient's relation is applied at a type that is not a closed named type",
            ));
        };
        binder_specs.push(BinderArgSpec {
            kind: PropositionBinderArgumentKind::Type,
            symbol: *symbol,
            has_evidence_projection: false,
        });
    }
    let (instance, formula) = select_parts(
        program,
        relation,
        &binder_specs,
        generated,
        |program, name| {
            for (index, &argument) in program
                .type_reference_table
                .type_reference_handles(arguments)
                .iter()
                .enumerate()
            {
                if index > 0 {
                    name.push('$');
                }
                if let TypeReferenceNode::Named {
                    name: type_name, ..
                } = program.type_reference_table.type_reference(argument)
                {
                    name.push_str(type_name.as_str());
                }
            }
        },
    )?;
    // The formula's calls are served with the first clause applying it.
    if let Some(formula) = formula {
        generated.defer(instance, formula);
    }
    Ok(instance)
}

#[cfg(test)]
mod tests {
    use super::GeneratedDefinitions;
    use crate::source_state::expression::ExpressionHandle;
    use symbols::SymbolHandle;

    #[test]
    fn generated_definitions_deduplicate_by_key_and_defer_by_instance() {
        let mut generated = GeneratedDefinitions::default();
        let template_a = SymbolHandle::from_parts(4, 1);
        let template_b = SymbolHandle::from_parts(2, 1);
        let arg_x = SymbolHandle::from_parts(10, 1);
        let arg_y = SymbolHandle::from_parts(11, 1);
        let instance_a = SymbolHandle::from_parts(20, 1);
        let instance_b = SymbolHandle::from_parts(21, 1);
        let formula_a = ExpressionHandle::from_parts(30, 1);
        let formula_b = ExpressionHandle::from_parts(31, 1);

        let hash_a = generated
            .lookup_and_take_formula(template_a, &[arg_x, arg_y])
            .unwrap_err();
        generated.insert_with_hash(hash_a, template_a, vec![arg_x, arg_y], instance_a);

        let hash_b = generated
            .lookup_and_take_formula(template_b, &[arg_x])
            .unwrap_err();
        generated.insert_with_hash(hash_b, template_b, vec![arg_x], instance_b);

        generated.defer(instance_b, formula_b);
        generated.defer(instance_a, formula_a);
        generated.defer(SymbolHandle::from_parts(99, 1), formula_a);

        assert_eq!(
            generated.lookup_and_take_formula(template_a, &[arg_x, arg_y]),
            Ok((instance_a, Some(formula_a)))
        );
        assert_eq!(
            generated.lookup_and_take_formula(template_a, &[arg_x, arg_y]),
            Ok((instance_a, None))
        );
        assert_eq!(
            generated.lookup_and_take_formula(template_b, &[arg_x]),
            Ok((instance_b, Some(formula_b)))
        );

        // Force multiple open-addressed rehashes while preserving exact key and instance lookups.
        for i in (0..24u32).rev() {
            let tmpl = SymbolHandle::from_parts(100 + i, 1);
            let inst = SymbolHandle::from_parts(200 + i, 1);
            let h = generated
                .lookup_and_take_formula(tmpl, &[arg_x])
                .unwrap_err();
            generated.insert_with_hash(h, tmpl, vec![arg_x], inst);
        }
        assert!(generated.key_slots.len() >= 64);
        assert!(generated.instance_slots.len() >= 64);
        // Defer formulas on non-tail entries after rehashing instance_slots.
        let deferred_late = ExpressionHandle::from_parts(500, 1);
        let target_tmpl = SymbolHandle::from_parts(112, 1);
        let target_inst = SymbolHandle::from_parts(212, 1);
        generated.defer(target_inst, deferred_late);
        assert_eq!(
            generated.lookup_and_take_formula(target_tmpl, &[arg_x]),
            Ok((target_inst, Some(deferred_late)))
        );
        assert_eq!(
            generated.lookup_and_take_formula(template_a, &[arg_x, arg_y]),
            Ok((instance_a, None))
        );
    }
}
