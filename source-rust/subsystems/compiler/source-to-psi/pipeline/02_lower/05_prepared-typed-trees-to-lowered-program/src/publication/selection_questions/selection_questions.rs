//! Capture source questions, retaining exact operands without granting permission.

mod capture;
mod completed_operators;
#[cfg(test)]
mod layout_query_tests;
mod references;
#[cfg(test)]
mod tests;

use std::fmt;
use std::hash::{BuildHasher, Hash};

/// Flat open-addressed set using linear probing and `arena::BuildIndexHasher`.
pub(super) struct Membership<Key> {
    slots: Vec<Option<Key>>,
    len: usize,
}

impl<Key> Default for Membership<Key> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }
}

impl<Key: Eq + Hash> Membership<Key> {
    fn hash_key(key: &Key) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn grow(&mut self, min_capacity: usize) {
        let target = min_capacity.max(8).next_power_of_two();
        let mut next = Vec::with_capacity(target);
        next.resize_with(target, || None);
        let mask = target - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot = Self::hash_key(&entry) & mask;
            while next[slot].is_some() {
                slot = (slot + 1) & mask;
            }
            next[slot] = Some(entry);
        }
        self.slots = next;
    }

    pub(super) fn contains(&self, key: &Key) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(key) & mask;
        loop {
            match &self.slots[slot] {
                Some(existing) if existing == key => return true,
                Some(_) => slot = (slot + 1) & mask,
                None => return false,
            }
        }
    }

    pub(super) fn insert(&mut self, key: Key) -> bool {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            let target = if self.slots.is_empty() {
                8
            } else {
                self.slots.len() * 2
            };
            self.grow(target);
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(&key) & mask;
        loop {
            match &self.slots[slot] {
                Some(existing) if existing == &key => return false,
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    self.slots[slot] = Some(key);
                    self.len += 1;
                    return true;
                }
            }
        }
    }
}

impl<Key: Eq + Hash> Extend<Key> for Membership<Key> {
    fn extend<T: IntoIterator<Item = Key>>(&mut self, iter: T) {
        let iter = iter.into_iter();
        let (lower, _) = iter.size_hint();
        if lower > 0 {
            let needed = (self.len + lower) * 10 / 7 + 1;
            if needed > self.slots.len() {
                self.grow(needed);
            }
        }
        for key in iter {
            self.insert(key);
        }
    }
}

impl<Key: Eq + Hash> FromIterator<Key> for Membership<Key> {
    fn from_iter<T: IntoIterator<Item = Key>>(iter: T) -> Self {
        let mut set = Self::default();
        set.extend(iter);
        set
    }
}

use capture::Capture;
#[cfg(test)]
use capture::product_alias_input;
pub(crate) use completed_operators::{CompletedOperators, TransitionRead};

#[cfg(test)]
use crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic;
#[cfg(test)]
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_state::TypedTrees;
#[cfg(test)]
use crate::source_state::callable_values::RuntimeCallBinding;
#[cfg(test)]
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::references::{DeclarationSelection, TypedReferences};
use symbols::{SymbolHandle, SymbolKind};

pub use lowered_source_publication::selection_questions::{
    RawDependencyKind, RawDesignationInput, RawSelectionDependency, RawSelectionQuestion,
    RawSelectionQuestions, RawSelectionRole, RawSelectionTarget,
};

/// Give each anonymous declaration this form selects or names, and that emits
/// no row of its own, the invocation identity the lowered form uses for it.
pub(crate) fn bind_invocation_declarations(
    mut questions: RawSelectionQuestions,
    typed: &TypedTrees,
    form: &mut crate::Elaboration,
    records: &[crate::source_state::SourceRecordCorrespondence],
) -> Result<RawSelectionQuestions, &'static str> {
    if form.module.identities.invocation_scope().is_none() {
        return Ok(questions);
    }
    // These declarations already receive an identity from the row they emit.
    // A record's checked source identity can differ from a callable coordinate.
    let mut emitted = Membership::default();
    emitted.extend(form.machines.iter().map(|(_, symbol)| *symbol));
    emitted.extend(form.boundaries.iter().map(|(_, symbol)| *symbol));
    for record in records {
        emitted.insert(record.declaration);
        emitted.extend(record.fields.iter().map(|field| field.declaration));
    }
    // Publication names a called entry by its emitted machine. A generic
    // helper emits only its applications, so a call to it still selects the
    // template's own entry, which needs an identity here like any other.
    let named_by_emitted_machine = |symbol: SymbolHandle| {
        typed.symbols.get(symbol).kind == SymbolKind::State
            && typed
                .unique_machine_by_entry_state_symbol(symbol)
                .is_some_and(|(machine, _)| emitted.contains(&machine.symbol))
    };
    let selected = questions
        .questions
        .iter()
        .filter(|question| question.designation.is_none())
        .filter_map(|question| match question.target {
            RawSelectionTarget::Declaration(symbol) => Some(symbol),
            _ => None,
        })
        .chain(questions.dependencies.iter().map(|row| row.target));
    let mut named = questions.declarations.clone();
    named.extend(selected);
    if named.len() > 1
        && !named.windows(2).all(|pair| {
            (pair[0].arena_index(), pair[0].generation())
                < (pair[1].arena_index(), pair[1].generation())
        })
    {
        if !named.is_sorted_by_key(|symbol| (symbol.arena_index(), symbol.generation())) {
            named.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        }
        named.dedup();
    }
    let mut identities = std::mem::take(&mut form.module.identities).into_builder();
    let mut bound = Vec::new();
    for symbol in named {
        if !emitted.contains(&symbol)
            && !named_by_emitted_machine(symbol)
            && typed.symbols.symbol_source_origin(symbol)
                == Some(source_admission::SourceOrigin::User)
            && typed.symbols.symbol_package_identity(symbol).is_none()
        {
            let identity = crate::declare::invocation_local(typed, symbol, &mut identities)?
                .and_then(|id| identities.text(id))
                .ok_or("anonymous selection declaration lost its invocation identity")?;
            bound.push((symbol, identity.to_owned()));
        }
    }
    form.module.identities = identities.build();
    for (symbol, identity) in bound {
        questions.bind_invocation_declaration(symbol, identity);
    }
    Ok(questions)
}

#[derive(Debug, Clone)]
pub struct SelectionCaptureError {
    detail: String,
    source_span: Option<source_text::SourceSpan>,
}
impl SelectionCaptureError {
    fn new(detail: String) -> Self {
        Self {
            detail,
            source_span: None,
        }
    }

    pub fn source_span(&self) -> Option<source_text::SourceSpan> {
        self.source_span
    }
}
impl fmt::Display for SelectionCaptureError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str(&self.detail)
    }
}
impl std::error::Error for SelectionCaptureError {}

#[cfg(test)]
pub(crate) fn capture(
    typed: &TypedTrees,
    admitted: &DeclarationSelection,
    completed_operators: &CompletedOperators,
    signature_views: &[crate::source_state::signature::StateSignature],
) -> Result<RawSelectionQuestions, SelectionCaptureError> {
    let owners = signature_views
        .iter()
        .map(|view| view.symbol)
        .collect::<Vec<_>>();
    capture_with_bodies(
        typed,
        admitted,
        admitted,
        completed_operators,
        signature_views,
        &owners,
        &[],
    )
}

pub(crate) use capture::SharedProductInputs;

#[cfg(test)]
pub(crate) fn capture_with_bodies(
    typed: &TypedTrees,
    admitted: &DeclarationSelection,
    bodies: &DeclarationSelection,
    completed_operators: &CompletedOperators,
    signature_views: &[crate::source_state::signature::StateSignature],
    view_owners: &[SymbolHandle],
    template_requirements: &[SymbolHandle],
) -> Result<RawSelectionQuestions, SelectionCaptureError> {
    let shared_inputs = SharedProductInputs::build(typed);
    let sidecars = crate::source_state::references::MachineSidecarIndex::default();
    capture_with_bodies_and_shared(
        typed,
        admitted,
        bodies,
        completed_operators,
        signature_views,
        view_owners,
        template_requirements,
        &shared_inputs,
        &sidecars,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn capture_with_bodies_and_shared(
    typed: &TypedTrees,
    admitted: &DeclarationSelection,
    bodies: &DeclarationSelection,
    completed_operators: &CompletedOperators,
    signature_views: &[crate::source_state::signature::StateSignature],
    view_owners: &[SymbolHandle],
    template_requirements: &[SymbolHandle],
    shared_inputs: &SharedProductInputs,
    sidecars: &crate::source_state::references::MachineSidecarIndex,
) -> Result<RawSelectionQuestions, SelectionCaptureError> {
    if view_owners.len() != signature_views.len() {
        return Err(SelectionCaptureError::new(
            "source selection capture lost the owner of an admitted signature view".into(),
        ));
    }
    let roots = admitted.explicit_symbols().ok_or_else(|| {
        SelectionCaptureError::new(
            "source selection capture requires the reader's explicit finite declaration roster"
                .into(),
        )
    })?;
    let body_roots = bodies.explicit_symbols().ok_or_else(|| {
        SelectionCaptureError::new(
            "source body capture requires an explicit finite body roster".into(),
        )
    })?;
    if body_roots.iter().any(|symbol| !admitted.contains(*symbol)) {
        return Err(SelectionCaptureError::new(
            "source body capture names a declaration this form did not admit".into(),
        ));
    }
    for &symbol in roots {
        if !symbol.is_valid() || !typed.symbols.symbols().nodes().is_valid(symbol) {
            return Err(SelectionCaptureError::new(
                "admitted source root has a missing or stale declaration coordinate".into(),
            ));
        }
    }
    let mut closed_signature_templates = signature_views
        .iter()
        .filter_map(|view| typed.closed_requirement_application(view.symbol))
        .map(|closed| closed.template)
        .collect::<Vec<_>>();
    if closed_signature_templates.len() > 1
        && !closed_signature_templates.windows(2).all(|pair| {
            (pair[0].arena_index(), pair[0].generation())
                < (pair[1].arena_index(), pair[1].generation())
        })
    {
        if !closed_signature_templates
            .is_sorted_by_key(|symbol| (symbol.arena_index(), symbol.generation()))
        {
            closed_signature_templates
                .sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        }
        closed_signature_templates.dedup();
    }
    let mut template_requirements = template_requirements.to_vec();
    if template_requirements.len() > 1
        && !template_requirements.windows(2).all(|pair| {
            (pair[0].arena_index(), pair[0].generation())
                < (pair[1].arena_index(), pair[1].generation())
        })
    {
        if !template_requirements
            .is_sorted_by_key(|symbol| (symbol.arena_index(), symbol.generation()))
        {
            template_requirements
                .sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        }
        template_requirements.dedup();
    }
    let mut capture = Capture {
        typed,
        admitted,
        bodies,
        completed_operators,
        signature_views,
        active_signature_view: None,
        closed_signature_templates,
        template_requirements,
        output: RawSelectionQuestions::for_declarations(roots.to_vec()),
        owner: SymbolHandle::invalid(),
        dependency_owner: None,
        scopes: Vec::new(),
        expressions: Vec::new(),
        statement: None,
        runtime_statement: None,
        seen_declarations: Membership::default(),
        seen_signatures: Membership::default(),
        seen_questions: Membership::default(),
        seen_dependencies: Membership::default(),
        seen_expressions: Membership::default(),
        seen_types: Membership::default(),
        product_inputs: &shared_inputs.product_inputs,
        product_alias_instances: &shared_inputs.product_alias_instances,
        seen_facts: Membership::default(),
        next_authored_symbol: None,
        error: None,
    };
    // A prepared application retains its declaration symbol but has its own
    // parameter and clause handles. Visit that actual read before considering
    // declaration-wide traversal or the standalone-signature fallback.
    for (signature, owner) in signature_views.iter().zip(view_owners) {
        if capture.declaration(signature.symbol) {
            capture.active_signature_view = Some(signature);
            capture.dependency_owner = (*owner != signature.symbol).then_some(*owner);
            crate::source_state::references::visit_signature(typed, &mut capture, signature);
            capture.dependency_owner = None;
            capture.active_signature_view = None;
        }
    }
    crate::source_state::references::visit_program_with_sidecars(typed, &mut capture, sidecars);
    // Some logical forms admit one stored signature rather than its entire
    // declaring trait. The root filter is still the reader's exact inventory.
    for &symbol in roots {
        if capture.seen_declarations.contains(&symbol) || capture.seen_signatures.contains(&symbol)
        {
            continue;
        }
        if let Some((_, signature)) = typed.trait_machine_signature(symbol) {
            if capture.declaration(symbol) {
                crate::source_state::references::visit_signature(typed, &mut capture, signature);
            }
            continue;
        }
        let mut contracts = typed
            .runtime_callable_contracts
            .iter()
            .filter(|(_, contract)| contract.signature.symbol == symbol);
        match (contracts.next(), contracts.next()) {
            (Some((_, contract)), None) => {
                if capture.declaration(symbol) {
                    crate::source_state::references::visit_signature(
                        typed,
                        &mut capture,
                        &contract.signature,
                    );
                }
            }
            _ => {
                capture.fail("admitted source root has no unique retained declaration or signature")
            }
        }
    }
    match capture.error {
        Some(error) => Err(error),
        None => {
            if capture.output.declarations.len() > 1
                && !capture.output.declarations.windows(2).all(|pair| {
                    (pair[0].arena_index(), pair[0].generation())
                        < (pair[1].arena_index(), pair[1].generation())
                })
            {
                if !capture
                    .output
                    .declarations
                    .is_sorted_by_key(|symbol| (symbol.arena_index(), symbol.generation()))
                {
                    capture
                        .output
                        .declarations
                        .sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
                }
                capture.output.declarations.dedup();
            }
            Ok(capture.output)
        }
    }
}

/// Source custody is a question input, never a package permission or proof.
pub fn declaration_custody(
    typed: &TypedTrees,
    symbol: SymbolHandle,
) -> Result<semantic_vocabulary::compiler_evaluation::DeclarationCustody, SelectionCaptureError> {
    lowered_source_publication::selection_questions::declaration_custody(typed, symbol)
        .map_err(|detail| SelectionCaptureError::new(detail.into()))
}
