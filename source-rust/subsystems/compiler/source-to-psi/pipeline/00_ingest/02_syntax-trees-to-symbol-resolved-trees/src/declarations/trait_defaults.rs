/*
    Pre-resolution synthesis for trait machines with authored bodies, and for
    the sealed core `Equatable<T>` row.

    A named implementation may omit a requirement whose trait supplies a
    default body. Its closed block receives each omitted default as its own
    member row before symbol resolution, so typing, effects, proofs, dispatch
    and code generation reuse the ordinary member path.

    A closed `Name satisfies Equatable<T> { }` block that authors no `equals`
    member receives a compiler-emitted `equals` member whose
    body compares its two operands with `==`; typed lowering expands that
    comparison structurally for `T` (core equality acquisition in
    `wiki/spec/language/conformances.md`). The row belongs to the named
    implementation, never to `T`. A closed block of a core equality evidence
    trait that authors no `equals` receives the same row, written
    `reaches none terminates` because evidence admits it to
    proof clauses, and each law it does not author with an empty body: the
    checker proves that body from the field comparisons the structural
    `equals` states and each field's own evidence ("Synthesis separately
    derives each identity bridge only from the corresponding component
    evidence").

    Trait identity joins by exact source selection through the
    shared constant-header table, never by leaf spelling: same-leaf module
    declarations cannot share a default template, and an ambiguous authored
    trait name defers to ordinary resolution instead of guessing an owner.
    Package-aware callers retain the source map and loader-certified import
    bindings: rebuilding a source-free header table could merge same-path
    declarations from different packages during namespace/value validation.
    Synthesized references carry the selected declaration's logical path (or
    the authored occurrence itself) so complete resolution rejoins the same
    declaration. Each instantiated body and its helpers keep their own
    declaration selections even when their tokens came from the same default.
*/

use crate::declarations::declaration_selection::ConstantSelection;
use crate::tables::syntax_items;
use crate::tables::syntax_type_references;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    ConformanceItem, ConformanceMember, Item, ItemHandle, Machine, SatisfiesClause, State,
    StateSignature,
};
use syntax_trees::statement::StatementNode;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

const EMPTY_DEFAULT_BUCKET: usize = usize::MAX;

fn fnv1a_bytes(mut hash: u64, bytes: &[u8]) -> u64 {
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

fn hash_default_key(path: &str, ordinal: usize) -> u64 {
    let hash = fnv1a_bytes(0xcbf2_9ce4_8422_2325, path.as_bytes());
    fnv1a_bytes(hash, &(ordinal as u64).to_le_bytes())
}

fn hash_requirement_key(key: ((u32, u32), usize)) -> u64 {
    let mut hash = fnv1a_bytes(0xcbf2_9ce4_8422_2325, &key.0.0.to_le_bytes());
    hash = fnv1a_bytes(hash, &key.0.1.to_le_bytes());
    fnv1a_bytes(hash, &(key.1 as u64).to_le_bytes())
}

#[derive(Default)]
struct FlatExistingDefaults {
    entries: Vec<(String, usize)>,
    buckets: Vec<usize>,
}

impl FlatExistingDefaults {
    fn clear(&mut self) {
        self.entries.clear();
        self.buckets.fill(EMPTY_DEFAULT_BUCKET);
    }

    fn grow(&mut self) {
        let next_capacity = self.buckets.len().saturating_mul(2).max(16);
        self.buckets.clear();
        self.buckets.resize(next_capacity, EMPTY_DEFAULT_BUCKET);
        let mask = next_capacity - 1;
        for (entry_index, (path, ordinal)) in self.entries.iter().enumerate() {
            let mut slot = (hash_default_key(path.as_str(), *ordinal) as usize) & mask;
            while self.buckets[slot] != EMPTY_DEFAULT_BUCKET {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn contains(&self, path: &str, ordinal: usize) -> bool {
        if self.buckets.is_empty() {
            return false;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash_default_key(path, ordinal) as usize) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == EMPTY_DEFAULT_BUCKET {
                return false;
            }
            let (existing_path, existing_ordinal) = &self.entries[existing_index];
            if *existing_ordinal == ordinal && existing_path.as_str() == path {
                return true;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, path: String, ordinal: usize) -> bool {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.grow();
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash_default_key(path.as_str(), ordinal) as usize) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == EMPTY_DEFAULT_BUCKET {
                let entry_index = self.entries.len();
                self.entries.push((path, ordinal));
                self.buckets[slot] = entry_index;
                return true;
            }
            let (existing_path, existing_ordinal) = &self.entries[existing_index];
            if *existing_ordinal == ordinal && existing_path == &path {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

#[derive(Default)]
struct FlatRequirementKeySet {
    entries: Vec<((u32, u32), usize)>,
    buckets: Vec<usize>,
}

impl FlatRequirementKeySet {
    fn clear(&mut self) {
        self.entries.clear();
        self.buckets.fill(EMPTY_DEFAULT_BUCKET);
    }

    fn grow(&mut self) {
        let next_capacity = self.buckets.len().saturating_mul(2).max(16);
        self.buckets.clear();
        self.buckets.resize(next_capacity, EMPTY_DEFAULT_BUCKET);
        let mask = next_capacity - 1;
        for (entry_index, &key) in self.entries.iter().enumerate() {
            let mut slot = (hash_requirement_key(key) as usize) & mask;
            while self.buckets[slot] != EMPTY_DEFAULT_BUCKET {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, key: ((u32, u32), usize)) -> bool {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.grow();
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash_requirement_key(key) as usize) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == EMPTY_DEFAULT_BUCKET {
                let entry_index = self.entries.len();
                self.entries.push(key);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == key {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

type TraitSubstitution = std::rc::Rc<[(String, TypeReferenceHandle)]>;

fn empty_substitution() -> TraitSubstitution {
    std::rc::Rc::from([])
}

fn build_substitution(
    parameters: &[String],
    arguments: impl IntoIterator<Item = TypeReferenceHandle>,
) -> TraitSubstitution {
    let mut rows: Vec<(String, TypeReferenceHandle)> = parameters
        .iter()
        .zip(arguments)
        .map(|(name, handle)| (name.clone(), handle))
        .collect();
    if rows.len() > 1 {
        if !rows.is_sorted_by(|(left, _), (right, _)| left.as_str() <= right.as_str()) {
            rows.sort_by(|(left, _), (right, _)| left.as_str().cmp(right.as_str()));
        }
        let mut write_index = 0usize;
        for read_index in 0..rows.len() {
            if write_index > 0 && rows[write_index - 1].0 == rows[read_index].0 {
                rows[write_index - 1].1 = rows[read_index].1;
            } else {
                if write_index != read_index {
                    rows.swap(write_index, read_index);
                }
                write_index += 1;
            }
        }
        rows.truncate(write_index);
    }
    std::rc::Rc::from(rows)
}

#[derive(Clone)]
struct TraitDefaultsInput {
    /*
        Logical namespace path of the selected trait declaration. Synthesized
        references spell this path so they rejoin the exact owner instead of a
        same-leaf competitor.
    */
    path: String,
    has_lifetime_parameters: bool,
    lifetime_parameters: Vec<Identifier>,
    parameter_names: Vec<String>,
    has_own_default_body: bool,
    signatures: Vec<TraitSignatureInput>,
    requirements: Vec<TraitRequirementInput>,
}

#[derive(Clone, Copy)]
struct TraitSignatureInput {
    ordinal: usize,
    handle: arena::Handle<StateSignature>,
    has_default_body: bool,
}

#[derive(Clone)]
struct TraitRequirementInput {
    /*
        The exact required trait selected in the declaring trait's own source
        context. An invalid handle means the requirement name did not select
        one trait; ordinary resolution owns that diagnostic.
    */
    symbol: SymbolHandle,
    arguments: Vec<TypeReferenceHandle>,
}

#[derive(Clone)]
struct RequirementInstance {
    declaring_trait: SymbolHandle,
    requirement_ordinal: usize,
    signature: arena::Handle<StateSignature>,
    has_default_body: bool,
    substitution: TraitSubstitution,
}

fn trait_closure_has_defaults(
    owner: SymbolHandle,
    traits: &crate::tables::HandleMap<symbols::Symbol, TraitDefaultsInput>,
    visiting: &mut Vec<SymbolHandle>,
) -> bool {
    if visiting.contains(&owner) {
        return false;
    }
    let Some(trait_definition) = traits.get(&owner) else {
        return false;
    };
    if trait_definition.has_own_default_body {
        return true;
    }
    visiting.push(owner);
    for requirement in &trait_definition.requirements {
        let Some(required_trait) = traits.get(&requirement.symbol) else {
            continue;
        };
        if requirement.arguments.len() != required_trait.parameter_names.len() {
            continue;
        }
        if trait_closure_has_defaults(requirement.symbol, traits, visiting) {
            return true;
        }
    }
    false
}

pub(crate) fn synthesize_trait_defaults_with_selection(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection,
) -> Result<(), Vec<Diagnostic>> {
    let mut has_conformances = false;
    let mut has_refinement_contracts = false;
    for item in syntax.root_items() {
        match item {
            Item::Conformance(_) => has_conformances = true,
            Item::Trait(declaration)
                if declaration.refines.is_some()
                    && declaration
                        .refinement_clauses
                        .iter()
                        .any(|clause| !clause.signature.contracts.is_empty()) =>
            {
                has_refinement_contracts = true;
            }
            _ => {}
        }
        if has_conformances && has_refinement_contracts {
            break;
        }
    }
    if !has_conformances && !has_refinement_contracts {
        return Ok(());
    }

    let traits = syntax
        .root_items()
        .filter_map(|item| {
            let Item::Trait(trait_definition) = item else {
                return None;
            };
            let symbol = selection
                .trait_lookup(syntax, &trait_definition.name)
                .unique()?;
            let parameter_names = syntax_items(syntax)
                .type_parameters(trait_definition.type_parameters)
                .iter()
                .map(|parameter| parameter.name.as_str(syntax).to_string())
                .collect();
            let mut has_own_default_body = false;
            let signatures = syntax_items(syntax)
                .state_signatures(trait_definition.machines)
                .iter()
                .enumerate()
                .map(|(ordinal, &handle)| {
                    let has_default_body =
                        syntax.items.state_signature(handle).default_body.is_some();
                    if has_default_body {
                        has_own_default_body = true;
                    }
                    TraitSignatureInput {
                        ordinal,
                        handle,
                        has_default_body,
                    }
                })
                .collect::<Vec<_>>();
            let mut requirements = Vec::new();
            let requirement_symbol = |name: &Identifier| {
                selection
                    .trait_lookup(syntax, name)
                    .unique()
                    .unwrap_or_else(SymbolHandle::invalid)
            };
            for handle in
                syntax_type_references(syntax).type_reference_handles(trait_definition.parents)
            {
                match syntax.type_references.type_reference(*handle) {
                    TypeReferenceNode::Named(name) => requirements.push(TraitRequirementInput {
                        symbol: requirement_symbol(name),
                        arguments: Vec::new(),
                    }),
                    TypeReferenceNode::Generic {
                        base_name,
                        arguments,
                        ..
                    } => requirements.push(TraitRequirementInput {
                        symbol: requirement_symbol(base_name),
                        arguments: if arguments.is_empty() {
                            Vec::new()
                        } else {
                            syntax_type_references(syntax)
                                .type_reference_handles(*arguments)
                                .to_vec()
                        },
                    }),
                    _ => {}
                }
            }
            requirements.extend(
                syntax_items(syntax)
                    .identifier_path_members(trait_definition.requires)
                    .iter()
                    .map(|name| TraitRequirementInput {
                        symbol: requirement_symbol(name),
                        arguments: Vec::new(),
                    }),
            );
            Some((
                symbol,
                TraitDefaultsInput {
                    path: selection.declaration_path(symbol),
                    has_lifetime_parameters: !trait_definition.lifetime_parameters.is_empty(),
                    lifetime_parameters: if has_refinement_contracts {
                        trait_definition.lifetime_parameters.clone()
                    } else {
                        Vec::new()
                    },
                    parameter_names,
                    has_own_default_body,
                    signatures,
                    requirements,
                },
            ))
        })
        .collect::<crate::tables::HandleMap<symbols::Symbol, TraitDefaultsInput>>();

    if has_refinement_contracts {
        inherit_refinement_telescopes(syntax, selection, &|symbol| traits.get(&symbol))?;
    }

    if !has_conformances || traits.is_empty() {
        return Ok(());
    }

    let conformance_handles = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter(|&handle| matches!(syntax.root_item(handle), Item::Conformance(_)))
        .collect::<Vec<_>>();

    let mut diagnostics = Vec::new();
    let mut visiting = Vec::new();
    let mut seen = FlatRequirementKeySet::default();
    let mut requirements = Vec::new();
    let mut existing_defaults = FlatExistingDefaults::default();
    let mut added_members = Vec::new();
    let empty_sub = empty_substitution();
    for conformance_handle in conformance_handles {
        let (trait_symbol, trait_arguments, members_span, alias_span) = {
            let Item::Conformance(conformance) = syntax.root_item(conformance_handle) else {
                continue;
            };
            let Some(trait_symbol) = selection
                .trait_lookup(syntax, &conformance.trait_name)
                .unique()
            else {
                continue;
            };
            let Some(conformed_trait) = traits.get(&trait_symbol) else {
                continue;
            };
            let actual_arity = conformance.trait_arguments.count() as usize;
            if actual_arity != conformed_trait.parameter_names.len() {
                let trait_name = conformance.trait_name.as_str(syntax);
                let conformance_name = conformance
                    .alias
                    .as_ref()
                    .expect("parsed named implementations carry their name")
                    .as_str(syntax);
                diagnostics.push(
                    Diagnostic::error(format!(
                        "conformance `{conformance_name} satisfies {trait_name}` expects {} generic argument(s), got {actual_arity}",
                        conformed_trait.parameter_names.len(),
                    ))
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ConformanceArgumentCountMismatch,
                    ),
                );
                continue;
            }
            (
                trait_symbol,
                conformance.trait_arguments,
                conformance.members,
                conformance.alias.as_ref().map(|alias| alias.source_span()),
            )
        };
        let conformed_trait = &traits[&trait_symbol];
        let sealed = selection.header_symbols().sealed_intrinsic(trait_symbol);
        let has_sealed_equality = matches!(
            sealed,
            Some(
                language_core::sealed_intrinsics::SealedIntrinsic::EqualityProtocol
                    | language_core::sealed_intrinsics::SealedIntrinsic::EqualityEvidence
            )
        );
        visiting.clear();
        let has_closure_defaults = trait_closure_has_defaults(trait_symbol, &traits, &mut visiting);
        if !has_closure_defaults && !has_sealed_equality {
            continue;
        }
        let substitution = if trait_arguments.is_empty() {
            empty_sub.clone()
        } else {
            build_substitution(
                &conformed_trait.parameter_names,
                syntax_type_references(syntax)
                    .type_reference_handles(trait_arguments)
                    .iter()
                    .copied(),
            )
        };

        visiting.clear();
        seen.clear();
        requirements.clear();
        collect_requirement_instances(
            syntax,
            trait_symbol,
            &substitution,
            &traits,
            !has_sealed_equality,
            &mut visiting,
            &mut seen,
            &mut requirements,
        );
        let has_default_candidates = requirements
            .iter()
            .any(|requirement| requirement.has_default_body);
        if !has_default_candidates && !has_sealed_equality {
            continue;
        }

        added_members.clear();
        if has_default_candidates {
            existing_defaults.clear();
            for member in syntax_items(syntax).conformance_members(members_span) {
                if let ConformanceMember::TraitDefault {
                    declaring_trait,
                    requirement_ordinal,
                    ..
                } = member
                {
                    let declaring_path = declaring_trait.as_str(syntax);
                    if !existing_defaults.contains(declaring_path, *requirement_ordinal) {
                        existing_defaults.insert(declaring_path.to_string(), *requirement_ordinal);
                    }
                }
            }
            for requirement in &requirements {
                if !requirement.has_default_body {
                    continue;
                }
                let declaring_path = traits
                    .get(&requirement.declaring_trait)
                    .map(|definition| std::borrow::Cow::Borrowed(definition.path.as_str()))
                    .unwrap_or_else(|| {
                        std::borrow::Cow::Owned(
                            selection.declaration_path(requirement.declaring_trait),
                        )
                    });
                if existing_defaults
                    .contains(declaring_path.as_ref(), requirement.requirement_ordinal)
                {
                    continue;
                }
                let signature = instantiate_default_signature(
                    syntax,
                    requirement.signature,
                    &requirement.substitution,
                    conformance_handle,
                    &[],
                );
                let exact_requirement_owner = traits
                    .get(&requirement.declaring_trait)
                    .filter(|definition| {
                        !definition.has_lifetime_parameters && definition.parameter_names.is_empty()
                    })
                    .map(|definition| definition.path.as_str());
                let member_name =
                    implementation_member_name(alias_span, signature.name.as_str(syntax));
                let machine = machine_from_signature(
                    syntax,
                    member_name,
                    signature,
                    exact_requirement_owner,
                    Identifier::generated(declaring_path.as_ref()),
                );
                let owned_path = declaring_path.into_owned();
                added_members.push(ConformanceMember::TraitDefault {
                    declaring_trait: Identifier::generated(owned_path.as_str()),
                    requirement_ordinal: requirement.requirement_ordinal,
                    machine,
                });
                existing_defaults.insert(owned_path, requirement.requirement_ordinal);
            }
        }
        if has_sealed_equality
            && let Some(equality) = requirements.iter().find(|requirement| {
                selection
                    .header_symbols()
                    .sealed_intrinsic(requirement.declaring_trait)
                    == Some(language_core::sealed_intrinsics::SealedIntrinsic::EqualityProtocol)
            })
            && let Some(member) = synthesized_equality_member(
                syntax,
                alias_span,
                equality,
                members_span,
                conformance_handle,
                sealed == Some(language_core::sealed_intrinsics::SealedIntrinsic::EqualityEvidence),
            )
        {
            added_members.push(member);
            if sealed == Some(language_core::sealed_intrinsics::SealedIntrinsic::EqualityEvidence) {
                for law in requirements
                    .iter()
                    .filter(|law| law.declaring_trait == trait_symbol)
                {
                    let law_name = syntax
                        .items
                        .state_signature(law.signature)
                        .name
                        .as_str(syntax);
                    if syntax_items(syntax)
                        .conformance_members(members_span)
                        .iter()
                        .any(|member| authors(syntax, member, law_name))
                    {
                        continue;
                    }
                    added_members.push(synthesized_evidence_law(
                        syntax,
                        alias_span,
                        law,
                        &conformed_trait.path,
                        conformed_trait,
                        conformance_handle,
                    ));
                }
            }
        }
        if !added_members.is_empty() {
            let existing = syntax_items(syntax).conformance_members(members_span);
            let mut closed_members = Vec::with_capacity(existing.len() + added_members.len());
            closed_members.extend_from_slice(existing);
            closed_members.append(&mut added_members);
            let Item::Conformance(conformance_decl) = syntax.root_item(conformance_handle) else {
                continue;
            };
            let conformance_decl = conformance_decl.clone();
            replace_closed_members(syntax, conformance_handle, conformance_decl, closed_members);
        }
    }

    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

// A targeted postcondition uses the selected base requirement's telescope.
// Copy its types under this refinement's actuals before resolving its names.
fn inherit_refinement_telescopes<'catalog>(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection,
    selected_trait: &impl Fn(SymbolHandle) -> Option<&'catalog TraitDefaultsInput>,
) -> Result<(), Vec<Diagnostic>> {
    let refinements = syntax
        .root_item_handles()
        .iter()
        .filter_map(|handle| {
            let Item::Trait(declaration) = syntax.root_item(*handle) else {
                return None;
            };
            declaration
                .refines
                .filter(|_| {
                    declaration
                        .refinement_clauses
                        .iter()
                        .any(|clause| !clause.signature.contracts.is_empty())
                })
                .map(|base| (*handle, base))
        })
        .collect::<Vec<_>>();
    for (handle, base) in refinements {
        let (base_symbol, arguments_span, lifetime_count) =
            match syntax.type_references.type_reference(base) {
                TypeReferenceNode::Named(name) => (
                    selection.trait_lookup(syntax, name).unique(),
                    HandleSpan::empty(),
                    0usize,
                ),
                TypeReferenceNode::Generic {
                    base_name,
                    arguments,
                    lifetime_arguments,
                } => (
                    selection.trait_lookup(syntax, base_name).unique(),
                    *arguments,
                    lifetime_arguments.len(),
                ),
                _ => {
                    return Err(vec![
                        Diagnostic::error("a refinement postcondition needs a selected base trait")
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::InvalidRefinementPostcondition,
                            ),
                    ]);
                }
            };
        let base_trait = base_symbol.and_then(selected_trait).ok_or_else(|| {
            vec![
                Diagnostic::error("a refinement postcondition lost its selected base declaration")
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidRefinementPostcondition,
                    ),
            ]
        })?;
        if arguments_span.count() as usize != base_trait.parameter_names.len()
            || lifetime_count != base_trait.lifetime_parameters.len()
        {
            return Err(vec![
                Diagnostic::error(
                    "a refinement postcondition needs the complete base trait application",
                )
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidRefinementPostcondition,
                ),
            ]);
        }
        let substitution = if arguments_span.is_empty() {
            empty_substitution()
        } else {
            build_substitution(
                &base_trait.parameter_names,
                syntax_type_references(syntax)
                    .type_reference_handles(arguments_span)
                    .iter()
                    .copied(),
            )
        };
        let lifetimes = if lifetime_count == 0 {
            Vec::new()
        } else if let TypeReferenceNode::Generic {
            lifetime_arguments, ..
        } = syntax.type_references.type_reference(base)
        {
            base_trait
                .lifetime_parameters
                .iter()
                .zip(lifetime_arguments.iter().cloned())
                .map(|(formal, actual)| (formal.as_str(syntax).to_owned(), actual))
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        let Item::Trait(refinement) = syntax.root_item(handle) else {
            continue;
        };
        let mut refinement = refinement.clone();
        for clause in &mut refinement.refinement_clauses {
            if clause.signature.contracts.is_empty() {
                continue;
            }
            let Some(requirement) = &clause.requirement else {
                return Err(vec![
                    Diagnostic::error(
                        "a refinement postcondition names one exact base requirement",
                    )
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidRefinementPostcondition,
                    ),
                ]);
            };
            let requirement_str = requirement.as_str(syntax);
            let mut matched = base_trait.signatures.iter().filter(|candidate| {
                syntax
                    .items
                    .state_signature(candidate.handle)
                    .name
                    .as_str(syntax)
                    == requirement_str
            });
            let Some(selected) = matched.next().filter(|_| matched.next().is_none()) else {
                return Err(vec![
                    Diagnostic::error(
                        "a refinement postcondition must select exactly one base requirement",
                    )
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidRefinementPostcondition,
                    ),
                ]);
            };
            let inherited = instantiate_default_signature(
                syntax,
                selected.handle,
                &substitution,
                handle,
                &lifetimes,
            );
            clause.signature.parameters = inherited.parameters;
            clause.signature.type_parameters = inherited.type_parameters;
            clause.signature.lifetime_parameters = inherited.lifetime_parameters;
            clause.signature.conformance_bounds = inherited.conformance_bounds;
            clause.signature.native_callback_parameters = inherited.native_callback_parameters;
            clause.signature.return_type = inherited.return_type;
        }
        syntax.items.replace_item(handle, Item::Trait(refinement));
    }
    Ok(())
}

/*
    Collect every exact requirement identity in the inherited closure together
    with the generic substitution at this conformance. Closed conformances keep
    exact `(declaring trait, requirement)` rows, so unlike bodyless attached
    lookup this deliberately does not collapse or shadow same-leaf names.
*/
#[allow(clippy::too_many_arguments)]
fn collect_requirement_instances(
    syntax: &mut SyntaxTrees,
    owner: SymbolHandle,
    substitution: &TraitSubstitution,
    traits: &crate::tables::HandleMap<symbols::Symbol, TraitDefaultsInput>,
    only_defaults: bool,
    visiting: &mut Vec<SymbolHandle>,
    seen: &mut FlatRequirementKeySet,
    output: &mut Vec<RequirementInstance>,
) {
    if visiting.contains(&owner) {
        return;
    }
    visiting.push(owner);
    let Some(trait_definition) = traits.get(&owner) else {
        visiting.pop();
        return;
    };

    for declaration in &trait_definition.signatures {
        if only_defaults && !declaration.has_default_body {
            continue;
        }
        let key = (
            (owner.arena_index(), owner.generation()),
            declaration.ordinal,
        );
        if seen.insert(key) {
            output.push(RequirementInstance {
                declaring_trait: owner,
                requirement_ordinal: declaration.ordinal,
                signature: declaration.handle,
                has_default_body: declaration.has_default_body,
                substitution: substitution.clone(),
            });
        }
    }

    for requirement in &trait_definition.requirements {
        let Some(required_trait) = traits.get(&requirement.symbol) else {
            continue;
        };
        if requirement.arguments.len() != required_trait.parameter_names.len() {
            continue;
        }
        let required_substitution = if requirement.arguments.is_empty() {
            empty_substitution()
        } else if substitution.is_empty() {
            build_substitution(
                &required_trait.parameter_names,
                requirement.arguments.iter().copied(),
            )
        } else {
            syntax.share_pages();
            let snapshot = syntax.clone();
            let arguments =
                supplied_arguments(syntax, &snapshot, substitution, ItemHandle::invalid());
            let required_arguments = syntax.copy_type_arguments_with_bindings(
                &snapshot,
                &requirement.arguments,
                arguments,
            );
            build_substitution(&required_trait.parameter_names, required_arguments)
        };
        collect_requirement_instances(
            syntax,
            requirement.symbol,
            &required_substitution,
            traits,
            only_defaults,
            visiting,
            seen,
            output,
        );
    }

    visiting.pop();
}

fn replace_closed_members(
    syntax: &mut SyntaxTrees,
    handle: ItemHandle,
    mut conformance: ConformanceItem,
    members: Vec<ConformanceMember>,
) {
    let mut start = arena::Handle::invalid();
    let mut count = 0u32;
    for member in members {
        let member = syntax.items.append_conformance_member(member);
        if count == 0 {
            start = member;
        }
        count = count
            .checked_add(1)
            .expect("conformance member span count overflow");
    }
    conformance.members = HandleSpan::from_parts_or_empty(start, count);
    syntax
        .items
        .replace_item(handle, Item::Conformance(conformance));
}

/*
    The root trait whose closed implementations acquire a synthesized
    structural `equals` row. Only the authenticated bundled declaration
    grants synthesis; a user trait with the same name remains ordinary code.
*/

/*
    The `equals` member a closed `Equatable<T>` implementation receives when it
    authors no `equals` member for it: the trait's
    requirement signature instantiated at `T`, with the body `left == right`
    over its two parameters. Typed lowering expands that comparison
    structurally and routes every use of this row to the same expansion. A
    trait without exactly one type parameter and one two-parameter `equals`
    requirement synthesizes nothing; ordinary row completeness reports it.
*/
fn synthesized_equality_member(
    syntax: &mut SyntaxTrees,
    alias_span: Option<source_text::SourceSpan>,
    equality: &RequirementInstance,
    members_span: HandleSpan<ConformanceMember>,
    supplying_declaration: ItemHandle,
    evidence: bool,
) -> Option<ConformanceMember> {
    const EQUALS: &str = "equals";
    let requirement = syntax.items.state_signature(equality.signature);
    if equality.substitution.len() != 1
        || requirement.name.as_str(syntax) != EQUALS
        || requirement.default_body.is_some()
        || syntax_items(syntax)
            .conformance_members(members_span)
            .iter()
            .any(|member| {
                matches!(member, ConformanceMember::Synthesized(_))
                    || authors(syntax, member, EQUALS)
            })
    {
        return None;
    }
    if syntax.items.state_parameters(requirement.parameters).len() != 2 {
        return None;
    }
    let mut signature = instantiate_default_signature(
        syntax,
        equality.signature,
        &equality.substitution,
        supplying_declaration,
        &[],
    );
    let [left, right] = syntax.items.state_parameters(signature.parameters) else {
        return None;
    };
    if evidence {
        // Evidence admits its comparison to proof clauses, so it promises
        // `reaches none crashes none terminates`; effect checking still
        // proves the structural body keeps that promise.
        let site = alias_span.unwrap_or_default();
        signature.service_reach_keyword_source_spans = vec![site];
        signature.service_reaches = HandleSpan::empty();
        signature.contract_axes = language_core::CallableContractAxes::CLOSED_NONE;
        signature.terminates_guarantee = true;
    }
    let [left, right] = [*left, *right].map(|parameter| {
        let name =
            Identifier::generated(syntax.items.state_parameter(parameter).name.as_str(syntax));
        let member = syntax.expressions.append_identifier_path_member(name);
        syntax.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(member, 1),
            application: None,
        })
    });
    let equality = syntax
        .expressions
        .insert(ExpressionNode::Binary(TableBinaryExpression {
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
            negation: false,
            left,
            operator: BinaryOperator::Equal,
            right,
        }));
    let statement = syntax
        .statements
        .insert(StatementNode::Expression(equality));
    let statement = syntax.items.append_statement_handle(statement);
    signature.default_body = Some(syntax_trees::item::MachineBody {
        assembly_target_requirement: Default::default(),
        statements: HandleSpan::from_parts(statement, 1),
        nested_machines: HandleSpan::empty(),
    });
    Some(ConformanceMember::Synthesized(machine_from_signature(
        syntax,
        implementation_member_name(alias_span, EQUALS),
        signature,
        None,
        Identifier::default(),
    )))
}

fn authors(syntax: &SyntaxTrees, member: &ConformanceMember, name: &str) -> bool {
    match member {
        ConformanceMember::Machine(machine) => machine.name.as_str(syntax) == name,
        ConformanceMember::Selection { requirement, .. } => requirement.as_str(syntax) == name,
        ConformanceMember::Synthesized(_) | ConformanceMember::TraitDefault { .. } => false,
    }
}

/*
    The law a closed equality evidence implementation receives beside its
    synthesized structural `equals`: the trait's law instantiated at `T` with
    an empty body. The checker proves that body from the field comparisons
    the structural `equals` exposes and the component evidence for each
    field, exactly as it would an authored empty body; a field without that
    evidence, such as an IEEE float, leaves the law unproved
    (contracts.md, "Equality bridges and comparison facts").
*/
fn synthesized_evidence_law(
    syntax: &mut SyntaxTrees,
    alias_span: Option<source_text::SourceSpan>,
    law: &RequirementInstance,
    declaring_path: &str,
    evidence: &TraitDefaultsInput,
    supplying_declaration: ItemHandle,
) -> ConformanceMember {
    let mut signature = instantiate_default_signature(
        syntax,
        law.signature,
        &law.substitution,
        supplying_declaration,
        &[],
    );
    signature.default_body = Some(syntax_trees::item::MachineBody {
        assembly_target_requirement: Default::default(),
        statements: HandleSpan::empty(),
        nested_machines: HandleSpan::empty(),
    });
    let exact_requirement_owner = (!evidence.has_lifetime_parameters
        && evidence.parameter_names.is_empty())
    .then_some(declaring_path);
    let member_name = implementation_member_name(alias_span, signature.name.as_str(syntax));
    let machine = machine_from_signature(
        syntax,
        member_name,
        signature,
        exact_requirement_owner,
        Identifier::generated(declaring_path),
    );
    ConformanceMember::Synthesized(machine)
}

/*
    A member the compiler adds to a named implementation is named at the
    implementation's own name occurrence. That occurrence gives the row its
    package provenance and exact declaration owner: a generated name would
    belong to no package that may select it, and Terminal production could not
    identify the machine it emits for the row.
*/
fn implementation_member_name(
    alias_span: Option<source_text::SourceSpan>,
    member: &str,
) -> Identifier {
    alias_span.map_or_else(
        || Identifier::generated(member),
        |span| Identifier::new(member, span),
    )
}

/*
    Copy one default for one implementation, binding the trait's generic
    parameters to that implementation's arguments. The copy includes the body,
    so each instantiation owns its type nodes while its authored identifiers
    keep their source custody.
*/
fn instantiate_default_signature(
    syntax: &mut SyntaxTrees,
    signature_handle: arena::Handle<StateSignature>,
    substitution: &TraitSubstitution,
    supplying_declaration: ItemHandle,
    lifetimes: &[(String, Identifier)],
) -> StateSignature {
    if substitution.is_empty()
        && lifetimes.is_empty()
        && syntax
            .items
            .state_signature(signature_handle)
            .default_body
            .is_none()
    {
        return syntax.items.state_signature(signature_handle).clone();
    }
    syntax.share_pages();
    let snapshot = syntax.clone();
    let arguments = supplied_arguments(syntax, &snapshot, substitution, supplying_declaration);
    syntax.copy_state_signature_with_arguments(
        &snapshot,
        snapshot.items.state_signature(signature_handle),
        arguments,
        lifetimes,
    )
}

fn retain_missing_operand_owner(
    syntax: &mut SyntaxTrees,
    operand: TypeReferenceHandle,
    supplying_declaration: ItemHandle,
) {
    if matches!(syntax.type_references.supplied_operand_owner(operand), Ok(owner) if !owner.is_valid())
    {
        syntax
            .type_references
            .retain_supplied_operand_owner(operand, supplying_declaration);
    }
}

fn supplied_arguments(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    substitution: &TraitSubstitution,
    supplying_declaration: ItemHandle,
) -> Vec<syntax_trees::SuppliedSyntaxArgument> {
    if substitution.is_empty() {
        return Vec::new();
    }
    let mut arguments = Vec::with_capacity(substitution.len());
    for (binder, actual) in substitution.iter() {
        let ty = syntax.copy_type_reference_handle(snapshot, *actual);
        if supplying_declaration.is_valid() {
            let mut app_iter = syntax
                .type_references
                .type_alias_applications(ty)
                .map(|row| row.application);
            match (app_iter.next(), app_iter.next()) {
                (None, _) => {
                    drop(app_iter);
                    retain_missing_operand_owner(syntax, ty, supplying_declaration);
                }
                (Some(first), None) => {
                    drop(app_iter);
                    retain_missing_operand_owner(syntax, first, supplying_declaration);
                    retain_missing_operand_owner(syntax, ty, supplying_declaration);
                }
                (Some(first), Some(second)) => {
                    let mut applications = vec![first, second];
                    applications.extend(app_iter);
                    for operand in applications {
                        retain_missing_operand_owner(syntax, operand, supplying_declaration);
                    }
                    retain_missing_operand_owner(syntax, ty, supplying_declaration);
                }
            }
        }
        arguments.push(syntax_trees::SuppliedSyntaxArgument {
            binder: binder.clone(),
            ty,
        });
    }
    arguments
}

/*
    `default_body_trait` names the trait that authored `signature`'s body. The
    body keeps that trait's lexical scope for bare requirement names; it is
    empty for compiler-written bodies such as synthesized structural equality.
*/
fn machine_from_signature(
    syntax: &mut SyntaxTrees,
    machine_name: Identifier,
    signature: StateSignature,
    requirement_owner: Option<&str>,
    default_body_trait: Identifier,
) -> Machine {
    let body = signature
        .default_body
        .expect("selected implementation has a body");
    let state = State {
        name: Identifier::generated(signature.name.as_str(syntax)),
        parameters: signature.parameters,
        return_type: signature.return_type,
        contracts: HandleSpan::empty(),
        assembly_target_requirement: body.assembly_target_requirement,
        statements: body.statements,
    };
    let state = syntax.items.insert_state(&state);
    let state = syntax.items.append_state_handle(state);
    let satisfies = requirement_owner.map_or_else(HandleSpan::empty, |trait_path| {
        let requirement = Identifier::generated(signature.name.as_str(syntax));
        let clause = syntax.items.append_satisfies_clause(SatisfiesClause {
            trait_name: Identifier::generated(trait_path),
            lifetime_arguments: Vec::new(),
            arguments: HandleSpan::empty(),
            requirement: Some(requirement),
            alias: None,
            via: None,
            via_expression: ExpressionHandle::invalid(),
            via_keyword_source_span: None,
        });
        HandleSpan::from_parts(clause, 1)
    });
    let has_implementation_param = !signature.type_parameters.is_empty()
        && syntax
            .items
            .type_parameters(signature.type_parameters)
            .iter()
            .any(|parameter| {
                matches!(
                    parameter.kind,
                    syntax_trees::item::TypeParameterKind::Implementation
                )
            });
    let type_parameters = if has_implementation_param {
        let ordinary_parameters = syntax
            .items
            .type_parameters(signature.type_parameters)
            .iter()
            .filter(|parameter| {
                !matches!(
                    parameter.kind,
                    syntax_trees::item::TypeParameterKind::Implementation
                )
            })
            .cloned()
            .collect::<Vec<_>>();
        let mut filtered = HandleSpan::empty();
        for parameter in ordinary_parameters {
            let handle = syntax.items.append_type_parameter(parameter);
            filtered.push_contiguous(handle);
        }
        filtered
    } else {
        signature.type_parameters
    };
    Machine {
        name: machine_name,
        default_body_trait,
        attached_data: None,
        spelling: None,
        is_public: false,
        bodyless: false,
        boundary: false,
        generic_data_template: Default::default(),
        lifetime_parameters: signature.lifetime_parameters,
        type_parameters,
        satisfies,
        conformance_bounds: signature.conformance_bounds,
        terminates_guarantee: signature.terminates_guarantee,
        ranking_subjects: HandleSpan::<ExpressionHandle>::empty(),
        ranking_view: HandleSpan::empty(),
        ranking_view_arguments: HandleSpan::empty(),
        ranking_range: ExpressionHandle::invalid(),
        service_reach_is_installation_bound: false,
        service_reach_keyword_source_spans: signature.service_reach_keyword_source_spans,
        service_reaches: signature.service_reaches,
        invokes: signature.invokes,
        suspends: signature.suspends,
        suspends_keyword_source_spans: signature.suspends_keyword_source_spans,
        blocks: signature.blocks,
        blocks_keyword_source_spans: signature.blocks_keyword_source_spans,
        suspend_modality: signature.suspend_modality,
        block_modality: signature.block_modality,
        admitted_same_stack_bytes: 0,
        declares_no_crash_route: signature.contract_axes.declares_no_crash_route(),
        contracts: signature.contracts,
        states: HandleSpan::from_parts(state, 1),
        nested_machines: body.nested_machines,
    }
}
