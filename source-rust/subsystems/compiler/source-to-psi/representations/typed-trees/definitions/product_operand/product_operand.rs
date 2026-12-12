//! Product declaration lookups and the static operands retained for Build choices.
#[path = "formation/formation.rs"]
pub mod formation;
pub(crate) mod input_selections;
pub use input_selections::{
    ProductArgumentStep, ProductInputSelection, ProductInputSelectionTarget,
    ProductTypeSelectionSlot,
};

pub(crate) mod applications;
mod captures;
pub use applications::{ProductApplicationDemand, ProductOperandApplication};

pub(crate) mod occurrences;
pub use occurrences::{
    ProductSelectionOccurrence, collect_product_selection_occurrences, selections_in_machines,
    visit_build_selection_occurrences,
};

pub(crate) mod static_environment;
pub use static_environment::{capture_closed_operand, capture_static_environment};

use crate::source_state::TypedTrees;
use crate::source_state::expression::StaticMachineArgument;
use crate::source_symbols::JoinedPath;
use symbols::SymbolHandle;

pub use crate::declaration_selection::ProductOperandRole as ProductOperandKind;

/*
    A Build selection operand names a declaration by a bare path, such as
    `NativeConsole`. It is never an applied type, a conformance application,
    a value or an evidence projection. An authored type operand has no path,
    so it never qualifies.

    A type reference beside a path is not authored syntax. It is the record
    `retain_static_argument_contexts` keeps of an implementation operand's
    source scope. Reading that record as an authored type refused
    `select_provider<Console, NativeConsole>` and every program that selects
    a named provider.

    The record may accompany a bare path only when it names that same
    declaration with no arguments. Any other type reference still fails, so
    a record that drifted from its path cannot pass as bare.
*/
pub fn is_declaration_operand(typed: &TypedTrees, argument: &StaticMachineArgument) -> bool {
    argument.application.is_none()
        && argument.const_literal.is_none()
        && argument.evidence_projection.is_none()
        && !argument.path.is_empty()
        && (!argument.type_reference.is_valid()
            || retained_source_names_same_declaration(typed, argument))
}

fn retained_source_names_same_declaration(
    typed: &TypedTrees,
    argument: &StaticMachineArgument,
) -> bool {
    argument.symbol.is_valid()
        && typed
            .type_reference_table
            .contains_type_reference(argument.type_reference)
        && matches!(
            typed.type_reference_table.type_reference(argument.type_reference),
            crate::source_state::types::TypeReferenceNode::Named { symbol, .. } if *symbol == argument.symbol
        )
}

pub fn resolve_product_operand(
    typed: &TypedTrees,
    argument: &StaticMachineArgument,
    occurrence: source_text::SourceSpan,
    kind: ProductOperandKind,
) -> Option<symbols::SymbolHandle> {
    if !is_declaration_operand(typed, argument) {
        return None;
    }
    resolve_product_path(typed, &argument.path.joined_path(), occurrence, kind)
}

pub fn resolve_product_path(
    typed: &TypedTrees,
    path: &str,
    occurrence: source_text::SourceSpan,
    kind: ProductOperandKind,
) -> Option<symbols::SymbolHandle> {
    product_role_position(kind)?;
    let occurrence = typed.symbols.rejoin_product_occurrence(occurrence);
    let name = product_member_name(path);
    let token_bound_machines = match kind {
        ProductOperandKind::BoundarySubject => {
            let mut members = typed
                .machine_token_bindings()
                .iter()
                .filter(|binding| binding.is_boundary)
                .map(|binding| binding.symbol)
                .collect::<Vec<_>>();
            members.extend(
                typed
                    .boundary_token_requirements()
                    .map(|(_, member)| member.symbol),
            );
            members
        }
        ProductOperandKind::RootGrantSubject => typed
            .machine_token_bindings()
            .iter()
            .filter(|binding| binding.is_boundary)
            .map(|binding| binding.symbol)
            .collect::<Vec<_>>(),
        _ => Vec::new(),
    };
    let candidates = product_candidates(typed, kind);
    typed.symbols.find_build_subject_declaration_from_source(
        path,
        occurrence,
        candidates.into_iter().filter(|(symbol, _)| {
            typed.symbols.symbols().nodes().is_valid(*symbol)
                && product_member_name(typed.symbols.name(*symbol)) == name
        }),
        &token_bound_machines,
    )
}

/// Prepares one immutable declaration frontier for a batch of Build operands.
/// Access checks still use each operand's exact source occurrence.
pub struct ProductDeclarationLookup<'program> {
    program: &'program TypedTrees,
    declarations: ProductDeclarationIndex,
}

impl<'program> ProductDeclarationLookup<'program> {
    pub fn new(program: &'program TypedTrees, roles: &[ProductOperandKind]) -> Self {
        Self {
            program,
            declarations: program.build_product_declaration_index(roles),
        }
    }

    pub fn resolve(
        &self,
        path: &str,
        occurrence: source_text::SourceSpan,
        kind: ProductOperandKind,
    ) -> Option<SymbolHandle> {
        self.declarations
            .resolve(&self.program.symbols, path, occurrence, kind)
    }
}

impl ProductDeclarationIndex {
    pub(crate) fn resolve(
        &self,
        symbols: &crate::source_symbols::SymbolTable,
        path: &str,
        occurrence: source_text::SourceSpan,
        kind: ProductOperandKind,
    ) -> Option<SymbolHandle> {
        let token_bound_machines = match kind {
            ProductOperandKind::BoundarySubject => self.provider_family_members.as_slice(),
            ProductOperandKind::RootGrantSubject => {
                &self.provider_family_members[..self.free_token_machine_count]
            }
            _ => &[],
        };
        self.resolve_candidates(
            symbols,
            path,
            occurrence,
            &self.roles[product_role_position(kind)?],
            token_bound_machines,
        )
    }

    fn resolve_candidates(
        &self,
        symbols: &crate::source_symbols::SymbolTable,
        path: &str,
        occurrence: source_text::SourceSpan,
        rows: &[ProductDeclarationName],
        token_bound_machines: &[SymbolHandle],
    ) -> Option<SymbolHandle> {
        // The final name narrows the candidates. The symbol table checks the
        // complete path, source file and visibility at the authored occurrence.
        let name = product_member_name(path);
        let first = rows.partition_point(|row| row.name.as_ref() < name);
        if first >= rows.len() || rows[first].name.as_ref() != name {
            return None;
        }
        let last = if rows
            .get(first + 1)
            .is_none_or(|row| row.name.as_ref() != name)
        {
            first + 1
        } else {
            first + 2 + rows[first + 2..].partition_point(|row| row.name.as_ref() == name)
        };
        let occurrence = symbols.rejoin_product_occurrence(occurrence);
        symbols.find_build_subject_declaration_from_source(
            path,
            occurrence,
            rows[first..last]
                .iter()
                .map(|row| (row.symbol, row.is_public)),
            token_bound_machines,
        )
    }
}

const PRODUCT_ROLES: [ProductOperandKind; 12] = [
    ProductOperandKind::BoundarySubject,
    ProductOperandKind::RootGrantSubject,
    ProductOperandKind::Provider,
    ProductOperandKind::Requirement,
    ProductOperandKind::TestRequirement,
    ProductOperandKind::Data,
    ProductOperandKind::Representation,
    ProductOperandKind::Formal,
    ProductOperandKind::Field,
    ProductOperandKind::Case,
    ProductOperandKind::Domain,
    ProductOperandKind::CheckedMachine,
];

const fn product_role_position(role: ProductOperandKind) -> Option<usize> {
    match role {
        ProductOperandKind::BoundarySubject => Some(0),
        ProductOperandKind::RootGrantSubject => Some(1),
        ProductOperandKind::Provider => Some(2),
        ProductOperandKind::Requirement => Some(3),
        ProductOperandKind::TestRequirement => Some(4),
        ProductOperandKind::Data => Some(5),
        ProductOperandKind::Representation => Some(6),
        ProductOperandKind::Formal => Some(7),
        ProductOperandKind::Field => Some(8),
        ProductOperandKind::Case => Some(9),
        ProductOperandKind::Domain => Some(10),
        ProductOperandKind::CheckedMachine => Some(11),
        ProductOperandKind::WireCompatibilityFact => None,
    }
}

fn product_member_name(path: &str) -> &str {
    path.rsplit_once("::").map_or(path, |(_, name)| name)
}

struct ProductDeclarationName {
    name: Box<str>,
    symbol: SymbolHandle,
    is_public: bool,
}

#[derive(Default)]
pub(crate) struct ProductDeclarationIndex {
    roles: [Vec<ProductDeclarationName>; PRODUCT_ROLES.len()],
    provider_family_members: Vec<SymbolHandle>,
    // The prefix holds the token machines already eligible for a root grant.
    // Selecting a provider may group the following trait requirements too.
    free_token_machine_count: usize,
}

fn source_span_key(span: source_text::SourceSpan) -> (usize, usize, usize) {
    (span.source_id.0, span.span.start, span.span.end)
}

impl TypedTrees {
    fn product_declaration_names(
        &self,
        candidates: impl IntoIterator<Item = (SymbolHandle, bool)>,
    ) -> Vec<ProductDeclarationName> {
        let iter = candidates.into_iter();
        let mut rows = Vec::with_capacity(iter.size_hint().0);
        for (symbol, is_public) in iter {
            if self.symbols.symbols().nodes().is_valid(symbol) {
                rows.push(ProductDeclarationName {
                    name: product_member_name(self.symbols.name(symbol)).into(),
                    symbol,
                    is_public,
                });
            }
        }
        // Stable sorting retains the original representative of an operator family.
        if rows.len() > 1 && !rows.is_sorted_by(|left, right| left.name <= right.name) {
            rows.sort_by(|left, right| left.name.cmp(&right.name));
        }
        rows
    }

    fn build_product_declaration_index(
        &self,
        roles: &[ProductOperandKind],
    ) -> ProductDeclarationIndex {
        let mut role_mask = 0u16;
        for &role in roles {
            if let Some(position) = product_role_position(role) {
                role_mask |= 1u16 << position;
            }
        }
        let mut index = ProductDeclarationIndex::default();
        for (role_position, role) in PRODUCT_ROLES.into_iter().enumerate() {
            if (role_mask & (1u16 << role_position)) != 0 {
                index.roles[role_position] =
                    self.product_declaration_names(product_candidates(self, role));
            }
        }
        let has_boundary = (role_mask
            & (1u16 << product_role_position(ProductOperandKind::BoundarySubject).unwrap()))
            != 0;
        let has_root_grant = (role_mask
            & (1u16 << product_role_position(ProductOperandKind::RootGrantSubject).unwrap()))
            != 0;
        if has_boundary || has_root_grant {
            index.provider_family_members = self
                .machine_token_bindings()
                .iter()
                .filter(|binding| binding.is_boundary)
                .map(|binding| binding.symbol)
                .collect();
            index.free_token_machine_count = index.provider_family_members.len();
            if has_boundary {
                index.provider_family_members.extend(
                    self.boundary_token_requirements()
                        .map(|(_, member)| member.symbol),
                );
            }
        }
        index
    }
}

pub fn product_candidates(
    program: &TypedTrees,
    kind: ProductOperandKind,
) -> Vec<(SymbolHandle, bool)> {
    match kind {
        ProductOperandKind::Formal => program
            .traits()
            .iter()
            .filter(|owner| owner.is_boundary)
            .flat_map(|owner| {
                program
                    .trait_machine_signatures(owner)
                    .iter()
                    .flat_map(move |signature| {
                        program
                            .state_signature_parameters(signature)
                            .iter()
                            .map(move |formal| (formal.symbol, owner.is_public))
                    })
            })
            .collect(),
        ProductOperandKind::Case => program
            .data_definitions()
            .iter()
            .flat_map(|data| {
                program
                    .data_members(data)
                    .iter()
                    .filter_map(move |member| match member {
                        crate::source_state::data::DataMember::Variant(case) => {
                            Some((case.symbol, data.is_public))
                        }
                        crate::source_state::data::DataMember::Field(_) => None,
                    })
            })
            .collect(),
        ProductOperandKind::Field => {
            let mut fields = Vec::new();
            for data in program.data_definitions() {
                for member in program.data_members(data) {
                    match member {
                        crate::source_state::data::DataMember::Field(field) => {
                            fields.push((field.symbol, data.is_public))
                        }
                        crate::source_state::data::DataMember::Variant(case) => fields.extend(
                            program
                                .data_payload_fields(case)
                                .iter()
                                .map(|field| (field.symbol, data.is_public)),
                        ),
                    }
                }
            }
            fields
        }
        ProductOperandKind::WireCompatibilityFact => Vec::new(),
        ProductOperandKind::BoundarySubject => program
            .traits()
            .iter()
            .filter(|definition| definition.is_boundary)
            .map(|definition| (definition.symbol, definition.is_public))
            .chain(
                program
                    .machines()
                    .iter()
                    .filter(|machine| {
                        machine.supply_mode
                            == source_declarations::MachineSupplyMode::TopLevelRequirement
                    })
                    .map(|machine| (machine.symbol, machine.is_public)),
            )
            .chain(
                program
                    .all_operators()
                    .filter(|operator| operator.is_boundary)
                    .map(|operator| (operator.symbol, operator.is_public)),
            )
            .chain(
                program
                    .boundary_token_requirements()
                    .map(|(owner, member)| (member.symbol, owner.is_public)),
            )
            .collect::<Vec<_>>(),
        ProductOperandKind::RootGrantSubject => program
            .conformances()
            .iter()
            .map(|definition| (definition.symbol, definition.is_public))
            .chain(
                program
                    .machines()
                    .iter()
                    .filter(|machine| {
                        matches!(
                            machine.supply_mode,
                            source_declarations::MachineSupplyMode::AdmissionClaim
                                | source_declarations::MachineSupplyMode::TopLevelRequirement
                        )
                    })
                    .map(|machine| (machine.symbol, machine.is_public)),
            )
            .chain(
                program
                    .traits()
                    .iter()
                    .filter(|definition| definition.is_boundary)
                    .flat_map(|definition| {
                        program
                            .trait_machine_signatures(definition)
                            .iter()
                            .map(move |requirement| (requirement.symbol, definition.is_public))
                    }),
            )
            .collect(),
        ProductOperandKind::Provider => program
            .data_definitions()
            .iter()
            .map(|definition| (definition.symbol, definition.is_public))
            .chain(
                program
                    .conformances()
                    .iter()
                    .map(|definition| (definition.symbol, definition.is_public)),
            )
            .chain(program.const_declarations().iter().filter_map(|constant| {
                program.static_record_schema(constant.declared_type, constant.symbol)?;
                Some((constant.symbol, constant.is_public))
            }))
            .collect(),
        ProductOperandKind::Requirement => program
            .traits()
            .iter()
            .filter(|definition| definition.is_boundary)
            .flat_map(|definition| {
                program
                    .trait_machine_signatures(definition)
                    .iter()
                    .map(move |requirement| (requirement.symbol, definition.is_public))
            })
            .collect(),
        ProductOperandKind::CheckedMachine => program
            .machines()
            .iter()
            .filter(|machine| {
                machine.body_is_present
                    && machine.supply_mode == source_declarations::MachineSupplyMode::CheckedBody
            })
            .map(|machine| {
                let is_public = machine.is_public
                    || program
                        .owned_conformance_realization(machine.symbol)
                        .is_some_and(|(conformance, _)| conformance.is_public);
                (machine.symbol, is_public)
            })
            .collect(),
        ProductOperandKind::TestRequirement => program
            .traits()
            .iter()
            .filter(|definition| !definition.is_boundary)
            .flat_map(|definition| {
                program
                    .trait_machine_signatures(definition)
                    .iter()
                    .map(move |requirement| (requirement.symbol, definition.is_public))
            })
            .collect(),
        ProductOperandKind::Domain => program
            .domain_definitions()
            .iter()
            .map(|definition| (definition.symbol, definition.is_public))
            .collect(),
        ProductOperandKind::Data => program
            .data_definitions()
            .iter()
            .map(|definition| (definition.symbol, definition.is_public))
            .collect(),
        ProductOperandKind::Representation => program
            .conformances()
            .iter()
            .map(|definition| (definition.symbol, definition.is_public))
            .collect(),
    }
}

/// Resolve the source-owned semantic arrival signature without reading a
/// body or constructing display/type-identity copies. A matching spelling
/// outside the product's exact core vocabulary is never this declaration.
pub fn core_arrival_requirement<'program>(
    program: &'program TypedTrees,
    requirement: &str,
) -> Result<
    (
        &'program crate::source_state::trait_definition::TraitDefinition,
        &'program crate::source_state::signature::StateSignature,
    ),
    String,
> {
    let (owner, method) = requirement
        .split_once("::")
        .ok_or_else(|| "target semantic arrival has no requirement owner".to_owned())?;
    let mut declarations = program.traits().iter().filter(|definition| {
        definition.name.as_str() == owner
            && definition.is_boundary
            && program.symbols.core_vocabulary(definition.symbol)
                == Some(language_core::core_vocabulary::CoreVocabulary::ProgramStorageEntry)
            && program
                .symbols
                .symbol_source_span(definition.symbol)
                .and_then(|span| program.symbols.source_file(span))
                .is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                })
    });
    let definition = declarations.next().ok_or_else(|| {
        format!("target semantic arrival `{requirement}` has no exact core declaration")
    })?;
    if declarations.next().is_some() {
        return Err(format!(
            "target semantic arrival `{requirement}` has multiple core declaration instances"
        ));
    }
    let mut signatures = program
        .trait_machine_signatures(definition)
        .iter()
        .filter(|signature| signature.name.as_str() == method);
    let signature = signatures.next().ok_or_else(|| {
        format!("target semantic arrival `{requirement}` has no exact machine declaration")
    })?;
    if signatures.next().is_some() {
        return Err(format!(
            "target semantic arrival `{requirement}` has multiple machine declarations"
        ));
    }
    Ok((definition, signature))
}

#[derive(Clone, Copy)]
pub struct ProductEntryDeclaration<'program> {
    machine_symbol: SymbolHandle,
    pub name: &'program str,
    pub attached_data_symbol: SymbolHandle,
    pub type_parameters: arena::RootRows<'program, crate::source_state::data::TypeParameter>,
    pub entry: Option<ProductEntrySignature<'program>>,
}

#[derive(Clone, Copy)]
pub struct ProductEntrySignature<'program> {
    pub parameters: arena::RootRows<'program, crate::source_state::signature::StateParameter>,
    pub return_type: crate::source_state::types::TypeReferenceHandle,
}

impl<'program> ProductEntryDeclaration<'program> {
    pub fn from_declared_owner(
        program: &'program TypedTrees,
        symbol: SymbolHandle,
    ) -> Option<Self> {
        let machine = program.machine(symbol)?;
        let contracts = program.machine_contracts(machine);
        let states = program.machine_states(machine);
        if contracts.len() != machine.contracts.len() || states.len() != machine.states.len() {
            return None;
        }
        let first_state = states.first();
        let entry_contracts =
            first_state.map_or_else(Default::default, |entry| program.state_contracts(entry));
        if first_state.is_some_and(|entry| entry_contracts.len() != entry.contracts.len()) {
            return None;
        }
        if contracts.iter().chain(entry_contracts).any(|contract| {
            program.proof_facts.span_or_empty(contract.facts).len() != contract.facts.len()
        }) {
            return None;
        }
        Some(Self::from_machine(program, machine))
    }

    pub const fn machine_symbol(&self) -> SymbolHandle {
        self.machine_symbol
    }

    pub fn from_machine(
        program: &'program TypedTrees,
        machine: &'program crate::source_state::machine::Machine,
    ) -> Self {
        Self {
            machine_symbol: machine.symbol,
            name: machine.name.as_str(),
            attached_data_symbol: machine.attached_data_symbol,
            type_parameters: program.machine_type_parameters(machine),
            entry: program
                .machine_states(machine)
                .first()
                .map(|entry| ProductEntrySignature {
                    parameters: program.state_parameters(entry),
                    return_type: entry.return_type,
                }),
        }
    }
}

pub fn resolve_build_request_author(
    typed: &TypedTrees,
    author: source_text::SourceSpan,
) -> Result<SymbolHandle, String> {
    let target = source_span_key(typed.symbols.rejoin_product_occurrence(author));
    let mut matched = None;
    for machine in typed.machines() {
        if typed
            .symbols
            .symbol_source_span(machine.symbol)
            .is_some_and(|span| source_span_key(span) == target)
        {
            if matched.is_some() {
                return Err("executed Build request has ambiguous authored machine custody".into());
            }
            matched = Some(machine.symbol);
        }
    }
    matched.ok_or_else(|| "executed Build request has no authored selecting machine".into())
}

/// Retains exact authored-machine spans for one immutable source batch.
pub struct ProductRequestAuthors<'program> {
    program: &'program TypedTrees,
    authors: Vec<(source_text::SourceSpan, SymbolHandle)>,
}

/// Extracted declaration and author lookups for forming applications in a
/// mutable consuming program without cloning `TypedTrees`.
pub struct ProductSourceLookups {
    declarations: ProductDeclarationIndex,
    authors: Vec<(source_text::SourceSpan, SymbolHandle)>,
    types: Vec<ProductDeclarationName>,
}

impl ProductSourceLookups {
    pub fn new(program: &TypedTrees) -> Self {
        Self {
            declarations: program.build_product_declaration_index(&[
                ProductOperandKind::BoundarySubject,
                ProductOperandKind::RootGrantSubject,
                ProductOperandKind::Provider,
                ProductOperandKind::Requirement,
                ProductOperandKind::TestRequirement,
                ProductOperandKind::Domain,
                ProductOperandKind::CheckedMachine,
            ]),
            types: program.product_declaration_names(
                program
                    .data_definitions()
                    .iter()
                    .map(|row| (row.symbol, row.is_public))
                    .chain(
                        program
                            .type_aliases()
                            .iter()
                            .map(|row| (row.symbol, row.is_public)),
                    ),
            ),
            authors: collect_request_authors(program),
        }
    }

    pub fn resolve_declaration(
        &self,
        symbols: &crate::source_symbols::SymbolTable,
        path: &str,
        occurrence: source_text::SourceSpan,
        kind: ProductOperandKind,
    ) -> Option<SymbolHandle> {
        self.declarations.resolve(symbols, path, occurrence, kind)
    }

    pub fn resolve_type(
        &self,
        symbols: &crate::source_symbols::SymbolTable,
        path: &str,
        occurrence: source_text::SourceSpan,
    ) -> Option<SymbolHandle> {
        self.declarations
            .resolve_candidates(symbols, path, occurrence, &self.types, &[])
    }

    pub fn resolve_author(
        &self,
        symbols: &crate::source_symbols::SymbolTable,
        author: source_text::SourceSpan,
    ) -> Result<SymbolHandle, String> {
        resolve_request_author(symbols, &self.authors, author)
    }
}

fn collect_request_authors(program: &TypedTrees) -> Vec<(source_text::SourceSpan, SymbolHandle)> {
    let machines = program.machines();
    let mut authors = Vec::with_capacity(machines.len());
    for machine in machines {
        if let Some(span) = program.symbols.symbol_source_span(machine.symbol) {
            authors.push((span, machine.symbol));
        }
    }
    if authors.len() > 1 && !authors.is_sorted_by_key(|(span, _)| source_span_key(*span)) {
        authors.sort_unstable_by_key(|(span, _)| source_span_key(*span));
    }
    authors
}

fn resolve_request_author(
    symbols: &crate::source_symbols::SymbolTable,
    authors: &[(source_text::SourceSpan, SymbolHandle)],
    author: source_text::SourceSpan,
) -> Result<SymbolHandle, String> {
    let author = symbols.rejoin_product_occurrence(author);
    let key = source_span_key(author);
    let first = authors.partition_point(|(span, _)| source_span_key(*span) < key);
    if first >= authors.len() || source_span_key(authors[first].0) != key {
        return Err("executed Build request has no authored selecting machine".into());
    }
    if first + 1 < authors.len() && source_span_key(authors[first + 1].0) == key {
        return Err("executed Build request has ambiguous authored machine custody".into());
    }
    Ok(authors[first].1)
}

impl<'program> ProductRequestAuthors<'program> {
    pub fn new(program: &'program TypedTrees) -> Self {
        Self {
            program,
            authors: collect_request_authors(program),
        }
    }

    pub fn resolve(&self, author: source_text::SourceSpan) -> Result<SymbolHandle, String> {
        resolve_request_author(&self.program.symbols, &self.authors, author)
    }
}

/// Build each occurrence digest from the common path and source bytes of its file.
pub struct NativeBindingFormations<'program> {
    typed: &'program TypedTrees,
    source_prefix: Option<(source_text::SourceId, wire::crypto::blake3::Hasher)>,
}

impl<'program> NativeBindingFormations<'program> {
    pub fn new(typed: &'program TypedTrees) -> Self {
        Self {
            typed,
            source_prefix: None,
        }
    }

    pub fn form(
        &mut self,
        author: SymbolHandle,
        root: Option<SymbolHandle>,
        request: std::sync::Arc<crate::declaration_selection::ProductDeclarationRequest>,
    ) -> Result<crate::declaration_selection::NativeBindingFormation, String> {
        let typed = self.typed;
        let machine = typed
            .machine_by_symbol(author)
            .ok_or("native source author has no exact checked machine")?;
        let span = typed
            .symbols
            .symbol_provenance_source_span(author)
            .ok_or("native source author lost its source")?;
        let source = typed
            .symbols
            .source_file(span)
            .ok_or("native declaration has no retained source file")?;
        let callable_identity = typed
            .machine_callable_identity_text(machine)
            .ok_or("native declaration has no checked callable identity")?;
        let [operand] = request.operands.as_ref() else {
            return Err("native formation lost its exact requirement".into());
        };
        let prefix = match &mut self.source_prefix {
            Some((id, prefix)) if *id == span.source_id => prefix,
            slot => {
                let relative = source
                    .path
                    .strip_prefix(&source.package_root)
                    .map_err(|_| "native source is outside its checked package")?
                    .to_string_lossy();
                let mut prefix = wire::crypto::blake3::Hasher::new();
                prefix.update(b"omega.native-source-occurrence.v1\0");
                for bytes in [relative.as_bytes(), source.source.as_bytes()] {
                    prefix.update(&(bytes.len() as u64).to_le_bytes());
                    prefix.update(bytes);
                }
                &mut slot.insert((span.source_id, prefix)).1
            }
        };
        let mut digest = prefix.clone();
        for bytes in [callable_identity.as_bytes(), operand.path.as_bytes()] {
            digest.update(&(bytes.len() as u64).to_le_bytes());
            digest.update(bytes);
        }
        digest.update(&(request.source_span.span.start as u64).to_le_bytes());
        digest.update(&(request.source_span.span.end as u64).to_le_bytes());
        let root_scope = root
            .and_then(|root| typed.symbols.symbol_provenance_source_span(root))
            .is_some_and(|root| typed.symbols.same_source_package(span, root));
        Ok(crate::declaration_selection::NativeBindingFormation {
            request,
            author: span,
            author_package: typed.symbols.symbol_package_identity(author),
            root_scope,
            declaration_path: typed.symbols.display_path(author, "::"),
            callable_identity,
            source_occurrence_digest: digest.finalize().into(),
            resolution_stratum: source.resolution_stratum,
        })
    }
}

impl TypedTrees {
    pub fn same_product_operand_source(
        &self,
        left: &crate::declaration_selection::ProductDeclarationOperand,
        right: &crate::declaration_selection::ProductDeclarationOperand,
    ) -> bool {
        if left.path != right.path
            || self.symbols.rejoin_product_occurrence(left.source_span)
                != self.symbols.rejoin_product_occurrence(right.source_span)
        {
            return false;
        }
        match (&left.application, &right.application) {
            (None, None) => true,
            (Some(left), Some(right)) => {
                if std::sync::Arc::ptr_eq(left, right) || left == right {
                    return true;
                }
                let mut left = left.as_ref().clone();
                let mut right = right.as_ref().clone();
                left.remap_source_spans(|span| self.symbols.rejoin_product_occurrence(span));
                right.remap_source_spans(|span| self.symbols.rejoin_product_occurrence(span));
                left == right
            }
            _ => false,
        }
    }

    pub fn same_product_request_source(
        &self,
        left: &crate::declaration_selection::ProductDeclarationRequest,
        right: &crate::declaration_selection::ProductDeclarationRequest,
    ) -> bool {
        left.operation == right.operation
            && self.symbols.rejoin_product_occurrence(left.source_span)
                == self.symbols.rejoin_product_occurrence(right.source_span)
            && left.operands.len() == right.operands.len()
            && left
                .operands
                .iter()
                .zip(right.operands.iter())
                .all(|(left, right)| self.same_product_operand_source(left, right))
    }
}
#[cfg(test)]
mod declaration_lookup_tests;
