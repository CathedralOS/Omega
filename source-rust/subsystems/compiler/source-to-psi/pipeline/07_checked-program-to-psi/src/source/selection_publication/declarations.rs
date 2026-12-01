//! Canonical declaration identities, callable scopes and core-operator catalogs.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;

use crate::AcceptedTerminalSource;
use crate::source_state::TypedTrees;
use crate::source_state::callable_values::RuntimeCallableContractHandle;
use crate::source_state::references::StaticArgumentRole;
use application_identity::type_identity::encoding::callable_declaration_path;
use diagnostics::Diagnostic;
use numerics::intrinsics::CoreIntegerOperatorSignature;
use record_storage::Record;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use semantic_vocabulary::source_selections::{
    SelectionBindingKind, SelectionDeclaration, SelectionPurpose, SelectionQuestions,
    SelectionReference,
};
use semantic_vocabulary::{SelectionDeclarationId, TargetMachineCallable};
use symbols::{SymbolHandle, SymbolKind};
use terminal_psi::TerminalModule;

use super::package_callables;
use super::{SymbolRows, refused, selection_context};

pub(super) fn intrinsic_identity(value: &impl Record, domain: &str) -> Result<String, Diagnostic> {
    let encoded = record_storage::encode(value, Default::default())
        .map_err(|error| refused(format!("intrinsic identity cannot be retained: {error}")))?;
    let mut identity = String::with_capacity(domain.len() + encoded.len() * 2);
    identity.push_str(domain);
    for byte in encoded {
        write!(identity, "{byte:02x}").expect("writing an owned string cannot fail");
    }
    Ok(identity)
}

pub(super) struct DeclarationIdentity {
    text: String,
    emitted: bool,
}

impl SymbolRows<DeclarationIdentity> {
    pub(super) fn retain_identity(
        &mut self,
        symbol: SymbolHandle,
        identity: &str,
        emitted: bool,
    ) -> Result<(), Diagnostic> {
        let row = self.get_or_insert_with(symbol, || DeclarationIdentity {
            text: identity.to_owned(),
            emitted,
        })?;
        if row.text != identity {
            return Err(refused(
                "one source declaration has competing checked identities",
            ));
        }
        row.emitted |= emitted;
        Ok(())
    }

    pub(super) fn is_emitted(&self, symbol: SymbolHandle) -> bool {
        self.get(&symbol).is_some_and(|row| row.emitted)
    }
}

#[derive(Default)]
pub(super) struct CallableScope {
    pub(super) contracts: Vec<RuntimeCallableContractHandle>,
    /// Exact (state, opened type) bindings captured by this applied field signature.
    pub(super) package_bindings: Vec<(SymbolHandle, SymbolHandle)>,
}

pub(super) struct Declarations<'source> {
    pub(super) typed: &'source TypedTrees,
    pub(super) build_entry_source: Option<&'source source_admission::SourceFile>,
    pub(super) ids: SymbolRows<SelectionDeclarationId>,
    pub(super) identities: SymbolRows<DeclarationIdentity>,
    pub(super) contracts: SymbolRows<CallableScope>,
    pub(super) callable_declarations: HashMap<(SelectionPurpose, String), SelectionDeclarationId>,
    pub(super) slot_boundaries:
        arena::IdTable<semantic_vocabulary::BoundaryMachineId, Option<SelectionDeclarationId>>,
    pub(super) sources: Vec<(SelectionDeclarationId, source_text::SourceSpan)>,
    pub(super) core_operators: BTreeMap<CoreIntegerOperatorSignature, SelectionDeclarationId>,
}

impl<'source> Declarations<'source> {
    pub(super) fn new(
        source: &'source AcceptedTerminalSource,
        module: &TerminalModule,
    ) -> Result<Self, Diagnostic> {
        let mut identities = SymbolRows::new(source.source().symbols.symbols().nodes().len());
        let elaboration = &source.closure().elaboration();
        for machine in &module.machines {
            let symbol = elaboration
                .machines
                .get(machine.id)
                .copied()
                .ok_or_else(|| refused("emitted machine has no exact source declaration"))?;
            let declaration = machine
                .declaration
                .as_ref()
                .ok_or_else(|| refused("emitted source machine has no checked declaration"))?;
            let identity = module
                .identities
                .text(declaration.semantic_declaration)
                .ok_or_else(|| refused("checked machine declaration lost its semantic identity"))?;
            identities.retain_identity(symbol, identity, true)?;
        }
        for (boundary, symbol) in elaboration.boundaries.iter() {
            if crate::provider_supply::is_generated_accessor_boundary(module, boundary) {
                continue;
            }
            let declaration = module
                .boundary_machine(boundary)
                .and_then(|boundary| boundary.declaration.as_ref())
                .ok_or_else(|| refused("source boundary has no exact checked declaration"))?;
            let owner = elaboration.boundary_owners.get(boundary).copied();
            let declaring_trait = source
                .source()
                .trait_machine_signature(*symbol)
                .map(|(trait_definition, _)| trait_definition.symbol);
            // An ordinary trait requirement inherited by multiple boundary
            // slots has one distinct slot-qualified boundary identity per slot,
            // not a single 1:1 identity keyed by the parent requirement symbol.
            if owner.is_some() && declaring_trait.is_some() && owner != declaring_trait {
                continue;
            }
            let identity = module
                .identities
                .text(declaration.source.semantic_declaration)
                .ok_or_else(|| refused("checked boundary lost its semantic identity"))?;
            identities.retain_identity(*symbol, identity, true)?;
        }
        // Anonymous Build records already have checked declaration identities.
        // Reuse their exact source associations, as for emitted machines; a
        // second hermetic-name lookup would discard that invocation custody.
        for source_record in &source.correspondence().records {
            let record = module
                .structural_type(source_record.record)
                .ok_or_else(|| refused("source record has no checked structural declaration"))?;
            let mut retain = |symbol, identity| -> Result<(), Diagnostic> {
                let identity = module
                    .identities
                    .text(identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| {
                        refused("checked source record lost its declaration identity")
                    })?;
                identities.retain_identity(symbol, identity, true)
            };
            retain(source_record.declaration, record.declaration_identity)?;
            let mut fields = record.shape.fields().collect::<Vec<_>>();
            fields.sort_unstable_by_key(|field| field.id);
            for field in &source_record.fields {
                let position = fields
                    .binary_search_by_key(&field.field, |field| field.id)
                    .map_err(|_| refused("source field has no checked structural declaration"))?;
                retain(field.declaration, fields[position].declaration_identity)?;
            }
        }
        for form in source.selection_forms().flatten() {
            for (symbol, identity) in form.invocation_declarations() {
                if module.identities.invocation_scope().is_none() {
                    return Err(refused(
                        "portable selection contains an invocation declaration",
                    ));
                }
                identities.retain_identity(*symbol, identity, false)?;
            }
        }
        // Prepare this association once. Only an admitted contract's meaning
        // is normalized, so unrelated generic contracts never become work.
        let mut contracts: SymbolRows<CallableScope> =
            SymbolRows::new(source.source().symbols.symbols().nodes().len());
        for (handle, contract) in source.source().runtime_callable_contracts.iter() {
            contracts
                .get_or_insert_with(contract.signature.symbol, CallableScope::default)?
                .contracts
                .push(handle);
        }
        package_callables::retain_bindings(source.source(), &mut contracts)?;
        let build_entry_source = module
            .entry
            .and_then(|entry| match entry {
                TargetMachineCallable::Machine(machine) => elaboration.machines.get(machine),
                TargetMachineCallable::Boundary(_) => None,
            })
            .and_then(|symbol| {
                source
                    .source()
                    .symbols
                    .symbol_provenance_source_span(*symbol)
            })
            .and_then(|span| source.source().symbols.source_file(span))
            .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build);
        Ok(Self {
            typed: source.source(),
            build_entry_source,
            ids: SymbolRows::new(source.source().symbols.symbols().nodes().len()),
            identities,
            contracts,
            callable_declarations: HashMap::new(),
            slot_boundaries: elaboration.boundaries.map(|_, _| None),
            sources: Vec::new(),
            core_operators: BTreeMap::new(),
        })
    }

    /// Rows for `typed` alone, with no accepted module behind them.
    #[cfg(test)]
    pub(super) fn detached(typed: &'source TypedTrees) -> Self {
        let count = typed.symbols.symbols().nodes().len();
        Self {
            typed,
            build_entry_source: None,
            ids: SymbolRows::new(count),
            identities: SymbolRows::new(count),
            contracts: SymbolRows::new(count),
            callable_declarations: HashMap::new(),
            slot_boundaries: arena::IdTable::default(),
            sources: Vec::new(),
            core_operators: BTreeMap::new(),
        }
    }

    pub(super) fn core_integer_operator(
        &mut self,
        output: &mut SelectionQuestions,
        application: CoreIntegerOperatorSignature,
    ) -> Result<SelectionDeclarationId, Diagnostic> {
        if !application.is_valid() {
            return Err(refused(
                "core integer operator has an invalid catalog application",
            ));
        }
        if let Some(id) = self.core_operators.get(&application) {
            return Ok(*id);
        }
        let identity = intrinsic_identity(&application, "core-integer-policy-operator-v1:")?;
        let id = output.declarations.push(SelectionDeclaration {
            identity: identity.clone(),
            callable_identity: Some(identity),
            name: format!("Core integer {:?}", application.operation()),
            custody: DeclarationCustody::Toolchain,
            purpose: SelectionPurpose::Product,
        });
        self.core_operators.insert(application, id);
        Ok(id)
    }

    pub(super) fn slot_boundary_declaration(
        &mut self,
        output: &mut SelectionQuestions,
        boundary: semantic_vocabulary::BoundaryMachineId,
        slot: SymbolHandle,
        requirement: SymbolHandle,
        checked_identity: &str,
    ) -> Result<SelectionDeclarationId, Diagnostic> {
        if let Some(Some(id)) = self.slot_boundaries.get(boundary) {
            return Ok(*id);
        }
        self.valid(slot, "boundary slot declaration")?;
        self.valid(requirement, "inherited boundary requirement")?;
        let custody =
            lowered_source_publication::selection_questions::declaration_custody(self.typed, slot)
                .map_err(refused)?;
        let purpose = self.purpose(slot)?;
        let span = self
            .typed
            .symbols
            .symbol_provenance_source_span(slot)
            .ok_or_else(|| refused("selected boundary slot has no retained source span"))?;
        let name = format!(
            "{}::{}",
            self.typed.symbols.display_path(slot, "::"),
            self.typed.symbols.name(requirement)
        );
        let id = output.declarations.push(SelectionDeclaration {
            identity: checked_identity.to_owned(),
            name,
            custody,
            purpose,
            callable_identity: None,
        });
        self.sources.push((id, span));
        let slot_entry = self
            .slot_boundaries
            .get_mut(boundary)
            .ok_or_else(|| refused("selected boundary slot has no checked boundary row"))?;
        *slot_entry = Some(id);
        Ok(id)
    }

    pub(super) fn source_span(
        &self,
        declaration: SelectionDeclarationId,
    ) -> Result<source_text::SourceSpan, Diagnostic> {
        self.sources
            .binary_search_by_key(&declaration, |(id, _)| *id)
            .ok()
            .map(|index| self.sources[index].1)
            .ok_or_else(|| refused("captured selection lost its source declaration"))
    }

    pub(super) fn valid(&self, symbol: SymbolHandle, role: &str) -> Result<(), Diagnostic> {
        if !symbol.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(symbol) {
            return Err(refused(format!(
                "source selection {role} has a missing or stale declaration coordinate {symbol:?}"
            )));
        }
        Ok(())
    }

    pub(super) fn purpose(&self, symbol: SymbolHandle) -> Result<SelectionPurpose, Diagnostic> {
        self.valid(symbol, "purpose owner")?;
        let source = self
            .typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .and_then(|span| self.typed.symbols.source_file(span))
            .ok_or_else(|| refused("source declaration has no retained source purpose"))?;
        let purpose = match source.dependency_scope {
            source_provenance::DependencyScope::Build => SelectionPurpose::Build,
            source_provenance::DependencyScope::Product => SelectionPurpose::Product,
        };
        Ok(match (self.build_entry_source, source.package_identity) {
            (Some(entry), Some(owner)) => {
                purpose.for_declaring_package(entry.package_identity, owner)
            }
            _ => purpose,
        })
    }

    pub(super) fn dictionary_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Result<SymbolHandle, Diagnostic> {
        self.valid(symbol, "declaration")?;
        let kind = self.typed.symbols.get(symbol).kind;
        // Applying a signature creates fresh formals so independent applications
        // cannot capture one another. A query about such a formal selects the
        // authored binder. The enclosing application carries its argument.
        if matches!(
            kind,
            SymbolKind::Parameter | SymbolKind::TypeParameter | SymbolKind::MachineParameter
        ) && !self.identities.is_emitted(symbol)
        {
            return self.written_declaration(symbol, kind);
        }
        if kind != SymbolKind::State || self.identities.is_emitted(symbol) {
            return Ok(symbol);
        }
        let Some((machine, _)) = self.typed.unique_machine_by_entry_state_symbol(symbol) else {
            let has_entry = self.typed.machine_states_named(symbol).any(|(machine, _)| {
                self.typed
                    .machine_states(machine)
                    .first()
                    .is_some_and(|entry| entry.symbol == symbol)
            });
            if has_entry {
                return Err(refused(format!(
                    "source selection state `{}` ({symbol:?}) has competing registered machine entries; source {:?}",
                    self.typed.symbols.display_path(symbol, "::"),
                    self.typed.symbols.symbol_provenance_source_span(symbol),
                )));
            }
            // Stored signatures retain their own declaration scope without
            // registering an executable machine. Its ordinary identity below
            // still authenticates the exact source/package provenance.
            return Ok(symbol);
        };
        self.valid(machine.symbol, "entry declaration")?;
        if !self.identities.is_emitted(machine.symbol) {
            // Only an actual emitted declaration supplies an entry alias.
            // An un-emitted source description keeps its genuine identity.
            return Ok(symbol);
        }
        if self.purpose(symbol)? != self.purpose(machine.symbol)? {
            return Err(refused(
                "source selection entry changes its owning declaration's purpose",
            ));
        }
        // The entry and its owning machine are one selected declaration, not
        // two dictionary rows with a copied identity. The original occurrence
        // and physical call still authenticate the exact entry independently.
        Ok(machine.symbol)
    }

    pub(super) fn identity(&mut self, symbol: SymbolHandle) -> Result<String, Diagnostic> {
        let symbol = self.dictionary_symbol(symbol)?;
        if let Some(identity) = self.identities.get(&symbol) {
            return Ok(identity.text.clone());
        }
        let identity = self
            .typed
            .normalized_hermetic_symbol_identity(symbol)
            .map_err(|detail| {
                super::refused_with(
                    diagnostics::PublicationRefusalKind::DeclarationSelectionMissingProvenance,
                    detail,
                )
            })?;
        self.identities.retain_identity(symbol, &identity, false)?;
        Ok(identity)
    }

    pub(super) fn callable_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic> {
        if self.typed.symbols.get(symbol).kind == SymbolKind::CallableContract {
            let contracts = self
                .contracts
                .get(&symbol)
                .ok_or_else(|| refused("callable declaration has no retained full contract"))?;
            let mut identity = None;
            for &contract in &contracts.contracts {
                let candidate = self
                    .typed
                    .runtime_callable_contract_identity(contract, &[])
                    .map_err(|error| refused(format!("callable selection identity: {error}")))?;
                if identity
                    .as_ref()
                    .is_some_and(|previous| previous != &candidate)
                {
                    return Err(refused(
                        "one callable declaration names different retained contracts",
                    ));
                }
                identity = Some(candidate);
            }
            identity
                .map(Some)
                .ok_or_else(|| refused("callable declaration has no contract row"))
        } else {
            Ok(None)
        }
    }

    pub(super) fn written_declaration(
        &self,
        mut symbol: SymbolHandle,
        kind: SymbolKind,
    ) -> Result<SymbolHandle, Diagnostic> {
        // Walk only copies of the same declaration kind. A generated child
        // can instead point to the declaration that introduced it.
        loop {
            let origin = self.typed.symbols.get(symbol).generated_from;
            if !origin.is_valid() {
                return Ok(symbol);
            }
            self.valid(origin, "applied declaration origin")?;
            if origin.arena_index() >= symbol.arena_index() {
                return Err(refused(
                    "applied declaration has no earlier declaration origin",
                ));
            }
            if self.typed.symbols.get(origin).kind != kind {
                return Ok(symbol);
            }
            symbol = origin;
        }
    }

    pub(super) fn declaration(
        &mut self,
        output: &mut SelectionQuestions,
        symbol: SymbolHandle,
    ) -> Result<SelectionDeclarationId, Diagnostic> {
        let symbol = self.dictionary_symbol(symbol)?;
        if let Some(id) = self.ids.get(&symbol) {
            return Ok(*id);
        }
        let callable_identity = self.callable_identity(symbol)?;
        let written = if callable_identity.is_some() {
            self.written_declaration(symbol, SymbolKind::CallableContract)?
        } else {
            symbol
        };
        let occurrence = self.identity(written)?;
        let identity = match &callable_identity {
            Some(meaning) => callable_declaration_path(&occurrence, meaning),
            None => occurrence,
        };
        let custody = lowered_source_publication::selection_questions::declaration_custody(
            self.typed, symbol,
        )
        .map_err(|detail| {
            super::refused_with(
                diagnostics::PublicationRefusalKind::DeclarationSelectionMissingProvenance,
                detail,
            )
        })?;
        let purpose = self.purpose(symbol)?;
        let span = self
            .typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .ok_or_else(|| refused("selected declaration has no retained source span"))?;
        let declaration = SelectionDeclaration {
            identity,
            name: self.typed.symbols.display_path(written, "::"),
            custody,
            purpose,
            callable_identity,
        };
        // Use the written declaration and its applied meaning. Equal copies
        // share a row; a different occurrence or contract needs its own row.
        let id = if declaration.callable_identity.is_some() {
            match self
                .callable_declarations
                .entry((purpose, declaration.identity.clone()))
            {
                std::collections::hash_map::Entry::Occupied(entry) => {
                    let id = *entry.get();
                    if output.declarations.get(id) != Some(&declaration)
                        || self.source_span(id)? != span
                    {
                        return Err(refused(
                            "one callable declaration identity has competing source evidence",
                        ));
                    }
                    self.ids.insert(symbol, id)?;
                    return Ok(id);
                }
                std::collections::hash_map::Entry::Vacant(entry) => {
                    *entry.insert(output.declarations.push(declaration))
                }
            }
        } else {
            output.declarations.push(declaration)
        };
        self.sources.push((id, span));
        self.ids.insert(symbol, id)?;
        Ok(id)
    }

    /// The source file and span a refusal names for `symbol`.
    pub(super) fn provenance(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(Option<&std::path::PathBuf>, source_text::SourceSpan)> {
        let span = self.typed.symbols.symbol_provenance_source_span(symbol)?;
        Some((
            self.typed.symbols.source_file(span).map(|file| &file.path),
            span,
        ))
    }

    pub(super) fn local_binding(
        &mut self,
        output: &mut SelectionQuestions,
        lexical_owner: SymbolHandle,
        symbol: SymbolHandle,
        declared_owner: SymbolHandle,
    ) -> Result<SelectionReference, Diagnostic> {
        self.valid(symbol, "local binding")?;
        self.valid(lexical_owner, "local binding lexical owner")?;
        self.valid(declared_owner, "local binding declaration owner")
            .map_err(|error| {
                let provenance = self.provenance(symbol);
                selection_context(
                    error,
                    format_args!(
                        "binding {} ({:?}), referenced from {}, source {provenance:?}",
                        self.typed.symbols.display_path(symbol, "::"),
                        self.typed.symbols.get(symbol).kind,
                        self.typed.symbols.display_path(lexical_owner, "::"),
                    ),
                )
            })?;
        if self.typed.symbols.get(symbol).parent != declared_owner {
            return Err(refused(
                "local selection changed its actual declaration owner",
            ));
        }
        let kind = match self.typed.symbols.get(symbol).kind {
            SymbolKind::Parameter | SymbolKind::Local => SelectionBindingKind::Value,
            SymbolKind::TypeParameter if self.typed.proof_parameter_contract(symbol).is_some() => {
                SelectionBindingKind::Proof
            }
            SymbolKind::TypeParameter => SelectionBindingKind::Type,
            SymbolKind::MachineParameter => SelectionBindingKind::Machine,
            SymbolKind::ConformanceParameter => SelectionBindingKind::Conformance,
            SymbolKind::PropositionParameter => SelectionBindingKind::Proof,
            SymbolKind::PropositionMachineParameter => SelectionBindingKind::PropositionMachine,
            _ => return Err(refused("resolved local selection names no actual binding")),
        };
        // A named witness is declared by its value binding. The checked
        // opening ties this exact witness and value to their lexical state.
        let scope_owner = if kind == SelectionBindingKind::Type
            && matches!(
                self.typed.symbols.get(declared_owner).kind,
                SymbolKind::Parameter | SymbolKind::Local
            ) {
            let state = self.typed.symbols.get(declared_owner).parent;
            let scoped_witness = self.typed.package_openings.iter().any(|(_, opening)| {
                opening.state == state
                    && opening.subject.steps.is_empty()
                    && matches!(opening.subject.root,
                        crate::source_state::package_openings::PackageSubjectRoot::Binding(owner)
                            if owner == declared_owner)
                    && opening.witnesses.iter().any(|(_, witness)|
                        matches!(self.typed.type_reference_table.type_reference(*witness),
                            crate::source_state::types::TypeReferenceNode::Named { symbol: named, .. }
                                if *named == symbol))
            });
            if scoped_witness {
                state
            } else {
                declared_owner
            }
        } else {
            declared_owner
        };
        // A formal belongs to the entry state, and the body is checked
        // in its machine's lexical scope. Follow the source declarations
        // first. When an enclosing static binder was copied, check the
        // actual parent chain of that specialization as well.
        let mut scopes = Vec::new();
        let mut sees_binding = |follow_copied_parents: bool| -> Result<bool, Diagnostic> {
            let first = scopes.len();
            let mut scope = lexical_owner;
            while scope.is_valid() {
                self.valid(scope, "enclosing local scope")?;
                if scopes[first..].contains(&scope) {
                    return Err(refused("local selection has a cyclic lexical scope"));
                }
                scopes.push(scope);
                if scope == scope_owner
                    || self.typed.machine_by_symbol(scope).is_some_and(|machine| {
                        self.typed
                            .machine_states(machine)
                            .iter()
                            .any(|state| state.symbol == scope_owner)
                    })
                {
                    return Ok(true);
                }
                scope = if self.typed.symbols.get(scope).kind == SymbolKind::CallableContract {
                    // The anonymous signature symbol belongs to the symbol-table root.
                    // Its exact contract occurrence records the source scope it captures.
                    let mut parents = self
                        .contracts
                        .get(&scope)
                        .into_iter()
                        .flat_map(|row| &row.contracts)
                        .map(|&handle| self.typed.runtime_callable_contract(handle).lexical_owner);
                    let parent = parents
                        .next()
                        .ok_or_else(|| refused("callable scope has no retained contract"))?;
                    self.valid(parent, "callable's enclosing source declaration")?;
                    if parents.any(|other| other != parent) {
                        return Err(refused(
                            "callable scope has ambiguous retained lexical parents",
                        ));
                    }
                    parent
                } else if let Some((owner, _)) = self.typed.owned_conformance_realization(scope) {
                    owner.symbol
                } else if !follow_copied_parents
                    && let Some(template) = self
                        .typed
                        .executable_application_template(scope)
                        .ok()
                        .flatten()
                {
                    template
                } else if !follow_copied_parents
                    && let Some(closed) = self.typed.closed_requirement_application(scope)
                {
                    closed.template
                } else {
                    self.typed.symbols.get(scope).parent
                };
            }
            Ok(false)
        };
        let visible = sees_binding(false)?
            || (!matches!(kind, SelectionBindingKind::Value)
                && self
                    .typed
                    .executable_application_template(declared_owner)
                    .is_ok_and(|application| application.is_some())
                && sees_binding(true)?)
            || (kind == SelectionBindingKind::Type
                && self
                    .contracts
                    .get(&lexical_owner)
                    .is_some_and(|row| row.package_bindings.contains(&(scope_owner, symbol))));
        if !visible {
            let description = |symbol: SymbolHandle| {
                (
                    self.typed.symbols.display_path(symbol, "::"),
                    symbol,
                    self.typed.symbols.get(symbol).kind,
                    self.provenance(symbol),
                )
            };
            return Err(selection_context(
                super::refused_with(
                    diagnostics::PublicationRefusalKind::DeclarationSelectionOutsideLexicalContext,
                    "selected local binding is outside its actual lexical context",
                ),
                format_args!(
                    "lexical owner {:?}; selected binding {:?}; declared owner {:?}; visited lexical scopes {:?}",
                    description(lexical_owner),
                    description(symbol),
                    description(declared_owner),
                    scopes.into_iter().map(description).collect::<Vec<_>>(),
                ),
            ));
        }
        Ok(SelectionReference::LocalBinding {
            owner: self.declaration(output, lexical_owner)?,
            kind,
            index: symbol.arena_index(),
            generation: symbol.generation(),
        })
    }

    pub(super) fn symbol_reference(
        &mut self,
        output: &mut SelectionQuestions,
        owner: SymbolHandle,
        symbol: SymbolHandle,
        role: StaticArgumentRole,
    ) -> Result<SelectionReference, Diagnostic> {
        self.valid(symbol, "reference target")?;
        if let Some(atom) = self.typed.symbols.builtin_type_atom(symbol) {
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&atom, "builtin-type-v1:")?,
            });
        }
        // The open-ended integer family (`u<N>`, `i<N>`) is builtin like each
        // width it names; it has no authored source or package.
        if let Some(sign) = self.typed.symbols.integer_family(symbol) {
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&sign, "builtin-integer-family-v1:")?,
            });
        }
        if let Some(function) = self.typed.symbols.builtin_function_for_symbol(symbol) {
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&function, "builtin-function-v1:")?,
            });
        }
        if let Some(member) = self.typed.symbols.builtin_type_member(symbol) {
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&member, "builtin-type-member-v1:")?,
            });
        }
        if let Some(declaration) = self.typed.symbols.fixed_core_declaration_for_symbol(symbol) {
            // Kernel vocabulary is installed at exact root slots. It has no
            // authored source/package and grants no invocation or proof rule.
            let ordinal = u8::try_from(declaration.ordinal())
                .map_err(|_| refused("fixed core declaration exceeds its closed ordinal"))?;
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&ordinal, "fixed-core-declaration-v1:")?,
            });
        }
        match self.typed.symbols.get(symbol).kind {
            SymbolKind::Parameter
            | SymbolKind::Local
            | SymbolKind::TypeParameter
            | SymbolKind::MachineParameter
            | SymbolKind::ConformanceParameter
            | SymbolKind::PropositionParameter
            | SymbolKind::PropositionMachineParameter
                if role == StaticArgumentRole::ValueDependency =>
            {
                self.local_binding(output, owner, symbol, self.typed.symbols.get(symbol).parent)
            }
            _ => Ok(SelectionReference::Declaration(
                self.declaration(output, symbol)?,
            )),
        }
    }
}
