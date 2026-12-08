use crate::read::refuse_at;
/*
Which declarations a compilation is responsible for, beyond the machines its
entries call: what the Build's selections name, and every declaration of the
subject. `wiki/spec/build/validation_subjects.md`: "A passed check
therefore means exactly: every declaration of the subject packages is valid,
and every declaration they depend on is valid", and the closure "starts from
every declaration of every subject, including unused ones".

So every authored subject declaration is a root here, used or not. A generic machine
is set aside for its own check form (`Elaboration::generic_templates`). Any
other authored machine becomes a `MachineId` and is read, lowered and judged like a
called one; its callees
follow as they do from an entry, whichever package declares them. A data
declaration is resolved as a record. A plain trait has each requirement's
contract read, and a plain implementation has each row set aside as the
statement that its machine refines the requirement
(`Elaboration::conformance_witnesses`). A transparent mathematical predicate
is formed under its own inputs, independently of any application. Every other
kind of declaration is refused as `Unsupported`, because leaving an unjudged
declaration out would accept it without a row or a refusal.

Whether a declaration belongs to the subject is decided from the source file
its symbol was declared in, never from a path or a name:

- A toolchain file, or a file of another admitted package, is a dependency.
  Its declarations are judged only when a subject declaration reaches them.
- A package's Build sources and Product sources are two programs
  (`wiki/spec/build/scoped_execution.md`, "Two checked contexts"). The
  compilation states which one it judges (`Compilation::purpose`); a file
  read under the other dependency scope is a dependency of this one. So a
  Product compilation leaves the Build program to the Build activation,
  which checks it before it runs, and that activation's compilation claims
  the subject's Build declarations and none of its Product declarations.
- A user file is a subject only when its package identity is requested.
  An explicit `None` subject selects standalone user source: every user file,
  whatever identity its completed Build derived for it. An empty request
  selects no full-package or standalone subject.
- A declaration with no source file cannot be placed, so it is refused.
*/

mod domain_declarations;

use semantic_vocabulary::{MachineId, PackageKeyIdentity};
use source_provenance::DependencyScope;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use crate::Unserved;
use crate::read::Program;
use crate::source_state::trait_definition::AppliedTraitScope;

/// Whether a declaration belongs to the subject package or a dependency.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Owner {
    Subject,
    /// Checked only when a subject declaration or entry reaches it.
    Dependency,
}

impl Program<'_> {
    fn owner(
        &self,
        entry: MachineId,
        symbol: SymbolHandle,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
    ) -> Checked<Owner> {
        let subject =
            crate::source_state::source_subjects::contains(self.typed, symbol, subjects, purpose)
                .map_err(|reason| crate::publication::identity(entry, reason))?;
        Ok(if subject {
            Owner::Subject
        } else {
            Owner::Dependency
        })
    }

    /// Ensures every Build entry comes from a toolchain or Build-scope file so
    /// a Product declaration cannot run with Build permissions.
    pub fn build_entry_context(
        &self,
        first: MachineId,
        purpose: DependencyScope,
        entries: &[SymbolHandle],
    ) -> Checked<()> {
        if purpose != DependencyScope::Build {
            return Ok(());
        }
        let symbols = &self.typed.symbols;
        for entry in entries {
            let in_context = entry
                .is_valid()
                .then(|| symbols.symbol_provenance_source_span(*entry))
                .flatten()
                .and_then(|span| symbols.source_file(span))
                .is_some_and(|file| {
                    file.origin.is_toolchain() || file.dependency_scope == DependencyScope::Build
                });
            if !in_context {
                return Err(crate::reject(
                    first,
                    self.declared_at(*entry),
                    "Build entry outside the Build source context",
                ));
            }
        }
        Ok(())
    }

    /// Roots every declaration named by Build selections (machines, data,
    /// boundaries, traits, and conformances), regardless of owning package.
    ///
    /// Native bindings claim both the named requirement and its boundary trait
    /// using the normal boundary reader so signatures and ceilings obey the
    /// same rules even when uncalled. Visibility was checked when the Build
    /// binding was approved. Unsupported selection kinds are refused; providers
    /// are checked through `supplied_slots`, not here.
    pub fn selected_declarations(
        &mut self,
        entry: MachineId,
        selected: &[SymbolHandle],
    ) -> Checked<()> {
        let typed = self.typed;
        for symbol in selected {
            if let Some(owner) = typed
                .trait_definition_by_symbol(*symbol)
                .filter(|owner| owner.is_boundary)
            {
                self.claim_boundary_trait(entry, owner)?;
                continue;
            }
            if self.trait_declaration(entry, *symbol)?
                || self.conformance_declaration(entry, *symbol)?
            {
                self.admitted_declarations.include(*symbol);
                continue;
            }
            if self.select_native_provider(entry, *symbol)? {
                continue;
            }
            if typed.machine_by_symbol(*symbol).is_some() {
                let machine = self.subject_machine(*symbol)?;
                self.fixed_contracts
                    .push(crate::read::FixedContract::Interface(machine));
            } else if let Some(data) = self.data_declaration(*symbol) {
                let names_only = names_only(data);
                self.admitted_declarations.include(*symbol);
                if !names_only {
                    self.record(entry, *symbol)?;
                }
            } else if let Some((_, requirement)) = typed
                .trait_machine_signature(*symbol)
                .filter(|(owner, requirement)| owner.is_boundary && requirement.symbol == *symbol)
            {
                if requirement.type_parameters.is_empty() {
                    self.boundary_declaration(entry, *symbol)?;
                } else {
                    self.applied_boundaries(entry, *symbol)?;
                }
            } else if let Some(owner) = typed
                .trait_definition_by_symbol(*symbol)
                .filter(|owner| owner.is_boundary)
            {
                self.declared_service(entry, owner)?;
            } else if !symbol.is_valid() {
                return Err(crate::publication::identity(
                    entry,
                    "Build selection without a valid declaration symbol",
                ));
            } else {
                return Err(crate::reject(
                    entry,
                    self.declared_at(*symbol),
                    "Build selection that is not a machine, a data type or a boundary",
                ));
            }
        }
        Ok(())
    }

    /// Reads every closed stage-04 application of a parameterized boundary
    /// requirement (such as `utf8<const Units: u64, const Bytes: u64>`). If a
    /// library never closes any application itself, nothing is published here
    /// and each caller closes and reads its own application.
    fn applied_boundaries(&mut self, entry: MachineId, requirement: SymbolHandle) -> Checked<()> {
        let applications: Vec<SymbolHandle> = self
            .typed
            .closed_requirement_applications()
            .filter(|application| application.template == requirement)
            .map(|application| application.signature.symbol)
            .collect();
        for application in applications {
            self.boundary_declaration(entry, application)?;
        }
        Ok(())
    }

    /// Roots each chosen provider for its slot: reads every implementing
    /// machine with its declared contract and queues its refinement check as a
    /// conformance wrapper. Refuses unsupported supplies by name so no
    /// provider passes unchecked.
    pub fn supplied_slots(&mut self, entry: MachineId, supplies: &[crate::Supply]) -> Checked<()> {
        let typed = self.typed;
        let unserved = |what| Err(refuse_at(entry, Unserved::Declaration(what)));
        for supply in supplies {
            if typed.symbols.sealed_intrinsic(supply.slot)
                == Some(
                    language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement,
                )
            {
                self.checked_float_machine_supply(entry, *supply)?;
                continue;
            }
            // A slot is either a whole trait or one requirement; ordinary
            // traits grant no boundary capability.
            let owner = match typed.trait_definition_by_symbol(supply.slot) {
                Some(owner) => {
                    // Whole-trait supply carries no static arguments.
                    if !owner.lifetime_parameters.is_empty()
                        || !owner.type_parameters.is_empty()
                        || !owner.conformance_bounds.is_empty()
                        || owner.refines.is_some()
                        || !owner.refinement_clauses.is_empty()
                    {
                        return unserved("whole-trait supply with parameters or refinements");
                    }
                    if !owner.requires.is_empty() {
                        if !owner.is_boundary {
                            return unserved(
                                "whole-trait supply of an ordinary trait with parents",
                            );
                        }
                        let receiving = AppliedTraitScope::abstract_scope(owner);
                        let supplied = typed
                            .conformance_by_symbol(supply.provider)
                            .and_then(|selected| {
                                AppliedTraitScope::from_conformance(typed, selected)
                            })
                            .and_then(|scope| scope.declaring_scope(typed, owner.symbol));
                        if !supplied.is_some_and(|scope| {
                            typed.requirement_contract_scopes_match(&receiving, &scope)
                        }) {
                            return Err(crate::reject(
                                entry,
                                self.declared_at(supply.provider),
                                "provider does not supply the boundary's exact application",
                            ));
                        }
                        // Check parent contracts; this loop only supplies
                        // methods declared directly on `owner`.
                        receiving
                            .try_visit(typed, &mut |parent| {
                                if parent.declaration.symbol != owner.symbol
                                    && !parent.declaration.machines.is_empty()
                                {
                                    return Err("whole-trait supply with inherited methods");
                                }
                                Ok(())
                            })
                            .map_err(|what| refuse_at(entry, Unserved::Declaration(what)))?;
                        self.require_boundary_parent_contract(entry, &receiving)?;
                    }
                    owner
                }
                None => match typed.trait_machine_signature(supply.slot) {
                    Some((owner, requirement)) if requirement.symbol == supply.slot => owner,
                    _ => {
                        return Err(crate::publication::identity(
                            entry,
                            "provider supply of a slot that is not a trait or one of its requirements",
                        ));
                    }
                },
            };
            let application = match typed.conformance_by_symbol(supply.provider) {
                Some(provider) => AppliedTraitScope::from_conformance(typed, provider)
                    .and_then(|scope| scope.declaring_scope(typed, owner.symbol))
                    .ok_or_else(|| {
                        crate::publication::identity(
                            entry,
                            "supply lost its declaring trait application",
                        )
                    })?,
                None => AppliedTraitScope::abstract_scope(owner),
            };
            for requirement in supply.requirements(typed) {
                let requested = typed
                    .closed_requirement_application(requirement)
                    .map(|closed| (requirement, closed.template));
                let template = requested.map_or(requirement, |(_, template)| template);
                let machine = match supply.realization(typed, template) {
                    Ok(machine) => machine,
                    Err(reason) => {
                        return Err(crate::reject(
                            entry,
                            self.declared_at(supply.provider),
                            reason,
                        ));
                    }
                };
                let (_, header) = typed.trait_machine_signature(template).ok_or_else(|| {
                    crate::publication::identity(entry, "supply lost its required header")
                })?;
                let mut members =
                    self.conformance_method_bodies(entry, &application, header, machine)?;
                if let Some((closed, _)) = requested {
                    members.retain(|(header, _)| header.symbol == closed);
                    if members.is_empty() {
                        return Err(crate::publication::identity(
                            entry,
                            "provider does not give the closed requirement a prepared specialized body",
                        ));
                    }
                }
                for (header, machine) in members {
                    let requirement = header.symbol;
                    let witness = crate::ConformanceWitness {
                        declaring_trait: owner.symbol,
                        requirement,
                        implementation: machine.symbol,
                        value_arguments: Vec::new(),
                    };
                    let root = self.provider(machine.symbol, owner.symbol, requirement)?;
                    if !self
                        .fixed_contracts
                        .contains(&crate::read::FixedContract::Interface(root))
                    {
                        self.fixed_contracts
                            .push(crate::read::FixedContract::Interface(root));
                    }
                    // Only boundary traits declare external services; ordinary
                    // policies still get checked bodies and refinement proofs.
                    if owner.is_boundary {
                        self.boundary_declaration(root, requirement)?;
                        let supplied = crate::SuppliedRequirement {
                            provider: supply.provider,
                            requirement,
                            machine: root,
                        };
                        if !self.supplied.contains(&supplied) {
                            self.supplied.push(supplied);
                        }
                    }
                    // Avoid duplicate conformance checks when multiple supplies
                    // reference the same requirement.
                    if !self.conformance_witnesses.contains(&witness) {
                        self.conformance_witnesses.push(witness);
                    }
                }
            }
        }
        Ok(())
    }

    fn checked_float_machine_supply(
        &mut self,
        entry: MachineId,
        supply: crate::Supply,
    ) -> Checked<()> {
        let typed = self.typed;
        let Some(machine) = typed.machine_by_symbol(supply.provider) else {
            return Err(crate::publication::identity(
                entry,
                "checked float realization has no machine declaration",
            ));
        };
        if !machine.body_is_present {
            return Err(crate::publication::identity(
                entry,
                "checked float realization has no executable body",
            ));
        }
        let Some((boundary, signature)) = self.read_boundary_declaration(entry, supply.slot)?
        else {
            return Err(crate::publication::identity(
                entry,
                "checked float realization lost its numeric boundary",
            ));
        };
        let root = self.subject_machine(machine.symbol)?;
        if !self
            .fixed_contracts
            .contains(&crate::read::FixedContract::Interface(root))
        {
            self.fixed_contracts
                .push(crate::read::FixedContract::Interface(root));
        }
        let supplied = crate::SuppliedRequirement {
            provider: machine.symbol,
            requirement: supply.slot,
            machine: root,
        };
        if self.supplied.contains(&supplied) {
            return Ok(());
        }
        let Some(boundary_row) = self.boundaries.rows.get(boundary) else {
            return Err(crate::publication::identity(
                entry,
                "checked float realization lost its boundary row",
            ));
        };
        let source_requirement = boundary_row.declaration.callable.clone();
        let envelope = crate::callables::static_contracts::StaticSourceEnvelope {
            service_reach: crate::callables::static_contracts::SourceServiceCeiling::Closed(
                boundary_row.envelope.service_reach.clone(),
            ),
            invocations: boundary_row.envelope.invocations.clone(),
            suspends: boundary_row.envelope.suspends,
            blocks: boundary_row.envelope.blocks,
            termination: boundary_row.envelope.termination.clone(),
        };
        let Some(source_candidate) = typed.machine_callable_identity_text(machine) else {
            return Err(crate::publication::identity(
                entry,
                "checked float realization has no callable identity",
            ));
        };
        let provider_identity = typed.symbols.display_path(machine.symbol, "::");
        if provider_identity.is_empty() {
            return Err(crate::publication::identity(
                entry,
                "checked float realization has no declaration path",
            ));
        }
        let package = typed.symbols.symbol_package_identity(machine.symbol);
        self.static_contracts.conformances.push(
            crate::callables::static_contracts::SourceConformance {
                declaration: machine.symbol,
                requirement: supply.slot,
                application: source_requirement.clone(),
                implementation: crate::callables::static_contracts::SourceImplementation::Machine(
                    root,
                ),
                captured_scalars: Vec::new(),
                signature,
                envelope,
                provider: Some(
                    crate::callables::static_contracts::StaticProviderCandidate {
                        boundary,
                        declaration: machine.symbol,
                        provider_identity,
                        source_requirement,
                        source_candidate,
                        package,
                    },
                ),
            },
        );
        self.supplied.push(supplied);
        Ok(())
    }

    /// Collects subject proof machines and recursive mathematical data types in
    /// declaration order; the ordinary reader skips these so each is either
    /// read or refused here.
    /// Whether `symbol` declares an admission claim: a bodyless boundary
    /// machine whose `ensures` is an axiom claim until admitted, not a
    /// checked theorem (contracts.md, "Axioms and receiving policy").
    pub(crate) fn is_admission_claim(&self, symbol: SymbolHandle) -> bool {
        self.typed
            .machine_by_own_or_state_symbol(symbol)
            .is_some_and(|machine| {
                machine.supply_mode == source_declarations::MachineSupplyMode::AdmissionClaim
                    && !machine.body_is_present
            })
    }

    /// A claim has no body to check or lower. Outside the mathematical
    /// signature its declaration is read as the boundary its calls name.
    /// Whether `symbol` is one.
    pub(crate) fn admission_claim(
        &mut self,
        entry: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<bool> {
        if !self.is_admission_claim(symbol) {
            return Ok(false);
        }
        self.read_boundary_declaration(entry, symbol)
            .map_err(|refusal| self.read_failure_at(refusal, symbol, "the admission claim"))?;
        Ok(true)
    }

    pub(crate) fn mathematical_subjects(
        &self,
        entry: MachineId,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
    ) -> Checked<(
        Vec<SymbolHandle>,
        Vec<arena::Handle<crate::source_state::data::DataDefinition>>,
    )> {
        let typed = self.typed;
        let mut machines = Vec::new();
        for machine in typed.machines() {
            let instantiation = typed
                .machine_instantiation(machine.symbol)
                .map_err(|reason| crate::publication::identity(entry, reason))?;
            // Include specializations of type-only templates alongside open
            // templates checked in their own binder scope.
            let type_instance = instantiation.is_some_and(|instantiation| {
                matches!(
                    instantiation,
                    crate::source_state::MachineInstantiation::Specialization(_)
                ) && typed
                    .machine_by_symbol(instantiation.template())
                    .is_some_and(|template| self.type_template(template))
            });
            if machine.purpose.is_active_case_visitor()
                || !self.proof_machine(machine)
                || (instantiation.is_some() && !type_instance)
                || (self.type_template(machine)
                    && !self.open_type_template(machine)
                    && self.named_law_clause(machine).is_none())
                || self.conformance_template_row(machine)
                || (!type_instance
                    && self.owner(entry, machine.symbol, subjects, purpose)? != Owner::Subject)
            {
                continue;
            }
            // Machines nested inside indexed-data theorems are read with the
            // enclosing theorem (`families`).
            if self
                .enclosing_machine(machine.symbol)
                .and_then(|outer| typed.machine_by_symbol(outer))
                .is_some_and(|outer| self.is_family_theorem(outer))
            {
                continue;
            }
            if self.is_generic_template(machine)
                && !self.mathematical_template(machine)
                && !self.open_type_template(machine)
                && !self.is_family_theorem(machine)
            {
                return Err(self.read_failure_at(
                    refuse_at(
                        entry,
                        Unserved::Machine("generic machine over data that contains itself"),
                    ),
                    machine.symbol,
                    "the mathematical declaration",
                ));
            }
            if !self.projection_subject(entry, machine)? {
                machines.push(machine.symbol);
            }
        }
        let mut data = Vec::new();
        for handle in typed.roots.data_definitions.handles() {
            let declared = typed.tables.data_definitions.get(handle);
            if self.owner(entry, declared.symbol, subjects, purpose)? != Owner::Subject {
                continue;
            }
            if !declared.type_parameters.is_empty()
                && let Some(selection) = declared
                    .quotient
                    .as_ref()
                    .and_then(|q| q.equivalence.as_ref())
                && let Some(implementation) =
                    typed.conformance_by_symbol(selection.conformance_symbol)
                && !implementation.type_parameters.is_empty()
            {
                for row in &implementation.rows {
                    if let Some(machine) = typed.machine_by_symbol(row.realization_machine)
                        && !self.proof_machine(machine)
                        && !machines.contains(&machine.symbol)
                    {
                        machines.push(machine.symbol);
                    }
                }
            }
            // Generic mathematical data is declared from its template on first
            // application (`generic_data`).
            if !names_only(declared)
                && declared.type_parameters.is_empty()
                && (self.is_mathematical_data(declared) || declared.quotient.is_some())
            {
                data.push(handle);
            }
        }
        // Closed generic data lives in the declaration arena outside the authored
        // roots. Each selected quotient has its own carrier, relation and laws.
        for (handle, declared) in typed.tables.data_definitions.iter() {
            if let Some(reference) = declared.generic_instance
                && typed.data_application_is_closed(reference)
                && declared.quotient.is_some()
                && !data.contains(&handle)
                && self.owner(entry, declared.symbol, subjects, purpose)? == Owner::Subject
            {
                data.push(handle);
            }
        }
        Ok((machines, data))
    }

    /// True if `symbol` belongs to the requested subject packages.
    pub(crate) fn owned_by_subject(
        &self,
        entry: MachineId,
        symbol: SymbolHandle,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
    ) -> Checked<bool> {
        Ok(self.owner(entry, symbol, subjects, purpose)? == Owner::Subject)
    }

    /// Reads one recursive mathematical data declaration.
    pub(crate) fn mathematical_data(
        &mut self,
        entry: MachineId,
        handle: arena::Handle<crate::source_state::data::DataDefinition>,
    ) -> Checked<()> {
        let data = self.typed.tables.data_definitions.get(handle);
        match data.generic_instance {
            Some(reference) => self.record_at(entry, reference),
            None => self.record(entry, data.symbol),
        }
        .map(|_| ())
        .map_err(|refusal| {
            self.read_failure_at(refusal, data.symbol, "the mathematical declaration")
        })
    }

    pub fn subject_declarations(
        &mut self,
        entry: MachineId,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
        domain_schemas: &[prepared_source::DomainSchema],
    ) -> Checked<()> {
        // Concrete evaluations only check their entry closure, not every file
        // loaded for name resolution.
        if subjects.is_empty() {
            return Ok(());
        }
        let typed = self.typed;
        // Read each declaration independently; when collecting errors
        // (`collected`), `keep` records refusals and continues.
        for machine in typed.machines() {
            let read = (|| -> Checked<()> {
                // Skip specializations and active-case visitors: those are
                // demand-driven (rooting a case helper here would bypass its
                // dispatcher's coverage check), while generic templates get
                // their own check form below.
                if machine.purpose.is_active_case_visitor() {
                    if !typed.symbols.symbols().nodes().is_valid(machine.symbol)
                        || typed.symbols.authored_origin(machine.symbol) == machine.symbol
                    {
                        return Err(crate::publication::identity(
                            entry,
                            "active-case helper without its generating declaration",
                        ));
                    }
                    return Ok(());
                }
                if typed
                    .machine_instantiation(machine.symbol)
                    .map_err(|reason| crate::publication::identity(entry, reason))?
                    .is_some()
                {
                    return Ok(());
                }
                if self.owner(entry, machine.symbol, subjects, purpose)? != Owner::Subject {
                    return Ok(());
                }
                // Proof machines over recursive data live in the mathematical
                // signature and are never lowered.
                if self.proof_machine(machine) {
                    return Ok(());
                }
                if self.projection_subject(entry, machine)? {
                    return Ok(());
                }
                if self.select_native_provider(entry, machine.symbol)? {
                    return Ok(());
                }
                // A claim over runtime data is read as the boundary
                // declaration it is; one over mathematical data is stated by
                // the signature as an assumed law instead (`proof_machine`).
                if self.admission_claim(entry, machine.symbol)? {
                    return Ok(());
                }
                // A bodyless boundary machine's `ensures` is an axiom claim
                // until admitted, not a checked theorem (contracts.md, "Axioms
                // and receiving policy"). It has no body to check: its
                // declaration is read as the boundary its citations name.
                // Check generic machines (including implementation-only
                // generics) once via `generic_templates`, not as closed bodies.
                if !self.is_generic_template(machine) {
                    if self
                        .float_meaning_subject(entry, machine)
                        .map_err(|refusal| {
                            self.read_failure_at(refusal, machine.symbol, "the proof declaration")
                        })?
                    {
                        return Ok(());
                    }
                    self.admitted_declarations.include(machine.symbol);
                    let id = self.subject_machine(machine.symbol)?;
                    self.subject_machines.push(id);
                } else {
                    // The template's own check form records admission after
                    // reading its signature and body.
                    self.generic_templates.push(machine.symbol);
                }
                Ok(())
            })();
            self.keep(read)?;
        }
        for data in typed.data_definitions() {
            let read = (|| -> Checked<()> {
                if self.owner(entry, data.symbol, subjects, purpose)? != Owner::Subject
                    || names_only(data)
                {
                    return Ok(());
                }
                if self.is_mathematical_data(data) {
                    return Ok(());
                }
                // Generic data declarations are checked as templates until a
                // concrete type applies them.
                if data.type_parameters.is_empty() {
                    self.admitted_declarations.include(data.symbol);
                    self.record(entry, data.symbol).map_err(|refusal| {
                        self.read_failure_at(refusal, data.symbol, "the data declaration")
                    })?;
                } else if data.requires_facts.is_empty() {
                    self.subject_data_template(entry, data).map_err(|refusal| {
                        self.read_failure_at(refusal, data.symbol, "the generic data declaration")
                    })?;
                    if !self.generic_templates.contains(&data.symbol) {
                        self.admitted_declarations.include(data.symbol);
                    }
                } else {
                    // Data predicates must be checked with rigid binders in
                    // their own generic check form.
                    self.generic_templates.push(data.symbol);
                }
                Ok(())
            })();
            self.keep(read)?;
        }
        let mut domain_forms =
            vec![domain_declarations::DomainForm::Unread; typed.domain_definitions().len()];
        for domain in typed.domain_definitions() {
            let read = (|| -> Checked<()> {
                if self.owner(entry, domain.symbol, subjects, purpose)? == Owner::Subject {
                    self.subject_domain(entry, domain, domain_schemas, &mut domain_forms)?;
                }
                Ok(())
            })();
            self.keep(read)?;
        }
        for declared in typed.traits() {
            let read = (|| -> Checked<()> {
                if self.owner(entry, declared.symbol, subjects, purpose)? == Owner::Subject {
                    if declared.is_boundary {
                        self.claim_boundary_trait(entry, declared)
                            .map_err(|refusal| {
                                self.read_failure_at(refusal, declared.symbol, "the trait")
                            })?;
                    } else {
                        self.trait_declaration(entry, declared.symbol)
                            .map_err(|refusal| {
                                self.read_failure_at(refusal, declared.symbol, "the trait")
                            })?;
                    }
                    self.admitted_declarations.include(declared.symbol);
                }
                Ok(())
            })();
            self.keep(read)?;
        }
        for declared in typed.conformances() {
            let read = (|| -> Checked<()> {
                // Law-only conformances backed purely by proof machines live
                // in the mathematical signature and have no runtime code.
                if !declared.rows.is_empty()
                    && declared.rows.iter().all(|row| {
                        typed
                            .machine_by_symbol(row.realization_machine)
                            .is_some_and(|machine| self.proof_machine(machine))
                    })
                {
                    return Ok(());
                }
                if self.owner(entry, declared.symbol, subjects, purpose)? == Owner::Subject {
                    // Check generic conformances as templates and closed ones
                    // as concrete conformance checks.
                    let checked = if self.is_generic_conformance(declared) {
                        self.generic_conformance_witnesses(entry, declared)
                    } else {
                        self.conformance_declaration(entry, declared.symbol)
                            .map(|_| ())
                    };
                    checked.map_err(|refusal| {
                        self.read_failure_at(refusal, declared.symbol, "the implementation")
                    })?;
                    self.admitted_declarations.include(declared.symbol);
                }
                Ok(())
            })();
            self.keep(read)?;
        }
        for constant in typed.const_declarations() {
            let read = (|| -> Checked<()> {
                if self.owner(entry, constant.symbol, subjects, purpose)? == Owner::Subject {
                    self.subject_constant(entry, constant)?;
                }
                Ok(())
            })();
            self.keep(read)?;
        }
        for (definition_index, definition) in typed.mathematical_definitions().iter().enumerate() {
            let read = (|| -> Checked<()> {
                // Preparation also instantiates relation bodies inside generic
                // rows. A copy referring to the row's type binder is checked in
                // that row; the declaration itself is checked under its own binders.
                if definition.application.as_ref().is_some_and(|application| {
                    application.arguments.iter().any(|argument| {
                        !crate::source_state::domain::index_argument_is_closed(typed, *argument)
                    })
                }) {
                    return Ok(());
                }
                // Definitions returning indexed data are checked by the
                // mathematical reader (`families::evidence_definition`).
                if self.returns_indexed_data(definition)
                    || self.kernel_mathematical_definition(definition)
                {
                    return Ok(());
                }
                if self.owner(entry, definition.symbol, subjects, purpose)? == Owner::Subject {
                    self.mathematical_predicate_definition(
                        entry,
                        definition_index,
                        crate::read::logical::MathematicalAddressContext::Ordinary,
                        &[],
                    )?;
                }
                Ok(())
            })();
            self.keep(read)?;
        }
        // Verify each token binding matches its named machine's signature and
        // contracts before accepting it.
        for binding in typed.machine_token_bindings() {
            if self.owner(entry, binding.symbol, subjects, purpose)? != Owner::Subject {
                continue;
            }
            let matches_machine = typed
                .machine_by_symbol(binding.symbol)
                .is_some_and(|machine| {
                    typed.machine_states(machine).first().is_some_and(|state| {
                        binding.spelling.is_some()
                            && binding.spelling == machine.spelling
                            && binding.is_public == machine.is_public
                            && binding.is_boundary
                                == matches!(machine.supply_mode,
                            source_declarations::MachineSupplyMode::Boundary
                                | source_declarations::MachineSupplyMode::TopLevelRequirement)
                            && binding.lifetime_parameters == machine.lifetime_parameters
                            && binding.type_parameters == machine.type_parameters
                            && binding.parameters == state.parameters
                            && binding.return_type == state.return_type
                            && binding.contracts == machine.contracts
                            && binding.token_count == 0
                            && (!binding.home_domain.is_valid()
                                || typed.domain_definition(binding.home_domain).is_some())
                    })
                });
            if !matches_machine {
                self.keep(Err(crate::publication::identity(
                    entry,
                    "operator binding does not describe its named machine",
                )))?;
            }
        }
        for alias in typed.type_aliases() {
            if self.owner(entry, alias.symbol, subjects, purpose)? != Owner::Subject {
                continue;
            }
            // Callables involving mathematical data have no runtime value and
            // are read by the mathematical reader.
            if self.is_mathematical_callable(alias.expansion) {
                continue;
            }
            if alias.type_parameters.is_empty()
                && alias.lifetime_parameters.is_empty()
                && alias.conformance_bounds.is_empty()
            {
                self.served(entry, alias.symbol)?;
                self.alias_expansion(entry, alias)?;
            } else {
                self.generic_templates.push(alias.symbol);
            }
        }
        for measure in typed.measures() {
            if self.owner(entry, measure.symbol, subjects, purpose)? != Owner::Subject {
                continue;
            }
            // Package-private measure declarations are checked where a
            // `terminates by` clause uses them (`apply_declared_measure`).
            self.served(entry, measure.symbol)?;
        }
        // Refuse any remaining subject declarations outside supported kinds.
        let unjudged = [
            (symbols_of(typed.operators(), |row| row.symbol), "operator"),
            (
                symbols_of(typed.propositions(), |row| row.symbol),
                "proposition",
            ),
            (
                typed
                    .wire_schemas()
                    .iter()
                    .filter(|schema| schema.encoding.is_some())
                    .map(|schema| schema.symbol)
                    .collect(),
                "wire schema",
            ),
        ];
        for (declared, kind) in unjudged {
            for symbol in declared {
                if self.owner(entry, symbol, subjects, purpose)? == Owner::Subject {
                    self.keep(Err(refuse_at(entry, Unserved::Declaration(kind))))?;
                }
            }
        }
        Ok(())
    }

    /// Records `Err` into `self.collected` when batching errors, or returns it
    /// immediately otherwise (`elaborate_source_for` still fails at the end).
    pub(crate) fn keep(&mut self, result: Checked<()>) -> Checked<()> {
        match (result, self.collected.as_mut()) {
            (Err(refused), Some(collected)) => {
                collected.push(refused);
                Ok(())
            }
            (result, _) => result,
        }
    }
}

mod templates;
pub(in crate::read) use templates::{
    served_requirement_conformance_bounds, served_trait_header,
};
use templates::{judged_where_used, names_only, symbols_of};
#[cfg(test)]
mod tests;
