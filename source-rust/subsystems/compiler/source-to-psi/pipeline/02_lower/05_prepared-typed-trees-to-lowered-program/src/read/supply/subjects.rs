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

impl Program<'_> {
    /// Validates a generic data declaration's header and member types as
    /// written (for example `data Buffer<T, const Capacity: u64>`).
    ///
    /// Concrete applications validate full arguments and resolve fields in
    /// `record_at` (`generics.md`). Here we check that the unapplied template
    /// itself stays within supported parameter kinds (types, implementations,
    /// copyable address-free consts/values, and static record schemas) and
    /// that every field type forms under those binders. Refuses anything else.
    fn subject_data_template(
        &mut self,
        entry: MachineId,
        data: &crate::source_state::data::DataDefinition,
    ) -> Checked<()> {
        use crate::source_state::data::{DataMember, TypeParameterKind};
        let typed = self.typed;
        let unserved = |what| refuse_at(entry, Unserved::Type(what));
        if data.generic_instance.is_some() {
            return Err(crate::publication::identity(
                entry,
                "generic data that is itself an application of generic data",
            ));
        }
        // `retired #N` declares no members (`plans.md`). Opaque data leaves
        // layout to its boundary (`authority.md`) and must have no members.
        if data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque
            && !typed.data_members(data).is_empty()
        {
            return Err(crate::reject(
                entry,
                self.declared_at(data.symbol),
                "opaque data with declared members",
            ));
        }
        crate::read::places::lifetime_binders(
            entry,
            &data.lifetime_parameters,
            self.declared_at(data.symbol),
        )?;
        let parameters = typed.data_type_parameters(data);
        self.check_conformance_bounds(
            entry,
            data.symbol,
            parameters,
            &data.conformance_bounds,
            Unserved::Type,
        )?;
        for parameter in parameters {
            let served = match parameter.kind {
                TypeParameterKind::Type | TypeParameterKind::Implementation => true,
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    parameter.bounds == crate::source_state::data::DataProperties::default()
                        && (crate::source_state::canonical_const_carrier_is_supported(
                            typed,
                            type_reference,
                        ) || (matches!(parameter.kind, TypeParameterKind::Const { .. })
                            && typed
                                .static_record_schema(type_reference, data.symbol)
                                .is_some()))
                }
                _ => false,
            };
            if !served {
                return Err(unserved(
                    "generic data with an unsupported parameter kind or const carrier",
                ));
            }
        }
        let package_parameters = typed
            .data_type_parameters
            .span_or_empty(data.package_parameters);
        if package_parameters.iter().any(|parameter| {
            parameter.kind != TypeParameterKind::Type
                || !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                || typed.symbols.get(parameter.symbol).parent != data.symbol
        }) {
            return Err(crate::publication::identity(
                entry,
                "generic data package witness lost its declaration identity",
            ));
        }
        let outer_lifetime_owner = std::mem::replace(&mut self.lifetime_owner, data.symbol);
        let result = (|| -> Checked<()> {
            if let Some(quotient) = &data.quotient {
                // Check the carrier under the template binders. Each closed
                // application checks its selected relation and all four laws.
                self.template_type(entry, data.symbol, parameters, quotient.carrier, 0)?;
            }
            if let Some(selection) = data.cleanup_selection {
                self.template_cleanup_selection(
                    entry,
                    data.symbol,
                    parameters,
                    &data.conformance_bounds,
                    selection,
                )?;
            }
            for member in typed.data_members(data) {
                let fields = match member {
                    DataMember::Field(field) => {
                        arena::RootRows::from_slice(std::slice::from_ref(field))
                    }
                    DataMember::Variant(variant) => typed.data_payload_fields(variant),
                };
                for field in fields {
                    // Erased indexed-data fields belong to the mathematical
                    // signature (`families`) and may only use header binders or literals.
                    if field.relevance == language_core::BindingRelevance::Erased
                        && self.names_indexed_data(field.type_reference)
                    {
                        self.evidence_field_indices(entry, parameters, field.type_reference)?;
                        continue;
                    }
                    self.template_type(entry, data.symbol, parameters, field.type_reference, 0)?;
                }
            }
            Ok(())
        })();
        self.lifetime_owner = outer_lifetime_owner;
        result
    }

    /// Validates a generic data type's `dropped by` cleanup selection against
    /// its static and lifetime parameters; concrete uses lower cleanup separately.
    fn template_cleanup_selection(
        &mut self,
        entry: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        conformance_bounds: &[crate::source_state::machine::GenericConformanceBound],
        selection: crate::source_state::domain::CleanupSelection,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::trait_definition::AppliedTraitScope;
        use crate::source_state::type_identity::lifetime_parameter_identity;
        let typed = self.typed;
        let at = self.declared_at(declaration);
        let unserved = |what| refuse_at(entry, Unserved::Type(what));
        let table = &typed.expression_table;
        if !table.static_machine_application_is_valid(selection.application) {
            return Err(crate::publication::identity(
                entry,
                "generic data cleanup selection is absent",
            ));
        }
        if !typed
            .type_reference_table
            .contains_type_reference(selection.subject)
        {
            return Err(crate::publication::identity(
                entry,
                "generic data cleanup subject is absent",
            ));
        }
        let row = table.static_machine_application(selection.application);
        let target = self
            .entered_machine(row.registration_operation)
            .ok_or_else(|| {
                crate::publication::identity(
                    entry,
                    "generic data cleanup selection has no machine body",
                )
            })?;
        let target_machine = typed.machine_by_symbol(target).ok_or_else(|| {
            crate::publication::identity(
                entry,
                "generic data cleanup selection has no machine declaration",
            )
        })?;
        for lifetime in table.static_machine_application_lifetimes(selection.application) {
            if lifetime_parameter_identity(typed, declaration, &lifetime.argument).is_none() {
                return Err(crate::reject(
                    entry,
                    at,
                    "generic data cleanup selection names an undeclared lifetime",
                ));
            }
        }
        let target_parameters = typed.machine_callable_parameters(target_machine);
        let arguments = table.static_machine_application_arguments(selection.application);
        if arguments.is_empty() && target_parameters.is_empty() {
            return Ok(());
        }
        if arguments.len() != target_parameters.len() {
            return Err(crate::reject(
                entry,
                at,
                "generic data cleanup selection argument count does not match its machine",
            ));
        }
        for (formal, argument) in target_parameters.iter().zip(arguments) {
            match formal.kind {
                TypeParameterKind::Type => {
                    if argument.type_reference.is_valid() {
                        self.template_type(
                            entry,
                            declaration,
                            parameters,
                            argument.type_reference,
                            0,
                        )?;
                    } else if argument.symbol.is_valid() {
                        let is_own_type = parameters.iter().any(|parameter| {
                            parameter.symbol == argument.symbol
                                && parameter.kind == TypeParameterKind::Type
                        });
                        let is_builtin = typed.symbols.builtin_type_atom(argument.symbol).is_some();
                        if !is_own_type
                            && !is_builtin
                            && self.data_declaration(argument.symbol).is_none()
                        {
                            return Err(crate::reject(
                                entry,
                                at,
                                "generic data cleanup type argument is not a valid type in scope",
                            ));
                        }
                    } else {
                        return Err(crate::publication::identity(
                            entry,
                            "generic data cleanup type argument is missing its type reference",
                        ));
                    }
                }
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
                    let is_own_const = argument.symbol.is_valid()
                        && parameters.iter().any(|parameter| {
                            parameter.symbol == argument.symbol
                                && parameter.kind.is_const_or_value()
                        });
                    if !is_own_const
                        && argument.const_literal.is_none()
                        && argument.closed_boolean().is_none()
                    {
                        if argument.type_reference.is_valid()
                            && typed
                                .static_const_literal_from_type_reference(argument.type_reference)
                                .is_none()
                        {
                            self.template_type(
                                entry,
                                declaration,
                                parameters,
                                argument.type_reference,
                                0,
                            )?;
                        } else if !argument.type_reference.is_valid() {
                            return Err(crate::reject(
                                entry,
                                at,
                                "generic data cleanup const argument is not valid in scope",
                            ));
                        }
                    }
                }
                TypeParameterKind::Implementation => {
                    let Some(required_bound) = target_machine
                        .conformance_bounds
                        .iter()
                        .find(|bound| bound.binder == formal.symbol)
                    else {
                        return Err(crate::publication::identity(
                            entry,
                            "generic data cleanup implementation parameter has no bound",
                        ));
                    };
                    let own_matches = argument.symbol.is_valid()
                        && conformance_bounds.iter().any(|bound| {
                            bound.binder == argument.symbol
                                && bound.trait_symbol == required_bound.trait_symbol
                        });
                    let closed_matches = argument.symbol.is_valid()
                        && typed
                            .conformance_by_symbol(argument.symbol)
                            .and_then(|conformance| {
                                AppliedTraitScope::from_conformance(typed, conformance)
                            })
                            .and_then(|scope| {
                                scope.declaring_scope(typed, required_bound.trait_symbol)
                            })
                            .is_some();
                    if !own_matches && !closed_matches {
                        return Err(crate::reject(
                            entry,
                            at,
                            "generic data cleanup implementation argument does not satisfy bound",
                        ));
                    }
                }
                _ => {
                    return Err(unserved(
                        "generic data cleanup selection with an unsupported parameter kind",
                    ));
                }
            }
        }
        Ok(())
    }

    /// Type-checks a scalar index expression under the declaration's static
    /// parameters (closed uses evaluate it with concrete arguments).
    pub(in crate::read) fn template_scalar_expression_type(
        &mut self,
        machine: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        expression: crate::source_state::expression::ExpressionHandle,
        expected: Option<semantic_vocabulary::ScalarType>,
    ) -> Checked<crate::body::ValueType> {
        use crate::read::clause_terms::ClauseUse;
        use crate::read::contracts::{ClauseScope, ResultTerm};
        use crate::source_state::data::TypeParameterKind;
        use semantic_vocabulary::{ScalarTerm, ValueId};
        let referenced =
            crate::source_state::references::collect_expression_references(self.typed, expression);
        // Only bypass `clause_term` when the expression depends on a non-const
        // generic binder (such as `bits::<T>()`), which `ClauseScope::bound`
        // cannot represent. Ordinary const-parameterized calls stay on
        // `clause_term` so their parameter types and preconditions are checked.
        let references_non_const_binder = parameters.iter().any(|parameter| {
            !matches!(parameter.kind, TypeParameterKind::Const { .. })
                && referenced.symbols.contains(&parameter.symbol)
        });
        if references_non_const_binder
            && let Some(value_type) = self.template_static_call_expression_type(
                machine,
                declaration,
                parameters,
                expression,
                expected,
            )?
        {
            return Ok(value_type);
        }
        let mut bound = Vec::new();
        for parameter in parameters {
            if let TypeParameterKind::Const { type_reference } = parameter.kind
                && referenced.symbols.contains(&parameter.symbol)
            {
                let scalar_type = self.scalar_type(machine, type_reference)?;
                let value = ValueId::new(bound.len() as u64 + 1).ok_or_else(|| {
                    crate::publication::identity(machine, "too many scalar index parameters")
                })?;
                bound.push((parameter.symbol, ScalarTerm::value(value, scalar_type)));
            }
        }
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: declaration,
            result: ResultTerm::Absent("a static index has no result binding"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let (_, value_type) = self
            .clause_term(machine, &scope, expression, ClauseUse::Scalar(expected))?
            .scalar(machine)?;
        Ok(value_type)
    }

    /// Type-checks a static template expression that directly calls (or
    /// combines via scalar arithmetic) a declared machine whose static
    /// arguments stay open until specialization.
    pub(in crate::read) fn template_static_call_expression_type(
        &mut self,
        machine: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        expression: crate::source_state::expression::ExpressionHandle,
        expected: Option<semantic_vocabulary::ScalarType>,
    ) -> Checked<Option<crate::body::ValueType>> {
        use crate::source_state::expression::{BinaryOperator, ExpressionNode};
        let table = &self.typed.expression_table;
        if !expression.is_valid() {
            return Ok(None);
        }
        match table.expression(expression) {
            ExpressionNode::Call(call)
                if !call.receiver.is_valid()
                    && call.layout_query.is_none()
                    && call.target_symbol.is_valid()
                    && self
                        .entered_machine(call.target_symbol)
                        .and_then(|target| self.typed.machine_by_symbol(target))
                        .is_some() =>
            {
                self.template_static_call_type(machine, declaration, parameters, expression, call)
                    .map(Some)
            }
            ExpressionNode::Binary(binary)
                if matches!(
                    binary.operator,
                    BinaryOperator::Add
                        | BinaryOperator::Subtract
                        | BinaryOperator::Multiply
                        | BinaryOperator::Divide
                        | BinaryOperator::Modulo
                ) && (self.contains_template_static_call(binary.left)
                    || self.contains_template_static_call(binary.right)) =>
            {
                let left = self.template_scalar_expression_type(
                    machine,
                    declaration,
                    parameters,
                    binary.left,
                    expected,
                )?;
                let Some(left_scalar) = left.scalar() else {
                    return Err(crate::reject(
                        machine,
                        crate::SourceOrigin::of(table.source_span(binary.left)),
                        "static arithmetic operand must have a scalar carrier",
                    ));
                };
                if left != crate::body::ValueType::plain(left_scalar) {
                    return Err(crate::reject(
                        machine,
                        crate::SourceOrigin::of(table.source_span(binary.left)),
                        "static arithmetic operand must have an unqualified scalar carrier",
                    ));
                }
                let right = self.template_scalar_expression_type(
                    machine,
                    declaration,
                    parameters,
                    binary.right,
                    Some(left_scalar),
                )?;
                if right != crate::body::ValueType::plain(left_scalar) {
                    return Err(crate::reject(
                        machine,
                        crate::SourceOrigin::of(table.source_span(expression)),
                        "static arithmetic operands must share one unqualified scalar carrier",
                    ));
                }
                Ok(Some(crate::body::ValueType::plain(left_scalar)))
            }
            _ => Ok(None),
        }
    }

    fn contains_template_static_call(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        use crate::source_state::expression::ExpressionNode;
        let table = &self.typed.expression_table;
        if !expression.is_valid() {
            return false;
        }
        match table.expression(expression) {
            ExpressionNode::Call(call) => {
                !call.receiver.is_valid()
                    && call.layout_query.is_none()
                    && call.target_symbol.is_valid()
                    && self
                        .entered_machine(call.target_symbol)
                        .and_then(|target| self.typed.machine_by_symbol(target))
                        .is_some()
            }
            ExpressionNode::Binary(binary) => {
                self.contains_template_static_call(binary.left)
                    || self.contains_template_static_call(binary.right)
            }
            ExpressionNode::Unary(unary) => self.contains_template_static_call(unary.operand),
            _ => false,
        }
    }

    fn template_static_call_type(
        &mut self,
        machine: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        expression: crate::source_state::expression::ExpressionHandle,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<crate::body::ValueType> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::trait_definition::AppliedTraitScope;
        use crate::source_state::type_identity::lifetime_parameter_identity;
        let typed = self.typed;
        let table = &typed.expression_table;
        let origin = crate::SourceOrigin::of(table.source_span(expression));
        if call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
            || !call.evidence_arguments.is_empty()
            || call.runtime_call.is_some()
            || call.build_selection.is_valid()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.native_code_layout.is_some()
            || call.exact_coercion_target.is_valid()
            || call.static_machine_parameter.is_valid()
        {
            return Err(crate::reject(
                machine,
                origin,
                "static type expression cannot call a runtime or operational dispatch",
            ));
        }
        let target = self
            .entered_machine(call.target_symbol)
            .ok_or_else(|| crate::publication::identity(machine, "static call has no machine"))?;
        let (callee, entry_state) = self.declaration(machine, target)?;
        let contracts = crate::read::span(
            |span| typed.signature_contracts.span(span),
            callee.contracts,
            machine,
            "contract span",
        )?;
        if contracts.iter().any(|contract| {
            contract.kind == crate::source_state::signature::SignatureContractKind::Requires
        }) {
            return Err(crate::reject(
                machine,
                origin,
                "called machine in a clause has an unproved precondition",
            ));
        }
        if call.authored_machine_application.is_valid() {
            for lifetime in
                table.static_machine_application_lifetimes(call.authored_machine_application)
            {
                if lifetime_parameter_identity(typed, declaration, &lifetime.argument).is_none() {
                    return Err(crate::reject(
                        machine,
                        origin,
                        "static call in type expression names an undeclared lifetime",
                    ));
                }
            }
        }
        let (parameter_owner, target_parameters, static_arguments) =
            if !call.machine_arguments.is_empty() {
                (
                    callee,
                    typed.machine_callable_parameters(callee),
                    call.machine_arguments.as_ref(),
                )
            } else if call.authored_machine_application.is_valid() {
                // Stage 04 can specialize a closed static call inside a generic
                // data declaration (such as `first::<5u64>(select::<11u64>(), K)`),
                // clearing `machine_arguments` and retargeting `target_symbol` to
                // the specialized machine while retaining `authored_machine_application`
                // from the original template. Match authored arguments against the
                // unspecialized template's parameters.
                let mut owner = callee;
                while let Some(instantiation) = typed
                    .machine_instantiation(owner.symbol)
                    .map_err(|reason| crate::publication::identity(machine, reason))?
                {
                    owner = self.declaration(machine, instantiation.template())?.0;
                }
                (
                    owner,
                    typed.machine_callable_parameters(owner),
                    table.static_machine_application_arguments(call.authored_machine_application),
                )
            } else {
                (callee, typed.machine_callable_parameters(callee), &[][..])
            };
        if static_arguments.len() != target_parameters.len() {
            return Err(crate::reject(
                machine,
                origin,
                "static call argument count does not match its machine",
            ));
        }
        let conformance_bounds = typed
            .unique_data_definition_by_symbol(declaration)
            .map(|data| data.conformance_bounds.as_slice())
            .or_else(|| {
                typed
                    .type_aliases()
                    .iter()
                    .find(|alias| alias.symbol == declaration)
                    .map(|alias| alias.conformance_bounds.as_slice())
            })
            .unwrap_or(&[]);
        for (formal, argument) in target_parameters.iter().zip(static_arguments) {
            match formal.kind {
                TypeParameterKind::Type => {
                    if argument.type_reference.is_valid() {
                        self.template_type(
                            machine,
                            declaration,
                            parameters,
                            argument.type_reference,
                            0,
                        )?;
                    } else if argument.symbol.is_valid() {
                        let is_own_type = parameters.iter().any(|parameter| {
                            parameter.symbol == argument.symbol
                                && parameter.kind == TypeParameterKind::Type
                        });
                        let is_builtin = typed.symbols.builtin_type_atom(argument.symbol).is_some();
                        if !is_own_type
                            && !is_builtin
                            && self.data_declaration(argument.symbol).is_none()
                        {
                            return Err(crate::reject(
                                machine,
                                origin,
                                "static call type argument is not a valid type in scope",
                            ));
                        }
                    } else {
                        return Err(crate::publication::identity(
                            machine,
                            "static call type argument is missing its type reference",
                        ));
                    }
                }
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
                    if argument.type_reference.is_valid() {
                        self.template_static_argument(
                            machine,
                            declaration,
                            parameters,
                            &formal.kind,
                            argument.type_reference,
                        )?;
                    } else {
                        let is_own_const = argument.symbol.is_valid()
                            && parameters.iter().any(|parameter| {
                                parameter.symbol == argument.symbol
                                    && parameter.kind.is_const_or_value()
                            });
                        if !is_own_const
                            && argument.const_literal.is_none()
                            && argument.closed_boolean().is_none()
                        {
                            return Err(crate::reject(
                                machine,
                                origin,
                                "static call const argument is not valid in scope",
                            ));
                        }
                    }
                }
                TypeParameterKind::Implementation => {
                    let Some(required_bound) = parameter_owner
                        .conformance_bounds
                        .iter()
                        .find(|bound| bound.binder == formal.symbol)
                    else {
                        return Err(crate::publication::identity(
                            machine,
                            "static call implementation parameter has no bound",
                        ));
                    };
                    let own_matches = argument.symbol.is_valid()
                        && conformance_bounds.iter().any(|bound| {
                            bound.binder == argument.symbol
                                && bound.trait_symbol == required_bound.trait_symbol
                        });
                    let closed_matches = argument.symbol.is_valid()
                        && typed
                            .conformance_by_symbol(argument.symbol)
                            .and_then(|conformance| {
                                AppliedTraitScope::from_conformance(typed, conformance)
                            })
                            .and_then(|scope| {
                                scope.declaring_scope(typed, required_bound.trait_symbol)
                            })
                            .is_some();
                    if !own_matches && !closed_matches {
                        return Err(crate::reject(
                            machine,
                            origin,
                            "static call implementation argument does not satisfy bound",
                        ));
                    }
                }
                _ => {
                    return Err(refuse_at(
                        machine,
                        Unserved::Type("static call with an unsupported parameter kind"),
                    ));
                }
            }
        }
        let value_formals = typed.state_parameters.span_or_empty(entry_state.parameters);
        let value_actuals = table.expression_handles(call.arguments);
        if value_actuals.len() != value_formals.len() {
            return Err(crate::reject(
                machine,
                origin,
                "static call value argument count does not match its machine",
            ));
        }
        for (formal, actual) in value_formals.iter().zip(value_actuals) {
            let expected_formal = self.value_type(machine, formal.type_reference)?;
            let actual_type = self.template_scalar_expression_type(
                machine,
                declaration,
                parameters,
                *actual,
                expected_formal.scalar(),
            )?;
            if actual_type != expected_formal {
                return Err(crate::reject(
                    machine,
                    crate::SourceOrigin::of(table.source_span(*actual)),
                    "static call argument has another scalar carrier or qualification",
                ));
            }
        }
        if !entry_state.return_type.is_valid() {
            return Err(crate::reject(
                machine,
                origin,
                "static call in type expression has no return value",
            ));
        }
        self.value_type(machine, entry_state.return_type)
    }

    fn template_integer_width(
        &mut self,
        entry: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        argument: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::types::TypeReferenceNode;
        use semantic_vocabulary::{IntegerType, ScalarType};
        let typed = self.typed;
        let width_carrier = ScalarType::Integer(IntegerType::width_binder());
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        match typed.type_reference_table.type_reference(argument) {
            TypeReferenceNode::Named { symbol, .. } => {
                if !symbol.is_valid() {
                    return Err(crate::publication::identity(
                        entry,
                        "integer width argument without a symbol",
                    ));
                }
                let Some(parameter) = parameters.iter().find(|param| param.symbol == *symbol)
                else {
                    if matches!(
                        typed.symbols.get(*symbol).kind,
                        symbols::SymbolKind::TypeParameter | symbols::SymbolKind::Const
                    ) {
                        return Err(refuse_at(
                            entry,
                            Unserved::Type("integer width without an owned const u64 binder"),
                        ));
                    }
                    return Err(crate::reject(
                        entry,
                        no_span,
                        "an integer width family requires a `const u64` width parameter",
                    ));
                };
                let TypeParameterKind::Const { type_reference } = parameter.kind else {
                    return Err(crate::reject(
                        entry,
                        no_span,
                        "an integer width family requires a `const u64` width parameter",
                    ));
                };
                if self.scalar_type(entry, type_reference)? != width_carrier {
                    return Err(crate::reject(
                        entry,
                        no_span,
                        "an integer width family requires a `const u64` width parameter",
                    ));
                }
                Ok(())
            }
            TypeReferenceNode::ConstExpression(expression) => {
                let actual = self.template_scalar_expression_type(
                    entry,
                    declaration,
                    parameters,
                    *expression,
                    Some(width_carrier),
                )?;
                if actual != crate::body::ValueType::plain(width_carrier) {
                    return Err(crate::reject(
                        entry,
                        crate::SourceOrigin::of(typed.expression_table.source_span(*expression)),
                        "an integer width requires a value of type u64",
                    ));
                }
                if let Some(literal) = typed.static_const_literal_from_type_reference(argument)
                    && !literal.value_u64().is_some_and(|bits| bits > 0)
                {
                    return Err(crate::reject(
                        entry,
                        crate::SourceOrigin::of(typed.expression_table.source_span(*expression)),
                        "an integer width must be a positive u64",
                    ));
                }
                if let Some(next) = self.open_equation_inputs {
                    let identity = typed.normalized_type_identity_text(argument);
                    if !self
                        .open_widths
                        .iter()
                        .any(|width| width.identity == identity)
                    {
                        let value = semantic_vocabulary::ValueId::new(next).ok_or_else(|| {
                            crate::publication::identity(
                                entry,
                                "integer width input identity overflow",
                            )
                        })?;
                        self.open_widths.push(crate::read::OpenExtent {
                            identity,
                            owner: entry,
                            value,
                        });
                        self.open_equation_inputs = Some(next + 1);
                    }
                }
                Ok(())
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::Unit => Err(crate::reject(
                entry,
                no_span,
                "an integer width family requires a `const u64` width argument",
            )),
        }
    }

    /// Validates an open type expression under the owning declaration's binders.
    pub(in crate::read) fn template_type(
        &mut self,
        entry: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        reference: crate::source_state::types::TypeReferenceHandle,
        depth: usize,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::types::{FixedArrayLength, TypeReferenceNode};
        let typed = self.typed;
        let unserved = || {
            refuse_at(
                entry,
                Unserved::Type("type that cannot be formed under its declared generic binders"),
            )
        };
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        // Guard against cyclic or deeply nested type graphs.
        if depth > 64 {
            return Err(crate::reject(
                entry,
                no_span,
                "generic type reference exceeds maximum nesting depth",
            ));
        }
        if !typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err(crate::publication::identity(
                entry,
                "stale type reference in generic template",
            ));
        }
        // Type binders name types; `const` binders can size fixed arrays,
        // while runtime value binders only index type applications (`generics.md`).
        let own = |symbol: SymbolHandle, accepts: fn(&TypeParameterKind) -> bool| {
            parameters
                .iter()
                .any(|parameter| parameter.symbol == symbol && accepts(&parameter.kind))
        };
        let own_package_witness = |symbol: SymbolHandle| {
            typed
                .unique_data_definition_by_symbol(declaration)
                .is_some_and(|data| {
                    typed
                        .data_type_parameters
                        .span_or_empty(data.package_parameters)
                        .iter()
                        .any(|parameter| {
                            parameter.symbol == symbol && parameter.kind == TypeParameterKind::Type
                        })
                })
        };
        let type_binder: fn(&TypeParameterKind) -> bool = |kind| *kind == TypeParameterKind::Type;
        let const_binder: fn(&TypeParameterKind) -> bool =
            |kind| matches!(kind, TypeParameterKind::Const { .. });
        match typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
                use symbols::BuiltinTypeAtom as Atom;
                match typed.symbols.builtin_type_atom(*symbol) {
                    Some(
                        Atom::Bool
                        | Atom::Integer(_)
                        | Atom::UnboundedInteger(_)
                        | Atom::Address
                        | Atom::F32
                        | Atom::F64
                        | Atom::AtomicBool
                        | Atom::AtomicI8
                        | Atom::AtomicI16
                        | Atom::AtomicI32
                        | Atom::AtomicI64
                        | Atom::AtomicU8
                        | Atom::AtomicU16
                        | Atom::AtomicU32
                        | Atom::AtomicU64,
                    ) => Ok(()),
                    Some(Atom::Slice) => Err(crate::reject(
                        entry,
                        no_span,
                        "slice type requires an element type",
                    )),
                    Some(Atom::Atomic) => Err(crate::reject(
                        entry,
                        no_span,
                        "`Atomic` names its resident value type, as in `Atomic<u32>`",
                    )),
                    Some(Atom::SyscallResult | Atom::Terminal | Atom::UInt | Atom::Int) => {
                        Err(crate::publication::identity(
                            entry,
                            "non-value or unresolved builtin atom in generic template type",
                        ))
                    }
                    None if own(*symbol, type_binder) || own_package_witness(*symbol) => Ok(()),
                    None if self.data_declaration(*symbol).is_some() => {
                        self.record_at(entry, reference).map(|_| ())
                    }
                    None if matches!(
                        typed.symbols.get(*symbol).kind,
                        symbols::SymbolKind::TypeParameter | symbols::SymbolKind::TypeAlias
                    ) =>
                    {
                        Err(unserved())
                    }
                    None => Err(crate::reject(
                        entry,
                        no_span,
                        "type name in generic declaration does not refer to a declared value type",
                    )),
                }
            }
            TypeReferenceNode::Reference { referee, .. } => {
                crate::read::places::reference_lifetime_declared(
                    typed,
                    entry,
                    reference,
                    declaration,
                )?;
                self.template_type(entry, declaration, parameters, *referee, depth + 1)
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                match length {
                    _ if typed.closed_fixed_array_length(reference).is_some() => {}
                    FixedArrayLength::ConstParameter { symbol, .. }
                        if own(*symbol, const_binder) => {}
                    FixedArrayLength::ConstParameter { symbol, .. }
                        if symbol.is_valid()
                            && parameters
                                .iter()
                                .any(|parameter| parameter.symbol == *symbol) =>
                    {
                        return Err(crate::reject(
                            entry,
                            no_span,
                            "fixed array length requires a `const u64` parameter",
                        ));
                    }
                    FixedArrayLength::Expression(argument) => {
                        self.template_array_extent(
                            entry,
                            declaration,
                            parameters,
                            reference,
                            *argument,
                        )?;
                    }
                    _ => return Err(unserved()),
                }
                self.template_type(entry, declaration, parameters, *element_type, depth + 1)
            }
            TypeReferenceNode::Constrained { .. } => {
                // Qualified fields over rigid binders belong to the generic
                // check form rather than the closed product module.
                if !self.is_generic_check_form() && !self.reading_schema {
                    if !self.generic_templates.contains(&declaration) {
                        self.generic_templates.push(declaration);
                    }
                    return Ok(());
                }
                self.value_type(entry, reference).map(|_| ())
            }
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                lifetime_arguments,
                ..
            } => {
                // Closed applications resolve like ordinary records.
                if typed.closed_data_definition(reference).is_some() {
                    return self.record_at(entry, reference).map(|_| ());
                }
                if !base_symbol.is_valid() {
                    return Err(crate::publication::identity(
                        entry,
                        "generic type in template has an invalid base symbol",
                    ));
                }
                if typed.symbols.builtin_type_atom(*base_symbol)
                    == Some(symbols::BuiltinTypeAtom::Atomic)
                {
                    if !lifetime_arguments.is_empty() {
                        return Err(crate::reject(
                            entry,
                            no_span,
                            "`Atomic` takes exactly one resident value type",
                        ));
                    }
                    let [argument] = typed
                        .type_reference_table
                        .type_reference_handles(*arguments)
                    else {
                        return Err(crate::reject(
                            entry,
                            no_span,
                            "`Atomic` takes exactly one resident value type",
                        ));
                    };
                    if let TypeReferenceNode::Named { symbol, .. } =
                        typed.type_reference_table.type_reference(*argument)
                        && symbol.is_valid()
                        && own(*symbol, type_binder)
                    {
                        return Ok(());
                    }
                    return self.template_type(
                        entry,
                        declaration,
                        parameters,
                        *argument,
                        depth + 1,
                    );
                }
                if typed.symbols.integer_family(*base_symbol).is_some() {
                    if !lifetime_arguments.is_empty() {
                        return Err(crate::reject(
                            entry,
                            no_span,
                            "an integer width family takes one `const u64` width argument, not \
                             lifetime arguments",
                        ));
                    }
                    let [argument] = typed
                        .type_reference_table
                        .type_reference_handles(*arguments)
                    else {
                        return Err(crate::reject(
                            entry,
                            no_span,
                            "an integer width family requires exactly one `const u64` width argument",
                        ));
                    };
                    return self.template_integer_width(entry, declaration, parameters, *argument);
                }
                // Open applications are validated here and resolved at concrete uses.
                let Some(applied) = typed.unique_data_definition_by_symbol(*base_symbol) else {
                    if typed.symbols.get(*base_symbol).kind == symbols::SymbolKind::TypeAlias {
                        return Err(unserved());
                    }
                    return Err(crate::reject(
                        entry,
                        no_span,
                        "generic type in declaration does not refer to a declared data type",
                    ));
                };
                if !lifetime_arguments.is_empty() || !applied.lifetime_parameters.is_empty() {
                    use crate::read::places::RetainedLifetime;
                    use crate::source_state::type_identity::{
                        lifetime_parameter_identity, lifetime_parameter_name,
                    };
                    let table = &typed.type_reference_table;
                    let retained: Vec<RetainedLifetime<'_>> = table
                        .operand_lifetimes(reference)
                        .iter()
                        .map(|region| {
                            if region.declaration.is_valid() {
                                RetainedLifetime::Resolved(
                                    lifetime_parameter_name(typed, *region)
                                        .map(|name| name.as_str()),
                                )
                            } else {
                                RetainedLifetime::Open
                            }
                        })
                        .collect();
                    let owner = match table.operand_lifetime_owner(reference) {
                        retained if retained.is_valid() => retained,
                        _ => declaration,
                    };
                    crate::read::places::lifetime_application(
                        entry,
                        applied.lifetime_parameters.len(),
                        lifetime_arguments,
                        &retained,
                        |tag| {
                            owner.is_valid()
                                && lifetime_parameter_identity(typed, owner, tag).is_some()
                        },
                    )?;
                }
                let formals = typed.data_type_parameters(applied);
                let arguments = typed
                    .type_reference_table
                    .type_reference_handles(*arguments);
                if formals.len() != arguments.len() {
                    return Err(crate::reject(
                        entry,
                        no_span,
                        "generic type argument count does not match its declaration",
                    ));
                }
                for (formal, argument) in formals.iter().zip(arguments) {
                    match formal.kind {
                        TypeParameterKind::Type => {
                            self.template_type(
                                entry,
                                declaration,
                                parameters,
                                *argument,
                                depth + 1,
                            )?;
                        }
                        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
                            self.template_static_argument(
                                entry,
                                declaration,
                                parameters,
                                &formal.kind,
                                *argument,
                            )?;
                        }
                        TypeParameterKind::Implementation => {
                            let Some(required_bound) = applied
                                .conformance_bounds
                                .iter()
                                .find(|bound| bound.binder == formal.symbol)
                            else {
                                return Err(crate::publication::identity(
                                    entry,
                                    "generic data implementation parameter has no bound",
                                ));
                            };
                            let TypeReferenceNode::Named { symbol, .. } =
                                typed.type_reference_table.type_reference(*argument)
                            else {
                                return Err(crate::reject(
                                    entry,
                                    no_span,
                                    "implementation argument must name a conformance or \
                                     implementation parameter",
                                ));
                            };
                            let own_matches = symbol.is_valid()
                                && parameters.iter().any(|parameter| {
                                    parameter.symbol == *symbol
                                        && parameter.kind == TypeParameterKind::Implementation
                                })
                                && typed
                                    .unique_data_definition_by_symbol(declaration)
                                    .map(|data| data.conformance_bounds.as_slice())
                                    .or_else(|| {
                                        typed
                                            .type_aliases()
                                            .iter()
                                            .find(|alias| alias.symbol == declaration)
                                            .map(|alias| alias.conformance_bounds.as_slice())
                                    })
                                    .is_some_and(|bounds| {
                                        bounds.iter().any(|bound| {
                                            bound.binder == *symbol
                                                && bound.trait_symbol == required_bound.trait_symbol
                                        })
                                    });
                            let closed_matches = symbol.is_valid()
                                && typed
                                    .conformance_by_symbol(*symbol)
                                    .and_then(|conformance| {
                                        crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                                            typed,
                                            conformance,
                                        )
                                    })
                                    .and_then(|scope| {
                                        scope.declaring_scope(typed, required_bound.trait_symbol)
                                    })
                                    .is_some();
                            if !own_matches && !closed_matches {
                                return Err(crate::reject(
                                    entry,
                                    no_span,
                                    "implementation argument does not satisfy bound",
                                ));
                            }
                        }
                        _ => return Err(unserved()),
                    }
                }
                Ok(())
            }
            TypeReferenceNode::Slice { element_type } => {
                self.template_type(entry, declaration, parameters, *element_type, depth + 1)
            }
            TypeReferenceNode::Callable { contract } => {
                if !typed.runtime_callable_contracts.is_valid(*contract) {
                    return Err(crate::publication::identity(
                        entry,
                        "stale runtime callable contract in generic template",
                    ));
                }
                let signature = &typed.runtime_callable_contract(*contract).signature;
                self.require_closed_callable(entry, signature, "runtime callable")?;
                self.callable_alias_declaration(entry, *contract)
            }
            TypeReferenceNode::Named { .. } => Err(crate::publication::identity(
                entry,
                "named type in generic template has an invalid symbol handle",
            )),
            TypeReferenceNode::ConstExpression(_) => Err(crate::reject(
                entry,
                no_span,
                "const expression cannot be used as a value type",
            )),
            TypeReferenceNode::Unit => Err(crate::reject(
                entry,
                no_span,
                "unit cannot be used as a value type",
            )),
        }
    }

    /// Validates a `const` or value argument under `declaration`'s binders:
    /// literals, matching binders, or scalar expressions of the formal's type.
    pub(in crate::read) fn template_static_argument(
        &mut self,
        entry: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        formal: &crate::source_state::data::TypeParameterKind,
        argument: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::types::TypeReferenceNode;
        let typed = self.typed;
        let unserved = || {
            refuse_at(
                entry,
                Unserved::Type("type that cannot be formed under its declared generic binders"),
            )
        };
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let (TypeParameterKind::Const { type_reference }
        | TypeParameterKind::Value { type_reference }) = *formal
        else {
            return Err(crate::publication::identity(
                entry,
                "template static argument checked against a non-const parameter",
            ));
        };
        let accepts = |kind: &TypeParameterKind| match formal {
            TypeParameterKind::Const { .. } => matches!(kind, TypeParameterKind::Const { .. }),
            _ => kind.is_const_or_value(),
        };
        let named_constant = matches!(
            typed.type_reference_table.type_reference(argument),
            TypeReferenceNode::Named { symbol, .. }
                if symbol.is_valid()
                    && parameters
                        .iter()
                        .any(|parameter| parameter.symbol == *symbol && accepts(&parameter.kind))
        );
        if named_constant
            || typed
                .static_const_literal_from_type_reference(argument)
                .is_some()
        {
            return Ok(());
        }
        let expression = match typed.type_reference_table.type_reference(argument) {
            TypeReferenceNode::ConstExpression(expression) => expression,
            TypeReferenceNode::Named { symbol, .. } => {
                if !symbol.is_valid() {
                    return Err(crate::publication::identity(
                        entry,
                        "static argument has an invalid symbol handle",
                    ));
                }
                if let Some(parameter) = parameters.iter().find(|param| param.symbol == *symbol) {
                    if matches!(parameter.kind, TypeParameterKind::Value { .. }) {
                        return Err(crate::reject(
                            entry,
                            no_span,
                            "a `const` parameter requires a compile-time constant argument, not a \
                             runtime value parameter",
                        ));
                    }
                    return Err(crate::reject(
                        entry,
                        no_span,
                        "static argument must be a constant value, not a type or implementation \
                         parameter",
                    ));
                }
                if matches!(
                    typed.symbols.get(*symbol).kind,
                    symbols::SymbolKind::TypeParameter | symbols::SymbolKind::Const
                ) {
                    return Err(unserved());
                }
                return Err(crate::reject(
                    entry,
                    no_span,
                    "static argument does not name a constant value",
                ));
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::Unit => {
                return Err(crate::reject(
                    entry,
                    no_span,
                    "static argument must be a constant expression",
                ));
            }
        };
        let expected = self.value_type(entry, type_reference)?;
        let crate::body::ValueType::Scalar(carrier, _) = expected else {
            return Err(unserved());
        };
        let actual = self.template_scalar_expression_type(
            entry,
            declaration,
            parameters,
            *expression,
            Some(carrier),
        )?;
        if expected != actual {
            return Err(crate::reject(
                entry,
                crate::SourceOrigin::of(typed.expression_table.source_span(*expression)),
                "the computed type argument has another scalar carrier or qualification",
            ));
        }
        Ok(())
    }

    /// Builds the check-only module for a generic data type's `requires`
    /// predicate under its rigid type and value parameters.
    pub(crate) fn generic_data(
        &mut self,
        declared: &crate::source_state::data::DataDefinition,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        let diagnostic = MachineId::new(1).expect("1 is nonzero");
        let parameters = self.typed.data_type_parameters(declared);
        // Bind each `const` or value parameter as an abstract input so the
        // predicate holds for all values (concrete uses re-read with arguments).
        let mut inputs = Vec::new();
        for parameter in parameters {
            match parameter.kind {
                TypeParameterKind::Type | TypeParameterKind::Implementation => {}
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    let value = semantic_vocabulary::ValueId::new(inputs.len() as u64 + 1)
                        .ok_or_else(|| {
                            crate::publication::identity(
                                diagnostic,
                                "value binder identity overflow",
                            )
                        })?;
                    inputs.push(crate::read::ConstBinding {
                        symbol: parameter.symbol,
                        owner: diagnostic,
                        value,
                        scalar_type: self.scalar_type(diagnostic, type_reference)?,
                    });
                }
                _ => {
                    return Err(refuse_at(
                        diagnostic,
                        Unserved::Type(
                            "generic data invariant with a machine or proposition binder",
                        ),
                    ));
                }
            }
        }
        inputs.sort_unstable_by_key(|binding| {
            (binding.symbol.arena_index(), binding.symbol.generation())
        });
        self.open_equation_inputs = Some(inputs.len() as u64 + 1);
        self.const_scope = inputs;
        self.scope = crate::read::type_parameters::rigid_type_scope(parameters);
        self.generic_binders
            .extend(parameters.iter().map(|parameter| parameter.symbol));
        let mut source = (*self.source_scope).clone();
        source
            .rigid_parameters
            .extend(parameters.iter().map(|parameter| parameter.symbol));
        self.source_scope = std::sync::Arc::new(source);
        self.admitted_declarations.include(declared.symbol);
        self.subject_data_template(diagnostic, declared)
            .map_err(|refusal| {
                self.read_failure_at(refusal, declared.symbol, "the generic data declaration")
            })?;
        if !declared.requires_facts.is_empty() {
            let outer_lifetime_owner = std::mem::replace(&mut self.lifetime_owner, declared.symbol);
            let checked = self.record_at(diagnostic, declared.predicate_subject_type);
            self.lifetime_owner = outer_lifetime_owner;
            checked.map_err(|refusal| {
                self.read_failure_at(refusal, declared.symbol, "the generic data declaration")
            })?;
        }
        Ok(())
    }

    /// Validates a generic type alias's expansion in its own binder scope.
    pub(crate) fn generic_type_alias(
        &mut self,
        alias: &crate::source_state::type_aliases::TypeAliasDefinition,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        let diagnostic = MachineId::new(1).expect("1 is nonzero");
        let typed = self.typed;
        let parameters = typed
            .data_type_parameters
            .span(alias.type_parameters)
            .ok_or_else(|| {
                crate::publication::identity(diagnostic, "stale type alias parameters")
            })?;
        for parameter in parameters {
            if !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                || typed.symbols.get(parameter.symbol).parent != alias.symbol
            {
                return Err(crate::publication::identity(
                    diagnostic,
                    "type alias parameter lost its declaration identity",
                ));
            }
            let supported = match parameter.kind {
                TypeParameterKind::Type | TypeParameterKind::Implementation => true,
                TypeParameterKind::Const { type_reference } => {
                    parameter.bounds == crate::source_state::data::DataProperties::default()
                        && (crate::source_state::canonical_const_carrier_is_supported(
                            typed,
                            type_reference,
                        ) || typed
                            .static_record_schema(type_reference, alias.symbol)
                            .is_some())
                }
                _ => false,
            };
            if !supported {
                return Err(refuse_at(
                    diagnostic,
                    Unserved::Declaration("type alias with unsupported binders"),
                ));
            }
        }
        self.check_conformance_bounds(
            diagnostic,
            alias.symbol,
            parameters,
            &alias.conformance_bounds,
            Unserved::Declaration,
        )?;
        crate::read::places::lifetime_binders(
            diagnostic,
            &alias.lifetime_parameters,
            self.declared_at(alias.symbol),
        )?;
        self.lifetime_owner = alias.symbol;
        self.scope = crate::read::type_parameters::rigid_type_scope(parameters);
        // Each `const` binder is an abstract input, as for generic data, so
        // an expansion sized by it (`machine(value: @[u8; Count])`) reads
        // for every value; a callable expansion takes them as its inputs.
        let callable_expansion = self.typed.contains_type_reference(alias.expansion)
            && matches!(
                self.typed
                    .type_reference_table
                    .type_reference(alias.expansion),
                crate::source_state::types::TypeReferenceNode::Callable { .. }
            );
        let mut inputs = Vec::new();
        for parameter in parameters.iter().filter(|_| callable_expansion) {
            if let TypeParameterKind::Const { type_reference } = parameter.kind
                && crate::source_state::canonical_const_carrier_is_supported(typed, type_reference)
            {
                let value = semantic_vocabulary::ValueId::new(inputs.len() as u64 + 1).ok_or_else(
                    || crate::publication::identity(diagnostic, "value binder identity overflow"),
                )?;
                inputs.push(crate::read::ConstBinding {
                    symbol: parameter.symbol,
                    owner: diagnostic,
                    value,
                    scalar_type: self.scalar_type(diagnostic, type_reference)?,
                });
            }
        }
        if !inputs.is_empty() {
            inputs.sort_unstable_by_key(|binding| {
                (binding.symbol.arena_index(), binding.symbol.generation())
            });
            self.const_scope = inputs;
            self.signature_view_owner = Some(alias.symbol);
        }
        self.generic_binders
            .extend(parameters.iter().map(|parameter| parameter.symbol));
        std::sync::Arc::make_mut(&mut self.source_scope)
            .rigid_parameters
            .extend(parameters.iter().map(|parameter| parameter.symbol));
        self.reading_schema = true;
        self.served(diagnostic, alias.symbol)?;
        self.alias_expansion(diagnostic, alias)
    }

    fn alias_expansion(
        &mut self,
        site: MachineId,
        alias: &crate::source_state::type_aliases::TypeAliasDefinition,
    ) -> Checked<()> {
        use crate::source_state::types::TypeReferenceNode;
        if !self.typed.contains_type_reference(alias.expansion) {
            return Err(crate::publication::identity(site, "stale alias expansion"));
        }
        match self
            .typed
            .type_reference_table
            .type_reference(alias.expansion)
        {
            TypeReferenceNode::Callable { contract } => {
                // Open callable aliases use `callable_alias_declaration` so
                // they do not require a closed effect ceiling.
                self.callable_alias_declaration(site, *contract)
            }
            _ if !alias.type_parameters.is_empty() => {
                let parameters = self
                    .typed
                    .data_type_parameters
                    .span_or_empty(alias.type_parameters);
                self.template_type(site, alias.symbol, parameters, alias.expansion, 0)
            }
            _ => self.value_type(site, alias.expansion).map(|_| ()),
        }
        .map_err(|failure| self.read_failure_at(failure, alias.symbol, "the alias expansion"))?;
        self.admitted_declarations.include(alias.symbol);
        Ok(())
    }

    /// Validates a generic trait schema and its requirement contracts in its
    /// own binder scope.
    pub(crate) fn generic_trait(
        &mut self,
        declared: &crate::source_state::trait_definition::TraitDefinition,
    ) -> Checked<()> {
        let diagnostic = MachineId::new(1).expect("1 is nonzero");
        self.generic_binders.extend(
            self.typed
                .trait_type_parameters(declared)
                .iter()
                .map(|parameter| parameter.symbol),
        );
        self.read_trait_schema(diagnostic, declared)?;
        // Register method type parameters from the schema's requirements so
        // this generic check form can validate them.
        for schema in &self.static_contracts.schemas {
            for requirement in &schema.requirements {
                let (_, signature) = self
                    .typed
                    .trait_machine_signature(requirement.declaration)
                    .ok_or_else(|| {
                        crate::publication::identity(
                            diagnostic,
                            "generic schema lost its exact requirement declaration",
                        )
                    })?;
                self.generic_binders.extend(
                    self.typed
                        .state_signature_type_parameters(signature)
                        .iter()
                        .map(|parameter| parameter.symbol),
                );
            }
        }
        Ok(())
    }
}

/// Validates that a trait header stays within supported features, returning the
/// first unsupported part if not:
/// - unbounded type parameters (held rigid in generic check forms);
/// - implementation parameters with one closed trait bound;
/// - parent edges checked by `served_parent`.
///
/// Refuses boundary lifetimes and unsupported binder kinds.
pub(in crate::read) fn served_trait_header(
    typed: &crate::source_state::TypedTrees,
    declared: &crate::source_state::trait_definition::TraitDefinition,
) -> Result<(), &'static str> {
    served_trait_parameters(typed, declared)?;
    if let Some(base) = &declared.refines {
        // The base application's arguments are checked with the other
        // parents below: `parent_scopes` includes the refined base.
        if !base.symbol.is_valid() {
            return Err("trait refinement lost its base trait");
        }
        let Some(base_trait) = typed.trait_definition_by_symbol(base.symbol) else {
            return Err("trait refinement lost its base trait");
        };
        served_trait_header(typed, base_trait)?;
    }
    let parents =
        crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(declared)
            .parent_scopes(typed)?;
    for parent in &parents {
        served_parent(typed, declared, parent)?;
    }
    Ok(())
}

/// Validates a trait's lifetime, type, const, and implementation parameters.
fn served_trait_parameters(
    typed: &crate::source_state::TypedTrees,
    declared: &crate::source_state::trait_definition::TraitDefinition,
) -> Result<(), &'static str> {
    use crate::source_state::data::TypeParameterKind;
    let parameters = typed.trait_type_parameters(declared);
    if !declared.lifetime_parameters.is_empty() {
        if declared.is_boundary {
            return Err("trait with lifetime parameters");
        }
        for (index, lifetime) in declared.lifetime_parameters.iter().enumerate() {
            if lifetime.as_str().is_empty()
                || declared.lifetime_parameters[..index]
                    .iter()
                    .any(|earlier| earlier.as_str() == lifetime.as_str())
            {
                return Err("trait has an invalid or duplicate lifetime parameter");
            }
        }
    }
    if parameters.len() != declared.type_parameters.len() {
        return Err("trait lost its parameter telescope");
    }
    let mut implementations = 0;
    for parameter in parameters {
        if parameter.bounds != crate::source_state::data::DataProperties::default() {
            return Err("trait with a bounded type parameter");
        }
        match parameter.kind {
            TypeParameterKind::Type
            | TypeParameterKind::Machine {
                contract:
                    crate::source_state::data::MachineParameterContract::RequirementIdentity
                    | crate::source_state::data::MachineParameterContract::Structural(_),
            } => {}
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }
                if crate::source_state::canonical_const_carrier_is_supported(typed, type_reference)
                    || crate::read::typing::type_parameters::is_reflection_callable_info_carrier(
                        typed,
                        type_reference,
                    ) || {
                    use crate::source_state::types::TypeReferenceNode;
                    let base = typed
                        .type_reference_table
                        .unconstrained_type_reference(type_reference);
                    let is_trait_or_callable_alias = |symbol: SymbolHandle| {
                        typed.trait_definition_by_symbol(symbol).is_some()
                            || typed.type_aliases().iter().any(|alias| {
                                alias.symbol == symbol
                                    && matches!(
                                        typed.type_reference_table.type_reference(
                                            typed
                                                .type_reference_table
                                                .unconstrained_type_reference(alias.expansion)
                                        ),
                                        TypeReferenceNode::Callable { .. }
                                    )
                            })
                    };
                    match typed.type_reference_table.type_reference(base) {
                        TypeReferenceNode::Callable { .. } => true,
                        TypeReferenceNode::Named { symbol, .. } => {
                            is_trait_or_callable_alias(*symbol)
                        }
                        TypeReferenceNode::Generic { base_symbol, .. } => {
                            is_trait_or_callable_alias(*base_symbol)
                        }
                        _ => false,
                    }
                } => {}
            TypeParameterKind::Proposition { .. } => {}
            TypeParameterKind::Implementation => {
                implementations += 1;
                let mut bounds = declared
                    .conformance_bounds
                    .iter()
                    .filter(|bound| bound.binder == parameter.symbol);
                let (Some(bound), None) = (bounds.next(), bounds.next()) else {
                    return Err("implementation parameter without one exact bound");
                };
                let Some(bounding) = typed.trait_definition_by_symbol(bound.trait_symbol) else {
                    return Err("implementation parameter bounded by no trait");
                };
                // An applied bound, such as `const Model:
                // RepresentationModel<Value, Frame>`, reads each of its
                // requirements at the trait's own parameters.
                if !bound.arguments.is_empty() || !bound.lifetime_arguments.is_empty() {
                    let applied =
                        crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(
                            declared,
                        )
                        .bound_scope(typed, parameter.symbol)
                        .ok_or("implementation parameter lost its applied bound")?;
                    served_trait_header(typed, bounding)?;
                    served_trait_parameters(typed, bounding)?;
                    for nested in typed.trait_type_parameters(bounding) {
                        if nested.kind != TypeParameterKind::Implementation {
                            continue;
                        }
                        // A nested implementation argument is either a closed
                        // operation record or one of this trait's own
                        // implementation binders, forwarded unchanged.
                        let argument = applied.parameter_argument(typed, nested.symbol);
                        let forwarded = typed
                            .type_reference_table
                            .contains_type_reference(argument)
                            && matches!(
                                typed.type_reference_table.type_reference(argument),
                                crate::source_state::types::TypeReferenceNode::Named { symbol, .. }
                                    if typed.trait_type_parameters(declared).iter().any(|own| {
                                        own.symbol == *symbol
                                            && own.kind == TypeParameterKind::Implementation
                                    })
                            );
                        if !forwarded {
                            applied.named_implementation_argument(typed, nested.symbol)?;
                        }
                    }
                }
            }
            _ => return Err("trait with an unsupported static parameter"),
        }
    }
    if declared.conformance_bounds.len() != implementations {
        return Err("trait with a conformance bound on no implementation parameter");
    }
    Ok(())
}

/// Checks that every requirement conformance bound targets one implementation
/// parameter with a plain trait, and for closed applications, that a matching
/// closed conformance supplies it.
pub(in crate::read) fn served_requirement_conformance_bounds(
    typed: &crate::source_state::TypedTrees,
    signature: &crate::source_state::signature::StateSignature,
) -> bool {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::static_applications::StaticMachineBindingValue;
    use crate::source_state::trait_definition::AppliedTraitScope;

    if let Some(closed) = typed.closed_requirement_application(signature.symbol) {
        let Some((_, template)) = typed
            .trait_machine_signature(closed.template)
            .filter(|(owner, _)| owner.symbol == closed.declaring_trait)
        else {
            return false;
        };
        if !served_requirement_conformance_bounds(typed, template) {
            return false;
        }
        let bindings = typed
            .expression_table
            .static_machine_application_bindings(closed.application);
        return template.conformance_bounds.iter().all(|bound| {
            let mut matching = bindings
                .iter()
                .filter(|binding| binding.parameter == bound.binder);
            let (Some(binding), None) = (matching.next(), matching.next()) else {
                return false;
            };
            let StaticMachineBindingValue::Conformance(actual) = &binding.value else {
                return false;
            };
            if actual.application.is_some() || actual.authored_machine_application.is_valid() {
                return false;
            }
            let Some(conformance) = typed.conformance_by_symbol(actual.symbol) else {
                return false;
            };
            if !conformance.type_parameters.is_empty()
                || !conformance.lifetime_parameters.is_empty()
            {
                return false;
            }
            AppliedTraitScope::from_conformance(typed, conformance)
                .and_then(|scope| scope.declaring_scope(typed, bound.trait_symbol))
                .is_some()
        });
    }
    let mut implementations = 0usize;
    for parameter in typed.state_signature_type_parameters(signature) {
        if parameter.kind != TypeParameterKind::Implementation {
            continue;
        }
        implementations += 1;
        let mut bounds = signature
            .conformance_bounds
            .iter()
            .filter(|bound| bound.binder == parameter.symbol);
        let (Some(bound), None) = (bounds.next(), bounds.next()) else {
            return false;
        };
        if !bound.arguments.is_empty()
            || !bound.lifetime_arguments.is_empty()
            || typed
                .trait_definition_by_symbol(bound.trait_symbol)
                .is_none()
        {
            return false;
        }
    }
    signature.conformance_bounds.len() == implementations
}

/// Validates one parent edge (`: Parent`) on a trait header (`conformances.md`,
/// `calling_plans.md`):
/// - only boundary traits may inherit a boundary parent;
/// - every implementation argument names a conformance matching its bound;
/// - inherited signatures resolve under the parent's supplied arguments.
fn served_parent(
    typed: &crate::source_state::TypedTrees,
    child: &crate::source_state::trait_definition::TraitDefinition,
    parent: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
) -> Result<(), &'static str> {
    use crate::source_state::data::TypeParameterKind;
    let declaration = parent.declaration;
    if declaration.is_boundary && !child.is_boundary {
        return Err("ordinary trait inheriting a boundary parent");
    }
    served_trait_parameters(typed, declaration)?;
    let parameters = typed.trait_type_parameters(declaration);
    if !declaration.is_boundary && !parameters.is_empty() {
        for required in typed.trait_machine_signatures(declaration) {
            typed
                .requirement_definition_types(parent, required)
                .ok_or("inherited requirement lost its applied parameter or result type")?;
        }
    }
    for parameter in parameters {
        if parameter.kind == TypeParameterKind::Implementation {
            parent.named_implementation_argument(typed, parameter.symbol)?;
        }
    }
    Ok(())
}

/// True for empty marker data types (no members, parameters, `requires`, or
/// cleanup). Nothing needs checking on the declaration itself; uses resolve it
/// as an empty record.
fn names_only(data: &crate::source_state::data::DataDefinition) -> bool {
    data.members.is_empty()
        && data.supply_mode == language_core::DataSupplyMode::CheckedShape
        && data.lifetime_parameters.is_empty()
        && data.type_parameters.is_empty()
        && data.generic_instance.is_none()
        && data.conformance_bounds.is_empty()
        && data.cleanup_selection.is_none()
        && data.quotient.is_none()
        && data.requires_facts.is_empty()
        && data.retired_identities.is_empty()
}

/// True if a domain declaration has no alias, cleanup, or operators and only
/// direct type/const parameters, so all its predicates, policies, and routes
/// are checked at use sites (`declared_domain`, `casts::issue`, `authority::authorized`).
fn judged_where_used(
    typed: &crate::source_state::TypedTrees,
    domain: &crate::source_state::domain::DomainDefinition,
) -> bool {
    domain.alias.is_none()
        && domain.cleanup_selection.is_none()
        && domain.operators.is_empty()
        && crate::source_state::domain::has_direct_index_telescope(typed, domain)
        && typed
            .domain_type_parameters(domain)
            .iter()
            .all(|parameter| {
                matches!(
                    parameter.kind,
                    crate::source_state::data::TypeParameterKind::Type
                        | crate::source_state::data::TypeParameterKind::Const { .. }
                )
            })
}

/// Checks that every implementation parameter on a generic data type or alias
/// has one plain trait bound, with no stray conformance bounds.
impl Program<'_> {
    fn check_conformance_bounds(
        &self,
        entry: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        conformance_bounds: &[crate::source_state::machine::GenericConformanceBound],
        unserved_family: fn(&'static str) -> Unserved,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        let typed = self.typed;
        let mut implementations = 0usize;
        for parameter in parameters {
            if parameter.kind != TypeParameterKind::Implementation {
                continue;
            }
            if parameter.bounds != crate::source_state::data::DataProperties::default() {
                return Err(crate::reject(
                    entry,
                    self.declared_at(declaration),
                    "implementation parameter cannot carry a data multiplicity bound",
                ));
            }
            implementations += 1;
            let mut bounds = conformance_bounds
                .iter()
                .filter(|bound| bound.binder == parameter.symbol);
            let (Some(bound), None) = (bounds.next(), bounds.next()) else {
                return Err(crate::publication::identity(
                    entry,
                    "implementation parameter without one exact bound",
                ));
            };
            if typed
                .trait_definition_by_symbol(bound.trait_symbol)
                .is_none()
            {
                return Err(crate::publication::identity(
                    entry,
                    "implementation parameter bounded by no trait",
                ));
            }
            if !bound.arguments.is_empty() || !bound.lifetime_arguments.is_empty() {
                return Err(refuse_at(
                    entry,
                    unserved_family("implementation parameter bounded by an applied trait"),
                ));
            }
        }
        if conformance_bounds.len() != implementations {
            return Err(crate::publication::identity(
                entry,
                "declaration with a conformance bound on no implementation parameter",
            ));
        }
        Ok(())
    }
}

fn symbols_of<T>(
    rows: arena::RootRows<'_, T>,
    symbol: impl Fn(&T) -> SymbolHandle,
) -> Vec<SymbolHandle> {
    rows.iter().map(symbol).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::types::TypeReferenceHandle;
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};

    #[test]
    fn subject_reader_classifies_handoff_defects_and_context_violations() {
        let typed = TypedTrees::default();
        let entry = MachineId::new(1).expect("1 is nonzero");
        let mut program = Program::new(&typed, false);

        assert_eq!(
            program
                .owner(
                    entry,
                    SymbolHandle::invalid(),
                    &[],
                    DependencyScope::Product
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .build_entry_context(entry, DependencyScope::Build, &[SymbolHandle::invalid()])
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .selected_declarations(entry, &[SymbolHandle::invalid()])
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .supplied_slots(
                    entry,
                    &[crate::Supply {
                        slot: SymbolHandle::invalid(),
                        provider: SymbolHandle::invalid(),
                    }],
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .template_type(
                    entry,
                    SymbolHandle::invalid(),
                    arena::RootRows::from_slice(&[]),
                    TypeReferenceHandle::invalid(),
                    0,
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }

    #[test]
    fn template_type_supports_all_value_atoms_and_classifies_invalid_forms() {
        use crate::source_state::data::{DataProperties, TypeParameter, TypeParameterKind};
        use crate::source_state::machine::GenericConformanceBound;
        use crate::source_state::name::Identifier;
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
        use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let builtins = builtin_type_symbols();
        let base = builtins.len();
        let extras = symbols.insert_children(
            root,
            builtins.into_iter().chain([
                (SymbolKind::Data, SymbolNameRef::Static("Holder")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("N")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("V")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("Impl")),
                (SymbolKind::Machine, SymbolNameRef::Static("NotAType")),
                (SymbolKind::BuiltinType, SymbolNameRef::Static("u")),
            ]),
        );
        let holder_sym = extras.handle_at(base as u32);
        let t_sym = extras.handle_at(base as u32 + 1);
        let n_sym = extras.handle_at(base as u32 + 2);
        let v_sym = extras.handle_at(base as u32 + 3);
        let impl_sym = extras.handle_at(base as u32 + 4);
        let not_a_type_sym = extras.handle_at(base as u32 + 5);
        let u_family_sym = extras.handle_at(base as u32 + 6);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let named = |table: &mut crate::source_state::types::TypeReferenceTable,
                     sym: SymbolHandle,
                     label: &'static str| {
            table.insert(TypeReferenceNode::Named {
                symbol: sym,
                name: Identifier::generated(label),
            })
        };
        let u64_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(
                numerics::integer_carrier::FixedInteger::unsigned(64),
            ))
            .unwrap();
        let addr_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Address)
            .unwrap();
        let unbounded_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::UnboundedInteger(
                numerics::integer_carrier::IntegerSign::Unsigned,
            ))
            .unwrap();
        let atomic_u32_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::AtomicU32)
            .unwrap();
        let atomic_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Atomic)
            .unwrap();
        let slice_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Slice)
            .unwrap();
        let int_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Int)
            .unwrap();

        let u64_ref = named(&mut typed.type_reference_table, u64_sym, "u64");
        let addr_ref = named(&mut typed.type_reference_table, addr_sym, "address");
        let unbounded_ref = named(&mut typed.type_reference_table, unbounded_sym, "u");
        let atomic_u32_ref = named(&mut typed.type_reference_table, atomic_u32_sym, "AtomicU32");
        let bare_atomic_ref = named(&mut typed.type_reference_table, atomic_sym, "Atomic");
        let bare_slice_ref = named(&mut typed.type_reference_table, slice_sym, "Slice");
        let int_atom_ref = named(&mut typed.type_reference_table, int_sym, "Int");
        let t_ref = named(&mut typed.type_reference_table, t_sym, "T");
        let v_ref = named(&mut typed.type_reference_table, v_sym, "V");
        let not_a_type_ref = named(&mut typed.type_reference_table, not_a_type_sym, "NotAType");
        let invalid_named_ref = named(
            &mut typed.type_reference_table,
            SymbolHandle::invalid(),
            "Missing",
        );
        let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let mut atomic_t_args = arena::HandleSpan::empty();
        typed
            .type_reference_table
            .push_type_reference_handle(&mut atomic_t_args, t_ref);
        let atomic_t_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: atomic_sym,
                base_name: Identifier::generated("Atomic"),
                lifetime_arguments: Vec::new(),
                arguments: atomic_t_args,
            });
        let mut width_u64_args = arena::HandleSpan::empty();
        typed
            .type_reference_table
            .push_type_reference_handle(&mut width_u64_args, u64_ref);
        let width_type_arg = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: u_family_sym,
                base_name: Identifier::generated("u"),
                lifetime_arguments: Vec::new(),
                arguments: width_u64_args,
            });
        let mut width_unit_args = arena::HandleSpan::empty();
        typed
            .type_reference_table
            .push_type_reference_handle(&mut width_unit_args, unit_ref);
        let width_unit_arg = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: u_family_sym,
                base_name: Identifier::generated("u"),
                lifetime_arguments: Vec::new(),
                arguments: width_unit_args,
            });

        let params_span = typed.data_type_parameters.insert_many([
            TypeParameter {
                symbol: t_sym,
                name: Identifier::generated("T"),
                kind: TypeParameterKind::Type,
                bounds: DataProperties::default(),
            },
            TypeParameter {
                symbol: n_sym,
                name: Identifier::generated("N"),
                kind: TypeParameterKind::Const {
                    type_reference: u64_ref,
                },
                bounds: DataProperties::default(),
            },
            TypeParameter {
                symbol: v_sym,
                name: Identifier::generated("V"),
                kind: TypeParameterKind::Value {
                    type_reference: u64_ref,
                },
                bounds: DataProperties::default(),
            },
            TypeParameter {
                symbol: impl_sym,
                name: Identifier::generated("Impl"),
                kind: TypeParameterKind::Implementation,
                bounds: DataProperties {
                    multiplicity: language_core::Multiplicity::Unrestricted,
                },
            },
        ]);
        let params = typed.data_type_parameters.span_or_empty(params_span);

        let entry = MachineId::new(1).expect("1 is nonzero");
        let mut program = Program::new(&typed, false);

        // Positive twins: Address, UnboundedInteger, AtomicU32, and Atomic<T> form cleanly.
        for valid in [addr_ref, unbounded_ref, atomic_u32_ref, atomic_t_ref] {
            assert!(
                program
                    .template_type(entry, holder_sym, params, valid, 0)
                    .is_ok(),
                "expected valid template type for {valid:?}"
            );
        }

        // Language-rule violations reject as Violation rather than Unsupported.
        for bad in [
            bare_atomic_ref,
            bare_slice_ref,
            not_a_type_ref,
            unit_ref,
            width_type_arg,
            width_unit_arg,
        ] {
            assert_eq!(
                program
                    .template_type(entry, holder_sym, params, bad, 0)
                    .unwrap_err()
                    .reason,
                Violation,
                "expected Violation for {bad:?}"
            );
        }
        assert_eq!(
            program
                .template_type(entry, holder_sym, params, addr_ref, 65)
                .unwrap_err()
                .reason,
            Violation
        );

        // Broken handoffs reject as ForeignIdentity.
        for defect in [int_atom_ref, invalid_named_ref] {
            assert_eq!(
                program
                    .template_type(entry, holder_sym, params, defect, 0)
                    .unwrap_err()
                    .reason,
                ForeignIdentity
            );
        }

        // Static const argument rejects runtime value parameter and Unit as Violation.
        let const_formal = TypeParameterKind::Const {
            type_reference: u64_ref,
        };
        assert_eq!(
            program
                .template_static_argument(entry, holder_sym, params, &const_formal, v_ref)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .template_static_argument(entry, holder_sym, params, &const_formal, unit_ref)
                .unwrap_err()
                .reason,
            Violation
        );
        assert_eq!(
            program
                .template_static_argument(
                    entry,
                    holder_sym,
                    params,
                    &TypeParameterKind::Type,
                    unit_ref,
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Implementation parameter with [copy] multiplicity rejects as Violation;
        // stray bound with no matching implementation parameter rejects as ForeignIdentity.
        assert_eq!(
            program
                .check_conformance_bounds(entry, holder_sym, params, &[], Unserved::Type)
                .unwrap_err()
                .reason,
            Violation
        );
        let stray = [GenericConformanceBound {
            binder: t_sym,
            binder_name: Identifier::generated("T"),
            trait_symbol: SymbolHandle::invalid(),
            trait_name: Identifier::generated("Missing"),
            arguments: Vec::new(),
            lifetime_arguments: Vec::new(),
        }];
        assert_eq!(
            program
                .check_conformance_bounds(
                    entry,
                    holder_sym,
                    arena::RootRows::from_slice(&[]),
                    &stray,
                    Unserved::Type,
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }
}
