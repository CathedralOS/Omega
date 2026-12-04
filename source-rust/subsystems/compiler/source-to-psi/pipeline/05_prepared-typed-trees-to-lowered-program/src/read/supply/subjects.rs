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

/// Whose declaration a symbol is, for one compilation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Owner {
    Subject,
    /// Judged only when a subject declaration or an entry reaches it.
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
                .map_err(|reason| refuse_at(entry, Unserved::Declaration(reason)))?;
        Ok(if subject {
            Owner::Subject
        } else {
            Owner::Dependency
        })
    }

    /// Holds a Build activation's entries to the Build source context: a
    /// toolchain file or a file read under the Build dependency scope. Name
    /// resolution decides what Build code may name; this is the one fact it
    /// cannot see, that the request roots the Build program at a declaration
    /// of that program. A Product declaration given as a Build entry would
    /// otherwise be judged and run with the Build's authority.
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
                return Err(refuse_at(
                    first,
                    Unserved::Declaration("Build entry outside the Build source context"),
                ));
            }
        }
        Ok(())
    }

    /// Makes every declaration the Build's selections name a root, whichever
    /// package declares it. A selected machine is read like an entry and a
    /// selected data type is resolved as a record.
    ///
    /// A native binding (`Build::bind_native::<Host::tick>(builder, target, locator)`)
    /// claims the requirement it names and the boundary trait that declares
    /// it. The binding says where the requirement is found; neither has a
    /// body to judge. The requirement is read as the boundary it is, by the
    /// one reader every call of it takes, so its signature and declared
    /// ceilings are held to the same rules whether or not this compilation
    /// calls it. The trait is read as the service it declares.
    ///
    /// A claim is not a call, so no caller's visibility is checked here.
    /// Whether the binding's author may name the requirement was decided
    /// when the Build's binding was admitted, and a compilation claims only
    /// the bindings its own package's Build made: a dependency's bindings
    /// are reached through the providers a target chooses, whose calls check
    /// visibility like any other. A declaration check has no entry at all to
    /// call from.
    ///
    /// A selection of anything else (a trait that is no boundary, an
    /// operator family) is refused here. A provider is judged against what
    /// it provides as a `Supply` (`supplied_slots`), never as a bare
    /// selected declaration.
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
            } else {
                return Err(refuse_at(
                    entry,
                    Unserved::Declaration(
                        "Build selection that is not a machine, a data type or a boundary",
                    ),
                ));
            }
        }
        Ok(())
    }

    /// A native binding's claim of a requirement with value parameters, such
    /// as `utf8<const Units: u64, const Bytes: u64>`. Such a requirement has
    /// no one contract to read: an array formal `@[u16; Units]` has a length
    /// only once `Units` is a literal. Each closed application stage 04 made
    /// for a call (`utf8<4096, 12288>`) is a boundary with its own literal
    /// contract, and that is what the binding supplies. So the claim reads
    /// every one of them through the same reader their calls take.
    ///
    /// A library may apply such a requirement only inside its own generic
    /// machines (system's `macos_window_create<const Count: u64>` calls
    /// `send_string<Count>`), so its own check may close no application at
    /// all. Then the claim has no contract to read, and none is published:
    /// each consumer that applies the requirement closes that application and
    /// its call reads it through this same reader.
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

    /// Claims each chosen provider for the slot it supplies. For every
    /// requirement the slot names, the provider must give exactly one
    /// machine: that machine becomes a root with its declared input
    /// contract, and the statement that it refines the requirement is set
    /// aside as a conformance witness, exactly as a subject implementation's
    /// rows are. A supply the route cannot read this way is refused by name,
    /// so a provider is never accepted without having been judged against
    /// what it provides.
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
            // The slot is a nominal trait, supplied whole, or one
            // exact requirement. Ordinary traits grant no boundary capability.
            let owner = match typed.trait_definition_by_symbol(supply.slot) {
                Some(owner) => {
                    // This supply names the declaration without arguments.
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
                            return unserved(
                                "provider does not supply the boundary's exact application",
                            );
                        }
                        // Each inherited application must be checked. The
                        // roster below can only supply methods on this trait.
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
                        return unserved(
                            "provider supply of a slot that is not a trait or one of its requirements",
                        );
                    }
                },
            };
            let application = match typed.conformance_by_symbol(supply.provider) {
                Some(provider) => AppliedTraitScope::from_conformance(typed, provider)
                    .and_then(|scope| scope.declaring_scope(typed, owner.symbol))
                    .ok_or_else(|| {
                        refuse_at(
                            entry,
                            Unserved::Declaration("supply lost its declaring trait application"),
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
                    Err(reason) => return unserved(reason),
                };
                let (_, header) = typed.trait_machine_signature(template).ok_or_else(|| {
                    refuse_at(
                        entry,
                        Unserved::Declaration("supply lost its required header"),
                    )
                })?;
                let mut members =
                    self.conformance_method_bodies(entry, &application, header, machine)?;
                if let Some((closed, _)) = requested {
                    members.retain(|(header, _)| header.symbol == closed);
                    if members.is_empty() {
                        return unserved(
                            "provider does not give the closed requirement a prepared specialized body",
                        );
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
                    // Ordinary policies have checked bodies and refinement witnesses,
                    // but supply no external service. Only a boundary requirement
                    // needs a declaration and a candidate for provider planning.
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
                    // A machine that states `satisfies` already owes this row.
                    // Several supplies may name the same obligation.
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
        let unserved = |what| Err(refuse_at(entry, Unserved::Declaration(what)));
        let Some(machine) = typed.machine_by_symbol(supply.provider) else {
            return unserved("checked float realization has no machine declaration");
        };
        if !machine.body_is_present {
            return unserved("checked float realization has no executable body");
        }
        let Some((boundary, signature)) = self.read_boundary_declaration(entry, supply.slot)?
        else {
            return unserved("checked float realization lost its numeric boundary");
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
            return unserved("checked float realization lost its boundary row");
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
            return unserved("checked float realization has no callable identity");
        };
        let provider_identity = typed.symbols.display_path(machine.symbol, "::");
        if provider_identity.is_empty() {
            return unserved("checked float realization has no declaration path");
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

    /// Root the requested declarations for checking. A Build prefix can also
    /// reach a nested declaration through an ordinary call from its entry.
    /// The subject's machines over data that contains itself and that data,
    /// each in declaration order: the roots of the compilation's mathematical
    /// signature. The ordinary reader skips exactly these, so each one is
    /// either read here or refused here.
    pub(crate) fn mathematical_subjects(
        &self,
        entry: MachineId,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
    ) -> Checked<(Vec<SymbolHandle>, Vec<SymbolHandle>)> {
        let typed = self.typed;
        let mut machines = Vec::new();
        for machine in typed.machines() {
            let instantiation = typed
                .machine_instantiation(machine.symbol)
                .map_err(|reason| refuse_at(entry, Unserved::Machine(reason)))?;
            // Typed preparation supplies closed applications. A machine with
            // only type parameters also has a check in its own binder scope.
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
            // A machine declared inside a theorem over indexed data is a
            // step of that theorem's argument, read with it (`families`).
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
        for declared in typed.data_definitions() {
            // A generic declaration is declared once, from its template, by
            // the first application the signature reads (`generic_data`).
            if self.owner(entry, declared.symbol, subjects, purpose)? == Owner::Subject
                && !names_only(declared)
                && declared.type_parameters.is_empty()
                && self.is_mathematical_data(declared)
            {
                data.push(declared.symbol);
            }
        }
        Ok((machines, data))
    }

    /// Whether the subject owns the declaration.
    pub(crate) fn owned_by_subject(
        &self,
        entry: MachineId,
        symbol: SymbolHandle,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
    ) -> Checked<bool> {
        Ok(self.owner(entry, symbol, subjects, purpose)? == Owner::Subject)
    }

    /// Reads one data declaration that contains itself as a mathematical type.
    pub(crate) fn mathematical_data(
        &mut self,
        entry: MachineId,
        data: SymbolHandle,
    ) -> Checked<()> {
        self.record(entry, data)
            .map(|_| ())
            .map_err(|refusal| self.read_failure_at(refusal, data, "the mathematical declaration"))
    }

    pub fn subject_declarations(
        &mut self,
        entry: MachineId,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
        domain_schemas: &[prepared_source::DomainSchema],
    ) -> Checked<()> {
        // A concrete evaluation asks for its existing entry and call closure,
        // not a full check of the source files retained for name resolution.
        if subjects.is_empty() {
            return Ok(());
        }
        let typed = self.typed;
        // Each declaration is one unit: while the compilation collects
        // refusals (`collected`), a refused one is recorded and the next is
        // read (`keep`).
        for machine in typed.machines() {
            let read = (|| -> Checked<()> {
                // An application is demanded by its actual uses. Its authored
                // generic declaration still has its own check form below.
                // Copying an enclosing declaration also copies lexical helpers
                // excluded by that type world's static branches; those copies
                // are not additional authored subject declarations.
                // Synthesized visitor helpers are also demand-only. Rooting a
                // case helper here would bypass its dispatcher's coverage proof.
                if machine.purpose.is_active_case_visitor() {
                    if !typed.symbols.symbols().nodes().is_valid(machine.symbol)
                        || typed.symbols.authored_origin(machine.symbol) == machine.symbol
                    {
                        return Err(refuse_at(
                            entry,
                            Unserved::Machine(
                                "active-case helper without its generating declaration",
                            ),
                        ));
                    }
                    return Ok(());
                }
                if typed
                    .machine_instantiation(machine.symbol)
                    .map_err(|reason| refuse_at(entry, Unserved::Machine(reason)))?
                    .is_some()
                {
                    return Ok(());
                }
                if self.owner(entry, machine.symbol, subjects, purpose)? != Owner::Subject {
                    return Ok(());
                }
                // A machine over data that contains itself is a mathematical
                // declaration, read into the signature and never lowered.
                if self.proof_machine(machine) {
                    return Ok(());
                }
                if self.projection_subject(entry, machine)? {
                    return Ok(());
                }
                if self.select_native_provider(entry, machine.symbol)? {
                    return Ok(());
                }
                // A generic machine is checked once as written, as its own
                // check form, not as a closed body
                // (`Elaboration::generic_templates`). One whose only
                // parameters are implementations is generic too.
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
                    // Its own form admits the source after actually reading
                    // its signature and body. This closure has no operator
                    // answers for that separate reading of the template.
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
                // A declaration with type or const parameters has no record
                // to resolve until a type applies it; it is read as written.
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
                    // Its predicate is formed with the declared binders rigid;
                    // closing a caller's application supplies no such proof.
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
                // A conformance whose every row is proved by a machine over
                // mathematical data states laws. The mathematical signature
                // reads those machines; nothing of it runs.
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
                    // A generic implementation is checked once as written,
                    // like a generic machine above; a closed one forms its
                    // static conformance questions.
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
                // A definition that returns indexed data hands evidence on
                // and never runs; the mathematical reader checks it
                // (`families::evidence_definition`).
                if self.returns_indexed_data(definition)
                    || self.predicate_result(definition).is_none()
                    || self.kernel_term_proposition(definition)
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
        // A token binding selects the same named machine, not another body or
        // contract. Its machine was rooted above; require the selection view
        // to describe that exact declaration before accounting for it here.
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
                self.keep(Err(refuse_at(
                    entry,
                    Unserved::Declaration("operator binding does not describe its named machine"),
                )))?;
            }
        }
        for alias in typed.type_aliases() {
            if self.owner(entry, alias.symbol, subjects, purpose)? != Owner::Subject {
                continue;
            }
            // A callable to or from mathematical data has no value that
            // runs, like the data: it is a field type of that data, read by
            // the mathematical reader.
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
            // A package-private measure declaration states nothing by itself
            // and is checked wherever a `terminates by` clause selects it
            // (`read::clauses::rankings::apply_declared_measure`).
            self.served(entry, measure.symbol)?;
        }
        // One row per remaining declaration table of the typed trees' roots.
        // A subject declaration in any of them is outside what the route
        // judges.
        let unjudged = [
            (symbols_of(typed.operators(), |row| row.symbol), "operator"),
            // A proposition declared as one formula is read where a clause
            // applies it (`contracts::named_proposition`); its declaration
            // states nothing by itself. One generic over types only is read
            // at each closed application, as the proposition typed
            // preparation generated for it.
            (
                typed
                    .propositions()
                    .iter()
                    .filter(|row| {
                        !typed.proposition_binders(row).iter().all(|binder| {
                            binder.kind
                                == crate::source_state::proposition::PropositionBinderKind::Type
                        }) || !matches!(
                            row.body,
                            crate::source_state::proposition::PropositionBody::Transparent { .. }
                        )
                    })
                    .map(|row| row.symbol)
                    .collect(),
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

    /// `result`, unless the compilation collects refusals (`collected`):
    /// then a refusal is recorded and reading goes on with the next
    /// declaration or body. The compilation is still refused once reading
    /// ends (`elaborate_source_for`).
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
    /// Reads a subject data declaration that takes type or const parameters,
    /// `data Buffer<T, const Capacity: u64> { .. }`, as it is written.
    ///
    /// Its fields have no types to resolve until the parameters are given:
    /// generics.md, "Applications and specialization": "Every application validates the
    /// complete argument tuple, including kinds, ranges, and constraints of
    /// unused parameters". So each application is resolved and judged where
    /// a type applies it (`record_at`), unused fields included, and that is
    /// where a field of the applied type is read, moved or constructed.
    ///
    /// What the declaration says by itself is its header and its member
    /// roster, and a declaration nothing applies must still be one this
    /// route reads. So the reading holds both to what the reading of an
    /// application serves (`source_records::source_application`):
    ///
    /// - type parameters may require stored multiplicities; each application
    ///   checks the supplied type against them. A const holds a copyable,
    ///   address-free value or selects a named record at its declared trait
    ///   application. Lifetimes, conformance bounds, cleanup
    ///   and quotients have separate formation rules;
    ///   a declared predicate has its own generic formation check;
    /// - each member is an ordinary runtime field or payload field, and its
    ///   type is built from builtin scalars, the header's own type
    ///   parameters, fixed arrays whose length is a number or one of the
    ///   header's constants, data with no parameters, and applications of
    ///   data. Qualified members use the ordinary type reader, which checks
    ///   their carrier and domains without establishing a value.
    ///
    /// Anything else refuses the declaration.
    fn subject_data_template(
        &mut self,
        entry: MachineId,
        data: &crate::source_state::data::DataDefinition,
    ) -> Checked<()> {
        use crate::source_state::data::{DataMember, TypeParameterKind};
        let typed = self.typed;
        let unserved = |what| refuse_at(entry, Unserved::Type(what));
        if data.generic_instance.is_some() {
            return Err(unserved(
                "generic data that is itself an application of generic data",
            ));
        }
        // A quotient of data with storage has its own formation rules
        // (`quotients::executable_quotient_record`), which serve a
        // declaration without binders only.
        if data.quotient.is_some() {
            return Err(unserved("generic quotient of data with storage"));
        }
        // `retired #N` reserves a schema number and declares no member
        // (plans.md, "retired #N; reserves removed identities"), so the
        // roster read below is the whole declaration.
        //
        // Opaque data leaves its representation to the crossing that
        // supplies it (authority.md, "Establishment routes"), so it has a
        // header and no member to form.
        if data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque
            && !typed.data_members(data).is_empty()
        {
            return Err(unserved("opaque data with declared members"));
        }
        crate::read::places::lifetime_binders(
            entry,
            &data.lifetime_parameters,
            self.declared_at(data.symbol),
        )?;
        let parameters = typed.data_type_parameters(data);
        served_conformance_bounds(typed, parameters, &data.conformance_bounds).map_err(unserved)?;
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
            return Err(unserved("generic data with an unsupported package witness"));
        }
        let outer_lifetime_owner = std::mem::replace(&mut self.lifetime_owner, data.symbol);
        let result = (|| -> Checked<()> {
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
                    // Erased evidence of indexed data is the mathematical
                    // signature's to read (`families`); it must be at the
                    // header's own value binders or at numbers.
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

    /// Validate a generic data declaration's `dropped by` selection against
    /// the declaration's own static and lifetime binders. Each closed
    /// application checks and lowers its concrete cleanup machine separately.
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
        let unserved = |what| refuse_at(entry, Unserved::Type(what));
        let table = &typed.expression_table;
        if !table.static_machine_application_is_valid(selection.application) {
            return Err(unserved("generic data cleanup selection is absent"));
        }
        if !typed
            .type_reference_table
            .contains_type_reference(selection.subject)
        {
            return Err(unserved("generic data cleanup subject is absent"));
        }
        let row = table.static_machine_application(selection.application);
        let target = self
            .entered_machine(row.registration_operation)
            .ok_or_else(|| unserved("generic data cleanup selection has no machine body"))?;
        let target_machine = typed
            .machine_by_symbol(target)
            .ok_or_else(|| unserved("generic data cleanup selection has no machine declaration"))?;
        for lifetime in table.static_machine_application_lifetimes(selection.application) {
            if lifetime_parameter_identity(typed, declaration, &lifetime.argument).is_none() {
                return Err(unserved(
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
            return Err(unserved(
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
                            return Err(unserved(
                                "generic data cleanup type argument is not a valid type in scope",
                            ));
                        }
                    } else {
                        return Err(unserved(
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
                            return Err(unserved(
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
                        return Err(unserved(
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
                        return Err(unserved(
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

    /// Form a scalar index under the static parameters of its declaration.
    /// Closed applications evaluate it using their actual arguments.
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
        let unavailable = |reason| refuse_at(machine, Unserved::Type(reason));
        let referenced =
            crate::source_state::references::collect_expression_references(self.typed, expression);
        let mut bound = Vec::new();
        for parameter in parameters {
            if let TypeParameterKind::Const { type_reference } = parameter.kind
                && referenced.symbols.contains(&parameter.symbol)
            {
                let scalar_type = self.scalar_type(machine, type_reference)?;
                let value = ValueId::new(bound.len() as u64 + 1)
                    .ok_or_else(|| unavailable("too many scalar index parameters"))?;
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

    /// Form an open type in the declaration that owns its binders. A field
    /// and an alias expansion can name the same type before it has storage.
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
        // A source type nests far less deeply than this; a graph that does
        // not end is not a member type.
        if depth > 64
            || !typed
                .type_reference_table
                .contains_type_reference(reference)
        {
            return Err(unserved());
        }
        // A type binder names a type. A `const` binder is static, so it may
        // size an inline array; a value binder may also be runtime, so it
        // only indexes an application (generics.md, "Runtime index identity
        // and storage": inline fixed arrays keep static extents).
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
                    Some(Atom::Bool | Atom::Integer(_) | Atom::F32 | Atom::F64) => Ok(()),
                    Some(_) => Err(unserved()),
                    None if own(*symbol, type_binder) || own_package_witness(*symbol) => Ok(()),
                    None if self.data_declaration(*symbol).is_some() => {
                        self.record_at(entry, reference).map(|_| ())
                    }
                    None => Err(unserved()),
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
                    FixedArrayLength::Expression(argument) => {
                        self.template_array_extent(entry, declaration, parameters, *argument)?;
                    }
                    _ => return Err(unserved()),
                }
                self.template_type(entry, declaration, parameters, *element_type, depth + 1)
            }
            TypeReferenceNode::Constrained { .. } => {
                // Checking a qualified field can form a record over a rigid
                // binder. That record belongs to the declaration's check form.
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
                // Applied at closed arguments it is a type like any other.
                if typed.closed_data_definition(reference).is_some() {
                    return self.record_at(entry, reference).map(|_| ());
                }
                // Applied at this header's parameters it is judged, like
                // this declaration, where the whole type is applied.
                let applied = typed
                    .unique_data_definition_by_symbol(*base_symbol)
                    .ok_or_else(unserved)?;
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
                    return Err(unserved());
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
                                return Err(unserved());
                            };
                            let TypeReferenceNode::Named { symbol, .. } =
                                typed.type_reference_table.type_reference(*argument)
                            else {
                                return Err(unserved());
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
                                return Err(unserved());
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
                    return Err(unserved());
                }
                let signature = &typed.runtime_callable_contract(*contract).signature;
                self.require_closed_callable(entry, signature, "runtime callable")?;
                self.callable_alias_declaration(entry, *contract)
            }
            TypeReferenceNode::Named { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Unit => Err(unserved()),
        }
    }

    /// Form an argument for a `const` or value formal under the binders of
    /// `declaration`. A `const` formal takes a static argument: a literal,
    /// this header's own `const` binder, or an expression over its binders
    /// with the formal's scalar carrier. A value formal also takes this
    /// header's value binder.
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
        let (TypeParameterKind::Const { type_reference }
        | TypeParameterKind::Value { type_reference }) = *formal
        else {
            return Err(unserved());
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
        let TypeReferenceNode::ConstExpression(expression) =
            typed.type_reference_table.type_reference(argument)
        else {
            return Err(unserved());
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

    /// Form the data predicate under its exact type binders. This module is
    /// a checking input only; it creates no runtime value or callable entry.
    pub(crate) fn generic_data(
        &mut self,
        declared: &crate::source_state::data::DataDefinition,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        let diagnostic = MachineId::new(1).expect("1 is nonzero");
        let parameters = self.typed.data_type_parameters(declared);
        // `data Index<Limit: u32> requires value < Limit` holds for every
        // `Limit`, so the predicate is formed with each `const` or value
        // binder as an input of its carrier that nothing defines. These
        // inputs belong to this check form only: the module has no machine,
        // and every application reads the template again with its own
        // arguments (`record_definition`).
        let mut inputs = Vec::new();
        for parameter in parameters {
            match parameter.kind {
                TypeParameterKind::Type | TypeParameterKind::Implementation => {}
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    let value = semantic_vocabulary::ValueId::new(inputs.len() as u64 + 1)
                        .ok_or_else(|| {
                            refuse_at(
                                diagnostic,
                                Unserved::Parameter("value binder identity overflow"),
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

    /// Check the expanded type in the alias's own binder scope. Closed uses
    /// read the same expansion with their actual arguments substituted.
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
                refuse_at(
                    diagnostic,
                    Unserved::Declaration("stale type alias parameters"),
                )
            })?;
        if parameters.iter().any(|parameter| {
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
            !supported
                || !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                || typed.symbols.get(parameter.symbol).parent != alias.symbol
        }) {
            return Err(refuse_at(
                diagnostic,
                Unserved::Declaration("type alias with unsupported binders"),
            ));
        }
        served_conformance_bounds(typed, parameters, &alias.conformance_bounds)
            .map_err(|reason| refuse_at(diagnostic, Unserved::Declaration(reason)))?;
        crate::read::places::lifetime_binders(
            diagnostic,
            &alias.lifetime_parameters,
            self.declared_at(alias.symbol),
        )?;
        self.lifetime_owner = alias.symbol;
        self.scope = crate::read::type_parameters::rigid_type_scope(parameters);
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
            return Err(refuse_at(site, Unserved::Type("stale alias expansion")));
        }
        match self
            .typed
            .type_reference_table
            .type_reference(alias.expansion)
        {
            TypeReferenceNode::Callable { contract } => {
                // A declaration may describe an open callable. Reading that
                // contract as a stored value would require an extra ceiling.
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

    /// A generic schema is checked in its own source binder namespace. The
    /// same declaration owner forms its complete requirement contracts.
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
        // This check form owns the open requirements in its prepared schema
        // family, including inherited method binders. Closed products only
        // read those schemas; they do not adopt the schema's source namespace.
        for schema in &self.static_contracts.schemas {
            for requirement in &schema.requirements {
                let (_, signature) = self
                    .typed
                    .trait_machine_signature(requirement.declaration)
                    .ok_or_else(|| {
                        refuse_at(
                            diagnostic,
                            Unserved::Declaration(
                                "generic schema lost its exact requirement declaration",
                            ),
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

/// Whether a trait's header is one whose meaning the route reads: what it
/// adds to its own requirements is judged here or where it is applied, and
/// nothing it says is passed over. `Ok` means the header is served; the
/// error names the first part that is not.
///
/// - A type parameter is unbounded; a generic check form holds it rigid.
/// - An implementation parameter (`Calling<Policy satisfies CallingPolicy>`)
///   has exactly one closed nominal bound. It changes no requirement
///   contract; each application must name an implementation of that bound,
///   which `served_parent` checks where a header applies the trait.
/// - Each parent edge (`boundary trait Data: Calling<ByteViews>`) is served
///   by `served_parent`.
///
/// Boundary trait lifetime parameters, other binder kinds and transparent
/// refinements stay unserved, so a trait with them is refused, never accepted
/// unread.
pub(in crate::read) fn served_trait_header(
    typed: &crate::source_state::TypedTrees,
    declared: &crate::source_state::trait_definition::TraitDefinition,
) -> Result<(), &'static str> {
    served_trait_parameters(typed, declared)?;
    if let Some(base) = &declared.refines {
        if !base.symbol.is_valid()
            || !base.lifetime_arguments.is_empty()
            || !base.arguments.is_empty()
        {
            return Err("trait with a parameterized transparent refinement");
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

/// Check each trait binder before a conformance, parent, or requirement uses it.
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
                if !bound.arguments.is_empty()
                    || !bound.lifetime_arguments.is_empty()
                    || typed
                        .trait_definition_by_symbol(bound.trait_symbol)
                        .is_none()
                {
                    return Err("implementation parameter bounded by an applied trait");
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

/// Every conformance bound on a requirement must bind one exact implementation
/// parameter of that requirement to a plain declared trait. When the signature
/// is a closed requirement application, every bound must be supplied by a
/// closed conformance that satisfies that trait.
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

/// One parent application of a trait header. conformances.md, "Complete row
/// identity": header composition `: Parent` is an inherited requirement edge;
/// boundary parents contribute service reach and ordinary parents contribute
/// contracts without service identity (calling_plans.md: "Ordinary policy
/// parents contribute contract identity without service reach"). The
/// inherited requirements keep the parent's declaration and are judged
/// with it; what the edge itself owes is an application the parent's
/// telescope admits:
///
/// - a boundary parent only under a boundary trait (an ordinary trait cannot
///   inherit a boundary parent);
/// - each implementation argument names an implementation of the binder's
///   bound (`Calling<DarwinArm64ByteViewCalling>` names a `CallingPolicy`);
/// - inherited formals and results use the parent's supplied arguments.
///   The declaring schema checks the contract and each implementation checks
///   its selected body against that applied requirement.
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

/// Whether a data declaration declares a name and nothing else: no field or
/// case, no parameter, no `requires` and no cleanup. Its
/// multiplicity is not read: with no value of the type there is no custody.
/// Such a declaration has nothing to prove, so as a subject it is passed over. A
/// binding, formal or field of the type resolves it where its type is read
/// (`record`), as a record whose roster is empty.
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

/// Whether everything a domain declaration says is judged where a value of
/// the domain is used, so that as a subject it is passed over: a tag,
/// `domain i32::Km;`, optionally with predicates, an access policy or
/// establishment routes. It has no cleanup selection, operator or alias;
/// type and const parameters are retained in each exact application. A type
/// that names it resolves it where the type is read
/// (`declared_domain`), and its predicates join the contract of each place
/// declared in it (`predicates`).
///
/// A policy or a route list restricts who may add the domain, read inside
/// a value of it and change one. Each of those uses asks the declaration
/// where it occurs (`casts::issue`, `authority::authorized`), and an
/// answer the checker cannot give refuses the use, so the declaration
/// itself has nothing to prove. Every other domain declaration of a
/// subject is refused until the checker judges what it declares.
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

/// Every implementation parameter on a generic data or type-alias declaration
/// must carry one exact plain trait bound, and every conformance bound on the
/// header must bind an implementation parameter of that declaration.
fn served_conformance_bounds(
    typed: &crate::source_state::TypedTrees,
    parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    conformance_bounds: &[crate::source_state::machine::GenericConformanceBound],
) -> Result<(), &'static str> {
    use crate::source_state::data::TypeParameterKind;
    let mut implementations = 0usize;
    for parameter in parameters {
        if parameter.kind != TypeParameterKind::Implementation {
            continue;
        }
        if parameter.bounds != crate::source_state::data::DataProperties::default() {
            return Err("implementation parameter with a data property bound");
        }
        implementations += 1;
        let mut bounds = conformance_bounds
            .iter()
            .filter(|bound| bound.binder == parameter.symbol);
        let (Some(bound), None) = (bounds.next(), bounds.next()) else {
            return Err("implementation parameter without one exact bound");
        };
        if !bound.arguments.is_empty()
            || !bound.lifetime_arguments.is_empty()
            || typed
                .trait_definition_by_symbol(bound.trait_symbol)
                .is_none()
        {
            return Err("implementation parameter bounded by an applied trait");
        }
    }
    if conformance_bounds.len() != implementations {
        return Err("declaration with a conformance bound on no implementation parameter");
    }
    Ok(())
}

fn symbols_of<T>(
    rows: arena::RootRows<'_, T>,
    symbol: impl Fn(&T) -> SymbolHandle,
) -> Vec<SymbolHandle> {
    rows.iter().map(symbol).collect()
}
