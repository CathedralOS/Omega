//! Source-form elaboration: whole compilation closures, single-machine
//! closures, generic templates, finite type-family alternatives, and callee
//! operational summaries.

use super::finish::{BodyScope, finish_reading, finish_reading_into};
#[cfg(any(test, feature = "test-support"))]
use crate::Elaboration;
use crate::body::Body;
use crate::publication::PreparedProgram;
use crate::shared::SharedReading;
#[cfg(any(test, feature = "test-support"))]
use crate::shared::shared_reading;
use crate::source_state::TypedTrees;
use crate::{Compilation, Unserved, read, refuse};
use arena::IdTable;
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct, Refusal};

/// Elaborates everything `compilation` is responsible for: its entries, what
/// the Build's selections name, every declaration of its subject whether or
/// not anything uses it, and the machines those call. The first entry is
/// `MachineId` 1; the other entries, the selected machines, the subject's
/// machines in declaration order and then callees follow in discovery order.
/// Any refusal refuses the whole compilation, because a module missing a
/// machine the check claims would be a silent drop.
#[cfg(any(test, feature = "test-support"))]
pub fn elaborate(typed: &TypedTrees, compilation: Compilation<'_>) -> Checked<Elaboration> {
    elaborate_for(
        typed,
        compilation,
        terminal_codec::TerminalPublication::Portable,
    )
}

/// Fixes publication custody before any structural identity is minted. An
/// invocation is judged with its actual activation scope, never rewritten
/// from a portable module after acceptance.
#[cfg(any(test, feature = "test-support"))]
pub fn elaborate_for(
    typed: &TypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Checked<Elaboration> {
    // The first refusal read is the one a reading that stops there meets;
    // `prepare_compilation` reports the rest beside it.
    let mut prepared =
        elaborate_source_for(typed, compilation, publication, shared_reading(typed), &[])
            .map_err(|mut refused| refused.swap_remove(0))?;
    crate::publication::finalize_source(
        typed,
        &mut prepared.program,
        &prepared.selected_calls,
        prepared.pending_publication.take(),
    )?;
    Ok(prepared.program)
}

pub(crate) fn elaborate_source_for<'source>(
    typed: &'source TypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
    captures: SharedReading,
    domain_schemas: &[prepared_source::DomainSchema],
) -> Result<PreparedProgram<'source>, Vec<Refusal>> {
    let shared_for_warm = captures.clone();
    let mut program = read::Program::with_captures(typed, false, compilation.purpose, captures);
    program.local_summary_scope = Some(read::LocalSummaryScope::Compilation(
        compilation.subjects.to_vec(),
    ));
    program.publication = publication;
    program.declaration_metadata = compilation.declaration_metadata.to_vec();
    let first = MachineId::new(1).expect("1 is nonzero");
    let alone = |refused: Refusal| vec![refused];
    program
        .build_entry_context(first, compilation.purpose, compilation.entries)
        .map_err(alone)?;
    // Every claimed declaration and every body is read even after one is
    // refused, so one compilation names every machine the checker cannot
    // read yet (`read::Program::keep`). The first entry is the exception:
    // it is machine 1, the frame every other refusal is reported in.
    program.collected = Some(Vec::new());
    let parallel_machines = worker_budget::current_workers() > 1;
    let mut read_all_bodies = || -> Result<_, Vec<Refusal>> {
        let entry = if let Some((entry, others)) = compilation.entries.split_first() {
            let entry = program.machine(*entry).map_err(alone)?;
            program
                .fixed_contracts
                .push(read::FixedContract::Interface(entry));
            for other in others {
                match program.machine(*other) {
                    Ok(other) => program
                        .fixed_contracts
                        .push(read::FixedContract::Interface(other)),
                    Err(refused) => program.keep(Err(refused)).map_err(alone)?,
                }
            }
            Some(entry)
        } else {
            // A source check still claims every subject declaration. It creates
            // a declaration module, not an executable entry inferred from a name
            // or from whichever subject machine happens to be read first.
            None
        };
        for selected in compilation.selected {
            let read = program.selected_declarations(first, std::slice::from_ref(selected));
            program.keep(read).map_err(alone)?;
        }
        for supply in compilation.supplies {
            let read = program.supplied_slots(first, std::slice::from_ref(supply));
            program.keep(read).map_err(alone)?;
        }
        program
            .subject_declarations(
                first,
                compilation.subjects,
                compilation.purpose,
                domain_schemas,
            )
            .map_err(alone)?;
        let bodies = read_bodies(&mut program, first).map_err(alone)?;
        Ok((entry, bodies))
    };
    let (entry, bodies) = if parallel_machines
        && compilation.purpose == source_provenance::DependencyScope::Product
        && !compilation.declaration_metadata.is_empty()
    {
        let (_, res) = rayon::join(
            || {
                if !compilation.subjects.is_empty() {
                    rayon::join(
                        || {
                            let _ = shared_for_warm.calling_catalog(typed, compilation.purpose);
                        },
                        || {
                            let _ = shared_for_warm.declaration_references(typed);
                        },
                    );
                } else {
                    let _ = shared_for_warm.calling_catalog(typed, compilation.purpose);
                }
            },
            read_all_bodies,
        );
        res?
    } else {
        read_all_bodies()?
    };
    // Past reading, each step works over the whole closure, so the first
    // refusal there ends it, except the storage plan of each machine
    // (`finish_storage`).
    let refused = program.collected.take().unwrap_or_default();
    if !refused.is_empty() {
        return Err(refused);
    }
    let mut further = Vec::new();
    let mut elaboration = finish_reading_into(
        program,
        entry,
        bodies,
        Some(typed),
        compilation.calling,
        compilation.providers,
        &mut further,
        parallel_machines,
        BodyScope::All,
    )
    .map_err(|first| {
        let mut refused = vec![first];
        refused.append(&mut further);
        refused
    })?;
    elaboration.selected_calls = crate::compilation::prepare_selected_signatures(
        typed,
        &elaboration.program,
        &elaboration.source,
    )
    .map_err(alone)?;
    Ok(elaboration)
}

/// Reads the body of every machine discovered so far, and of each callee
/// those bodies discover. A refused body is recorded (`read::Program::keep`)
/// and the next is read; the table then holds only the bodies before the
/// first refused one, and is used only when nothing was refused.
pub(crate) fn read_bodies(
    program: &mut read::Program<'_>,
    diagnostic: MachineId,
) -> Checked<IdTable<MachineId, Body>> {
    let mut bodies = IdTable::default();
    let mut complete = true;
    let mut position = 0;
    // `program.body` appends callees while bodies are read, so the bound is
    // re-read on every step.
    loop {
        program.resolve_scalar_applications(diagnostic)?;
        if position == program.symbols.len() {
            break;
        }
        position += 1;
        let next = MachineId::new(position as u64).ok_or_else(|| {
            refuse(
                diagnostic,
                Construct::Machine,
                Unserved::Machine("identity overflow"),
            )
        })?;
        // A row whose signature was refused after it reserved the row has
        // no body to read. Its refusal is already kept.
        if !program.row_is_read(next) {
            if program.collected.is_none() {
                return Err(refuse(
                    diagnostic,
                    Construct::Machine,
                    Unserved::Machine("a body whose signature was not read"),
                ));
            }
            complete = false;
            continue;
        }
        // A generic mathematical machine's body was read as terms with its
        // contract (`read::templates`); nothing of it is lowered.
        if program
            .template_bodies
            .iter()
            .any(|(template, body)| *template == next && !body.lowered)
        {
            if complete {
                bodies.push(Body {
                    assembly_target_requirement: Default::default(),
                    slots: Vec::new(),
                    statements: Vec::new(),
                });
            }
            continue;
        }
        match program.body(next) {
            Ok(body) if complete => {
                bodies.push(body);
            }
            Ok(_) => {}
            Err(refused) => {
                program.keep(Err(refused))?;
                complete = false;
            }
        }
    }
    Ok(bodies)
}

/// Elaborates one machine and the closure of machines it calls, in discovery
/// order: `entry` is `MachineId` 1. This is not what a compilation claims
/// (`elaborate`): it is the closure of one machine, for a measurement or for
/// carrying a generic body's proofs into one of its specializations. Any
/// refusal refuses the whole closure.
#[cfg(any(test, feature = "test-support"))]
pub fn elaborate_closure(typed: &TypedTrees, entry: SymbolHandle) -> Checked<Elaboration> {
    elaborate_form(
        typed,
        declaration_context(typed, entry),
        entry,
        false,
        shared_reading(typed),
        terminal_codec::TerminalPublication::Portable,
    )
}

/// Single-declaration APIs use that declaration's checked source context.
/// Source-free representation fixtures retain the Product interpretation.
#[cfg(any(test, feature = "test-support"))]
pub(super) fn declaration_context(
    typed: &TypedTrees,
    declaration: SymbolHandle,
) -> source_provenance::DependencyScope {
    typed
        .symbols
        .symbol_provenance_source_span(declaration)
        .and_then(|span| typed.symbols.source_file(span))
        .map(|source| source.dependency_scope)
        .unwrap_or(source_provenance::DependencyScope::Product)
}

/// Elaborates the generic check form of `template`, a machine whose generic
/// parameters are implementation parameters and value parameters. Each stays
/// rigid. A call through an implementation parameter names the requirement,
/// which is read for its contract and has no body (`lower_generic`). A value
/// parameter (`const Units: u64`) is a scalar formal after the authored
/// ones, with no definition: what is known of it is what the machine's
/// `requires` say (`Elaboration::value_parameters`). The result is checked
/// once, against the requirements alone, and is never sealed, encoded or
/// run.
#[cfg(any(test, feature = "test-support"))]
pub fn elaborate_generic(typed: &TypedTrees, template: SymbolHandle) -> Checked<Elaboration> {
    elaborate_form(
        typed,
        declaration_context(typed, template),
        template,
        true,
        shared_reading(typed),
        terminal_codec::TerminalPublication::Portable,
    )
}

/// Elaborates a generic machine over a finite type family once per
/// alternative it lists, each with its type parameter fixed to that
/// alternative's type, in the order the family lists them. generics.md,
/// "Static type equality": "Checking the body once per listed alternative,
/// each with `T` fixed to that type, satisfies this rule for a finite
/// family; the list is closed, so those checks cover every admissible use."
/// Each is an ordinary closed check of the body: a branch on `T == u32` is
/// decided there and the other arm is never read. A machine stage 04
/// generated for one alternative is that alternative's body, so its
/// certificates carry into it (`crate::checking::reverify_specialization`).
/// Refused unless `template` lists a finite family (`family_alternatives`).
#[cfg(any(test, feature = "test-support"))]
pub fn elaborate_alternatives(
    typed: &TypedTrees,
    template: SymbolHandle,
) -> Checked<Vec<Elaboration>> {
    prepare_alternatives(
        typed,
        declaration_context(typed, template),
        template,
        shared_reading(typed),
        terminal_codec::TerminalPublication::Portable,
        None,
    )
    .and_then(|forms| {
        forms
            .into_iter()
            .map(PreparedProgram::into_check_form)
            .collect()
    })
}

fn prepare_alternatives<'source>(
    typed: &'source TypedTrees,
    purpose: source_provenance::DependencyScope,
    template: SymbolHandle,
    captures: SharedReading,
    publication: terminal_codec::TerminalPublication,
    opaque_refusal: Option<Refusal>,
) -> Checked<Vec<PreparedProgram<'source>>> {
    let first = MachineId::new(1).expect("1 is nonzero");
    let alternatives = read::Program::with_captures(typed, false, purpose, captures.clone())
        .family_alternatives(first, template)
        // Preserve the opaque refusal only when no complete partition exists.
        // Once its coverage is known, a failing member reports its own cause.
        .map_err(|refusal| opaque_refusal.unwrap_or(refusal))?;
    alternatives
        .into_iter()
        .map(|arguments| {
            let mut program = read::Program::with_captures(typed, false, purpose, captures.clone());
            program.publication = publication;
            program.alternative = Some(arguments);
            let entry = program.machine(template)?;
            finish_reading(
                program,
                Some(entry),
                IdTable::default(),
                None,
                None,
                None,
                worker_budget::current_workers() > 1,
            )
        })
        .collect()
}

/// The check forms of the generic machines `templates`, in order: for each,
/// the machine checked once with opaque parameters when its bounds suffice,
/// otherwise once per member of its complete static type partition. An open
/// classifier includes an opaque remainder beyond its closed cases. Refused
/// when a required alternative refuses; its diagnostic names that form.
#[cfg(any(test, feature = "test-support"))]
pub fn elaborate_generic_forms(
    typed: &TypedTrees,
    templates: &[SymbolHandle],
) -> Checked<Vec<Elaboration>> {
    let captures = shared_reading(typed);
    let mut forms = Vec::new();
    for template in templates {
        forms.extend(
            prepare_generic_forms(
                typed,
                declaration_context(typed, *template),
                &[*template],
                captures.clone(),
                terminal_codec::TerminalPublication::Portable,
                worker_budget::current_workers() > 1,
            )?
            .into_iter()
            .map(PreparedProgram::into_check_form)
            .collect::<Checked<Vec<_>>>()?,
        );
    }
    Ok(forms)
}

pub(crate) fn prepare_generic_forms<'source>(
    typed: &'source TypedTrees,
    purpose: source_provenance::DependencyScope,
    templates: &[SymbolHandle],
    captures: SharedReading,
    publication: terminal_codec::TerminalPublication,
    parallel_machines: bool,
) -> Checked<Vec<PreparedProgram<'source>>> {
    let mut forms = Vec::new();
    for template in templates {
        // A template requirement (own lifetimes, or sized by its own `const`
        // binders) is checked once here; programs carry only its uses.
        if let Some((_, requirement)) = typed.trait_machine_signature(*template) {
            let mut program = read::Program::with_captures(typed, true, purpose, captures.clone());
            program.publication = publication;
            program.generic_requirement(requirement)?;
            forms.push(finish_reading(
                program,
                None,
                IdTable::default(),
                None,
                None,
                None,
                parallel_machines,
            )?);
            continue;
        }
        if let Some(declared) = typed.trait_definition_by_symbol(*template) {
            let mut program = read::Program::with_captures(typed, true, purpose, captures.clone());
            program.publication = publication;
            program.generic_trait(declared)?;
            forms.push(finish_reading(
                program,
                None,
                IdTable::default(),
                None,
                None,
                None,
                parallel_machines,
            )?);
            continue;
        }
        if let Some(domain) = typed.domain_definition(*template) {
            let probe = read::Program::with_captures(typed, true, purpose, captures.clone());
            if let Some(families) = probe.admitted_domain_carrier_families(domain) {
                for family in families {
                    let mut program =
                        read::Program::with_captures(typed, true, purpose, captures.clone());
                    program.publication = publication;
                    let (entry, body) =
                        program.form_domain_predicate_for_carrier(domain, family)?;
                    let mut bodies = IdTable::default();
                    bodies.push(body);
                    forms.push(finish_reading(
                        program,
                        Some(entry),
                        bodies,
                        None,
                        None,
                        None,
                        parallel_machines,
                    )?);
                }
                continue;
            }
            let mut program = read::Program::with_captures(typed, true, purpose, captures.clone());
            program.publication = publication;
            program.form_domain_predicate(domain)?;
            forms.push(finish_reading(
                program,
                None,
                IdTable::default(),
                None,
                None,
                None,
                parallel_machines,
            )?);
            continue;
        }
        if let Some(declared) = typed.unique_data_definition_by_symbol(*template) {
            let mut program = read::Program::with_captures(typed, true, purpose, captures.clone());
            program.publication = publication;
            program.generic_data(declared)?;
            forms.push(finish_reading(
                program,
                None,
                IdTable::default(),
                None,
                None,
                None,
                parallel_machines,
            )?);
            continue;
        }
        if let Some(alias) = typed
            .type_aliases()
            .iter()
            .find(|alias| alias.symbol == *template)
        {
            let mut program = read::Program::with_captures(typed, true, purpose, captures.clone());
            program.publication = publication;
            program.generic_type_alias(alias)?;
            forms.push(finish_reading(
                program,
                None,
                IdTable::default(),
                None,
                None,
                None,
                parallel_machines,
            )?);
            continue;
        }
        match prepare_form(
            typed,
            purpose,
            *template,
            true,
            captures.clone(),
            publication,
            parallel_machines,
        ) {
            Ok(form) => forms.push(form),
            Err(rigid) => forms.extend(prepare_alternatives(
                typed,
                purpose,
                *template,
                captures.clone(),
                publication,
                Some(rigid),
            )?),
        }
    }
    Ok(forms)
}

/// Source forms include an owning map's independent telescope even when
/// its member declares no additional parameters of its own.
pub(crate) fn is_generic_template(
    typed: &TypedTrees,
    machine: &crate::source_state::machine::Machine,
) -> bool {
    machine.has_specialization_parameters()
        || typed
            .enclosing_source_conformance(machine.symbol)
            .is_some_and(|owner| {
                !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty()
            })
}

/// The declaration a machine was generated from, when stage 04 generated it
/// to close a static application: the generic machine it specializes.
pub(crate) fn template_of(typed: &TypedTrees, machine: SymbolHandle) -> Option<SymbolHandle> {
    typed
        .executable_application_template(machine)
        .ok()
        .flatten()
}

#[derive(Clone, PartialEq)]
pub(crate) struct CalleeSummary {
    pub envelope: crate::publication::reach::SourceEnvelope,
    pub crash_routes: Vec<terminal_psi::CrashRouteBucket>,
    pub completes_normally: bool,
    pub fixed_inputs_and_full_write_ceiling: bool,
    pub fixed_root_body: Option<MachineId>,
    pub fixed_root_write_frame: Option<Option<Vec<terminal_psi::PortableWriteEntry>>>,
}

#[derive(Default)]
pub(crate) struct CalleeSummaries {
    pub(crate) rows: arena::HandleKeyMap<SymbolHandle, Option<CalleeSummary>>,
    pub(crate) mutable_stubs: Option<std::sync::atomic::AtomicBool>,
}

impl CalleeSummaries {
    pub(crate) fn insert(&mut self, symbol: SymbolHandle, mut summary: CalleeSummary) {
        match self.rows.get_mut(&symbol) {
            Some(slot @ Some(_)) => {
                // Different input precision restricts mutable stubbing only.
                let known = slot.as_mut().expect("matched summary");
                known.fixed_inputs_and_full_write_ceiling &=
                    summary.fixed_inputs_and_full_write_ceiling;
                summary.fixed_inputs_and_full_write_ceiling =
                    known.fixed_inputs_and_full_write_ceiling;
                if known.fixed_root_body != summary.fixed_root_body
                    || known.fixed_root_write_frame != summary.fixed_root_write_frame
                {
                    known.fixed_root_body = None;
                    summary.fixed_root_body = None;
                    known.fixed_root_write_frame = None;
                    summary.fixed_root_write_frame = None;
                }
                if *known != summary {
                    *slot = None;
                }
            }
            Some(None) => {}
            None => {
                self.rows.insert(symbol, Some(summary));
            }
        }
    }

    pub(crate) fn block(&mut self, symbol: SymbolHandle) {
        self.rows.insert(symbol, None);
    }

    pub(crate) fn merge(&mut self, other: Self) {
        for (symbol, entry) in other.rows {
            match entry {
                Some(summary) => self.insert(symbol, summary),
                None => {
                    self.rows.insert(symbol, None);
                }
            }
        }
    }

    pub(crate) fn get(&self, symbol: SymbolHandle) -> Option<&CalleeSummary> {
        self.rows.get(&symbol).and_then(Option::as_ref)
    }
}

#[cfg(any(test, feature = "test-support"))]
fn elaborate_form(
    typed: &TypedTrees,
    purpose: source_provenance::DependencyScope,
    entry: SymbolHandle,
    rigid: bool,
    captures: SharedReading,
    publication: terminal_codec::TerminalPublication,
) -> Checked<Elaboration> {
    prepare_form(
        typed,
        purpose,
        entry,
        rigid,
        captures,
        publication,
        worker_budget::current_workers() > 1,
    )
    .and_then(PreparedProgram::into_check_form)
}

fn prepare_form<'source>(
    typed: &'source TypedTrees,
    purpose: source_provenance::DependencyScope,
    entry: SymbolHandle,
    rigid: bool,
    captures: SharedReading,
    publication: terminal_codec::TerminalPublication,
    parallel_machines: bool,
) -> Checked<PreparedProgram<'source>> {
    let mut program = read::Program::with_captures(typed, rigid, purpose, captures);
    program.publication = publication;
    let entry_symbol = entry;
    let entry = program.machine(entry_symbol)?;
    let boundary_requirement_callable = typed
        .owned_conformance_realization(typed.lifetime_declaration_owner(entry_symbol))
        .and_then(|(_, row)| {
            let req_template = typed
                .closed_requirement_application(row.requirement)
                .map_or(row.requirement, |closed| closed.template);
            typed
                .trait_machine_signature(req_template)
                .filter(|(owner, _)| owner.is_boundary)
                .map(|(owner, declared)| {
                    program.witness_boundary_requirement = Some((entry, req_template));
                    typed.trait_requirement_callable_identity_text(owner, declared)
                })
        });
    let mut prepared = finish_reading(
        program,
        Some(entry),
        IdTable::default(),
        None,
        None,
        None,
        parallel_machines,
    )?;
    if let Some(callable_text) = boundary_requirement_callable.filter(|text| !text.is_empty()) {
        let mut identities = std::mem::take(&mut prepared.program.module.identities).into_builder();
        let req_id = identities.intern(&callable_text);
        prepared.program.module.identities = identities.build();
        let machine_callable = prepared
            .program
            .module
            .machine(entry)
            .and_then(|m| m.declaration.as_ref())
            .map_or(terminal_psi::TerminalIdentityIndex::ABSENT, |d| d.callable);
        prepared.program.witness_boundary_candidates.push(
            terminal_psi::ProviderCandidateConformance {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).expect("nonzero"),
                requirement_identity: req_id,
                source_requirement_identity: req_id,
                declaration_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_region_arguments: Vec::new(),
                provider_identity: req_id,
                provider_declaration: terminal_psi::NominalDeclarationIdentity::new(req_id),
                candidate_identity: machine_callable,
                source_candidate_identity: machine_callable,
                source_candidate_package_identity: None,
                candidate: entry,
                signature: terminal_psi::ProviderSignature::empty(),
                refinement: terminal_psi::ProviderRefinement::empty(),
            },
        );
    }
    Ok(prepared)
}
