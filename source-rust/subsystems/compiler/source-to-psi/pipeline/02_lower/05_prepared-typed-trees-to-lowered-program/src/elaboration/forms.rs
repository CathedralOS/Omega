//! Source-form elaboration: whole compilation closures, single-machine
//! closures, generic templates, finite type-family alternatives, and callee
//! operational summaries.

#[cfg(any(test, feature = "test-support"))]
use super::elaborate_source_for;
use super::finish::finish_reading;
#[cfg(any(test, feature = "test-support"))]
use crate::Compilation;
#[cfg(any(test, feature = "test-support"))]
use crate::Elaboration;
use crate::body::Body;
use crate::publication::PreparedProgram;
use crate::read;
use crate::shared::SharedReading;
#[cfg(any(test, feature = "test-support"))]
use crate::shared::shared_reading;
use crate::source_state::TypedTrees;
use arena::IdTable;
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, RefusalSite};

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
        let next = MachineId::new(position as u64).ok_or_else(|| Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: RefusalSite::Machine(diagnostic, Construct::Machine),
            source_span: None,
            detail: "identity overflow".to_owned(),
            obligation: None,
        })?;
        // A row whose signature was refused after it reserved the row has
        // no body to read. Its refusal is already kept.
        if !program.row_is_read(next) {
            if program.collected.is_none() {
                return Err(Refusal {
                    reason: RefusalReason::ForeignIdentity,
                    site: RefusalSite::Machine(diagnostic, Construct::Machine),
                    source_span: None,
                    detail: "a body whose signature was not read".to_owned(),
                    obligation: None,
                });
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
/// proof evidence records carry into it (`crate::checking::reverify_specialization`).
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
    pub all_result_lifetimes_derived_from_inputs: bool,
    pub fixed_inputs_and_full_write_ceiling: bool,
    pub fixed_root_body: Option<MachineId>,
    pub fixed_root_write_frame: Option<Option<Vec<terminal_psi::PortableWriteEntry>>>,
}

#[derive(Default)]
pub(crate) struct CalleeSummaries {
    rows: Vec<((u32, u32), Option<CalleeSummary>)>,
    slots: Vec<Option<usize>>,
    pub(crate) mutable_stubs: Option<std::sync::atomic::AtomicBool>,
}

impl CalleeSummaries {
    const INLINE_LIMIT: usize = 16;

    fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
        (symbol.arena_index(), symbol.generation())
    }

    fn key_hash(key: (u32, u32)) -> usize {
        let arena_bits = u64::from(key.0);
        let generation_bits = u64::from(key.1);
        let mut mixed = arena_bits ^ (generation_bits << 17) ^ (generation_bits >> 11);
        mixed ^= mixed >> 30;
        mixed ^= (mixed & 0xFFFF_FFFF) << 27;
        mixed ^= mixed >> 31;
        mixed as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (row_index, (row_key, _)) in self.rows.iter().enumerate() {
            let mut slot_index = Self::key_hash(*row_key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(row_index);
        }
        self.slots = next_slots;
    }

    fn find_row_index(&self, key: (u32, u32)) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .rows
                .iter()
                .position(|(existing_key, _)| *existing_key == key);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            let row_index = self.slots[slot_index]?;
            if self.rows[row_index].0 == key {
                return Some(row_index);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    pub(crate) fn without_mutable_stubs(&self) -> Self {
        Self {
            rows: self.rows.clone(),
            slots: self.slots.clone(),
            mutable_stubs: None,
        }
    }

    fn merge_summary_slot(slot: &mut Option<CalleeSummary>, mut summary: CalleeSummary) {
        if let Some(known) = slot.as_mut() {
            // Different input precision restricts mutable stubbing only.
            known.fixed_inputs_and_full_write_ceiling &=
                summary.fixed_inputs_and_full_write_ceiling;
            summary.fixed_inputs_and_full_write_ceiling = known.fixed_inputs_and_full_write_ceiling;
            known.all_result_lifetimes_derived_from_inputs &=
                summary.all_result_lifetimes_derived_from_inputs;
            summary.all_result_lifetimes_derived_from_inputs =
                known.all_result_lifetimes_derived_from_inputs;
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
    }

    fn insert_or_update(&mut self, key: (u32, u32), entry: Option<CalleeSummary>) {
        if self.slots.is_empty() {
            if let Some(row_index) = self
                .rows
                .iter()
                .position(|(existing_key, _)| *existing_key == key)
            {
                match entry {
                    Some(summary) => Self::merge_summary_slot(&mut self.rows[row_index].1, summary),
                    None => self.rows[row_index].1 = None,
                }
                return;
            }
            self.rows.push((key, entry));
            if self.rows.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return;
        }
        if (self.rows.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(row_index) => {
                    if self.rows[row_index].0 == key {
                        match entry {
                            Some(summary) => {
                                Self::merge_summary_slot(&mut self.rows[row_index].1, summary)
                            }
                            None => self.rows[row_index].1 = None,
                        }
                        return;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let row_index = self.rows.len();
                    self.rows.push((key, entry));
                    self.slots[slot_index] = Some(row_index);
                    return;
                }
            }
        }
    }

    fn insert_key(&mut self, key: (u32, u32), summary: CalleeSummary) {
        self.insert_or_update(key, Some(summary));
    }

    fn block_key(&mut self, key: (u32, u32)) {
        self.insert_or_update(key, None);
    }

    pub(crate) fn insert(&mut self, symbol: SymbolHandle, summary: CalleeSummary) {
        self.insert_key(Self::symbol_key(symbol), summary);
    }

    pub(crate) fn block(&mut self, symbol: SymbolHandle) {
        self.block_key(Self::symbol_key(symbol));
    }

    pub(crate) fn merge(&mut self, other: Self) {
        if other.rows.is_empty() {
            return;
        }
        if self.rows.is_empty() {
            self.rows = other.rows;
            self.slots = other.slots;
            return;
        }
        for (key, entry) in other.rows {
            self.insert_or_update(key, entry);
        }
    }

    pub(crate) fn get(&self, symbol: SymbolHandle) -> Option<&CalleeSummary> {
        self.get_key(Self::symbol_key(symbol))
    }

    fn get_key(&self, key: (u32, u32)) -> Option<&CalleeSummary> {
        self.find_row_index(key)
            .and_then(|row_index| self.rows[row_index].1.as_ref())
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
    if let Some((_, row)) =
        typed.owned_conformance_realization(typed.lifetime_declaration_owner(entry_symbol))
    {
        let req_template = typed
            .closed_requirement_application(row.requirement)
            .map_or(row.requirement, |closed| closed.template);
        if typed
            .trait_machine_signature(req_template)
            .is_some_and(|(owner, _)| owner.is_boundary)
        {
            program.witness_boundary_requirement = Some((entry, req_template));
        }
    }
    finish_reading(
        program,
        Some(entry),
        IdTable::default(),
        None,
        None,
        None,
        parallel_machines,
    )
}

#[cfg(test)]
mod tests {
    use super::{CalleeSummaries, CalleeSummary};

    fn sample_summary(completes_normally: bool, fixed_inputs: bool) -> CalleeSummary {
        CalleeSummary {
            envelope: crate::publication::reach::SourceEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
            },
            crash_routes: Vec::new(),
            completes_normally,
            all_result_lifetimes_derived_from_inputs: true,
            fixed_inputs_and_full_write_ceiling: fixed_inputs,
            fixed_root_body: None,
            fixed_root_write_frame: None,
        }
    }

    #[test]
    fn callee_summaries_monotonic_tail_block_and_empty_merge() {
        let mut left = CalleeSummaries::default();
        left.insert_key((2, 1), sample_summary(true, true));
        left.insert_key((5, 1), sample_summary(true, true));
        // Inline merge downgrades fixed_inputs while keeping the summary intact.
        left.insert_key((5, 1), sample_summary(true, false));
        assert!(
            left.get_key((5, 1))
                .is_some_and(|s| !s.fixed_inputs_and_full_write_ceiling)
        );
        // Out-of-order insert + block.
        left.insert_key((3, 0), sample_summary(true, true));
        left.block_key((3, 0));
        assert!(left.get_key((3, 0)).is_none());
        // Disagreement clears the slot.
        left.insert_key((5, 1), sample_summary(false, false));
        assert!(left.get_key((5, 1)).is_none());
        assert!(left.slots.is_empty());

        // Merging into an empty table moves rows and slots directly.
        let mut empty = CalleeSummaries::default();
        empty.merge(left);
        assert!(empty.get_key((2, 1)).is_some());
        assert!(empty.get_key((3, 0)).is_none());
        assert!(empty.get_key((5, 1)).is_none());

        // Spill past the 16-entry inline threshold in reverse order and trigger growth.
        for arena_index in (10u32..=90u32).rev() {
            empty.insert_key((arena_index, 1), sample_summary(true, true));
        }
        assert!(!empty.slots.is_empty());
        // Spilled merge downgrades fixed_inputs; spilled block clears; distinct generation stays independent.
        empty.insert_key((42, 1), sample_summary(true, false));
        empty.block_key((43, 1));
        empty.insert_key((42, 2), sample_summary(true, true));

        let cloned = empty.without_mutable_stubs();
        assert!(
            cloned
                .get_key((42, 1))
                .is_some_and(|s| !s.fixed_inputs_and_full_write_ceiling)
        );
        assert!(cloned.get_key((43, 1)).is_none());
        assert!(
            cloned
                .get_key((42, 2))
                .is_some_and(|s| s.fixed_inputs_and_full_write_ceiling)
        );

        let mut right = CalleeSummaries::default();
        right.insert_key((42, 2), sample_summary(true, false));
        right.insert_key((120, 1), sample_summary(true, true));
        empty.merge(right);
        assert!(
            empty
                .get_key((42, 2))
                .is_some_and(|s| !s.fixed_inputs_and_full_write_ceiling)
        );
        assert!(empty.get_key((120, 1)).is_some());
        assert!(empty.get_key((999, 1)).is_none());
    }
}
