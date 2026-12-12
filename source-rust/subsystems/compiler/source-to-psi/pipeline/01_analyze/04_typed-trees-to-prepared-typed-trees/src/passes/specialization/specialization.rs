//! A call such as `relay::<u8>(3u8, 4)` reaches typed preparation naming the
//! generic machine `relay` and carrying `u8` only as written. This pass
//! pairs each static argument with the parameter it is for, and where the
//! arguments are closed it generates the machine the application selects,
//! `relay` with `u8` in place of `T`, and points the call at it.
//!
//! generics.md, "Closed applications and canonical identity": "Substitution
//! is declaration-identity based throughout bodies, contracts, field types,
//! and nested applications." A static argument is therefore bound to its
//! parameter's symbol and replaces that symbol wherever the copied
//! declaration names it; no spelling is compared. One application makes one
//! machine: a second call at the same arguments enters the first call's
//! machine. A generated body is read like any other, so the applications it
//! holds are served in turn (`forward<T>` inside `relay` becomes
//! `forward<u8>` inside `relay` at `u8`).
//!
//! Before copying a body, a selected callable must satisfy its published
//! binder. The lowered-form checker then judges the generic body under that
//! binder and checks the generated calls at the selected declarations.
//!
//! An application this pass does not serve keeps the call as typing left it
//! and records a deferred refusal on the machine holding the call, so only a
//! program that demands that machine is refused. Served today: type
//! parameters given plain named types, implementation parameters given
//! plain named implementations, structural callable parameters given exact
//! named machines, and value parameters given one integer literal or
//! `true`/`false`, on single-state checked bodies with their lexical children
//! ([`copy::template`]). Each child has no independent static telescope. It retains
//! the original enclosing application without capturing runtime values.
//!
//! A value parameter (`value<const Units: u64>`) is bound like the others
//! and is replaced by its literal, landed in the parameter's type, wherever
//! the copied declaration names it. generics.md, "Value binders and const
//! requirements": the value "must be statically known within the compiled
//! specialization". Only a closed scalar is read here: an integer literal,
//! `true` or `false`. Typing has already replaced a calculation over
//! literals, `(8u64 + 9u64)`, by the literal of its value
//! (`crate::source_state::const_integer::closed_literal`); an argument that a machine
//! would have to compute is unserved.
//! Where the parameter is the width of an integer, `u<N>`, the copied type
//! becomes the builtin integer of that width ([`substitution::substitute_widths`]).
//!
//! An implementation parameter (`advance<Selected satisfies Step>`) is bound
//! like a type parameter and differs only in what replaces it. conformances.md,
//! "Implementations are operation records": an implementation is a value
//! holding one selected operation per requirement. generics.md, "Static
//! calls": "Each invocation of a static callable argument becomes a direct
//! selected call after specialization." So in the generated machine a call
//! through the parameter, `Selected::apply(start)`, enters the machine the
//! implementation selected for `apply`, and records which requirement it was
//! written against ([`requirements::Selection`]).
//!
//! Module layout:
//! - [`sites`]: call-site discovery and target inspection.
//! - [`application`]: call-site dispatch, application closing, and nested receipts.
//! - [`requirements`]: requirement-application and callable-parameter binding.
//! - [`copy`]: template validation, fresh symbol allocation, and body copying.
//! - [`substitution`]: width, value, const-expression, record-receiver, and argument substitution.
//! - [`callable_binder`], [`installed_interrupts`], [`named_conformances`], [`mathematical_definitions`],
//!   [`provider_methods`], [`quotients`], [`reflected_fields`], [`type_expressions`]:
//!   specialized pass helpers for each construct kind.

use crate::source_state::TypedTrees;
use crate::source_state::deferred_refusals::DeferredRequest;
use crate::source_state::references::StaticArgumentCall;
use diagnostics::{Diagnostic, PreparationRefusalKind};
use source_text::SourceSpan;
use symbols::SymbolHandle;
use typed_trees::data_applications;
use typed_trees::static_operand_binding::{Identity, Served, Stop, unserved};

#[path = "applications/application.rs"]
mod application;
#[path = "conformances/applied_conformances.rs"]
mod applied_conformances;
#[path = "conformances/callable_binder.rs"]
mod callable_binder;
#[path = "applications/copy.rs"]
mod copy;
mod finite_families;
mod installed_interrupts;
mod mathematical_definitions;
#[path = "conformances/named_conformances.rs"]
mod named_conformances;
#[path = "conformances/provider_methods.rs"]
mod provider_methods;
mod quotients;
#[path = "reflected_fields/reflected_fields.rs"]
mod reflected_fields;
#[path = "conformances/requirements.rs"]
mod requirements;
#[path = "applications/sites.rs"]
mod sites;
#[path = "applications/substitution.rs"]
mod substitution;
#[path = "applications/type_expressions.rs"]
mod type_expressions;

use application::{serve, specialize_application};
#[cfg(test)]
use sites::call_sites;
use sites::{Site, clause_sites, collect_call_sites};

#[cfg(test)]
fn prepare(program: &mut TypedTrees) -> Result<(), Vec<Diagnostic>> {
    prepare_selected(program, &[], None).map(|_| ())
}

pub(crate) fn prepare_selected(
    program: &mut TypedTrees,
    selected: &[crate::SelectedDeclaration],
    demanded: Option<&crate::source_state::references::DeclarationSelection>,
) -> Result<Vec<(prepared_source::EntryApplication, SymbolHandle)>, Vec<Diagnostic>> {
    let original_machines = program.machines().len();
    let first_type = program.type_reference_table.type_reference_count();
    let mut generated = GeneratedMachines::default();
    // Reflection creates one potential callback branch per declared case. Lowering
    // decides which branches exist on the exact applied record. Keep a rejection
    // with its branch, including machines specialized solely for that branch.
    let mut case_branches: Vec<SymbolHandle> = Vec::new();
    let mut roots = Vec::new();
    let mut selected_providers = Vec::new();
    for &selection in selected {
        let result = match selection {
            crate::SelectedDeclaration::Provider(provider) => {
                selected_providers.push(provider);
                named_conformances::prepare_selected(program, provider).map_err(|reason| {
                    (
                        "provider",
                        PreparationRefusalKind::SelectedProviderPreparationFailed,
                        reason,
                    )
                })
            }
            crate::SelectedDeclaration::MachineApplication(root) => {
                close_entry(program, root, &mut generated)
                    .map(|machine| roots.push((root, machine)))
                    .map_err(|reason| {
                        (
                            "entry application",
                            PreparationRefusalKind::SelectedEntryPreparationFailed,
                            reason,
                        )
                    })
            }
        };
        result.map_err(|(kind, refusal_kind, reason)| {
            let detail = match reason {
                Stop::Unserved(reason) => reason.into_owned(),
                Stop::Rejected(reason) => reason,
                Stop::Defect(reason) => reason.to_owned(),
            };
            vec![
                Diagnostic::error(format!("cannot prepare the selected {kind}: {detail}"))
                    .with_refusal_kind(refusal_kind),
            ]
        })?;
    }
    // Prepare closed applied generic implementations passed to implementation
    // binders in trait parent edges and conformance headers before visiting
    // machines so their specialized member bodies are lowered in turn.
    // Unserved arguments (such as named constants awaiting Round-1 evaluation)
    // are deferred on their owning declaration via `report_static_request`.
    named_conformances::prepare_applied_implementation_arguments(program)?;
    // Each closed quotient application selects its relation and conformance
    // first, so the rows generated for it are visited in turn below.
    quotients::close(program, &mut generated);
    applied_conformances::close_declared_applications(program, &mut generated).map_err(
        |reason| {
            let detail = match reason {
                Stop::Unserved(reason) => reason.into_owned(),
                Stop::Rejected(reason) => reason,
                Stop::Defect(reason) => reason.to_owned(),
            };
            vec![
                Diagnostic::error(format!(
                    "cannot prepare applied implementation argument: {detail}"
                ))
                .with_refusal_kind(PreparationRefusalKind::SelectedProviderPreparationFailed),
            ]
        },
    )?;
    let mut captures = crate::source_state::NamedConformanceCaptureIndex::new(program);
    let mut index = SpecializationIndex::new(program);
    for (holder, site) in type_expressions::call_sites(program) {
        if demanded.is_some_and(|d| !d.contains(holder)) {
            continue;
        }
        let holder_in_generic_conformance = index.holder_in_generic_conformance(program, holder);
        prepare_site(
            program,
            holder,
            site,
            &mut generated,
            &mut captures,
            &mut index,
            holder_in_generic_conformance,
            true,
        )?;
    }
    for (holder, site) in sites::const_finite_family_sites(program) {
        if demanded.is_some_and(|d| !d.contains(holder)) {
            continue;
        }
        let holder_in_generic_conformance = index.holder_in_generic_conformance(program, holder);
        prepare_site(
            program,
            holder,
            site,
            &mut generated,
            &mut captures,
            &mut index,
            holder_in_generic_conformance,
            false,
        )?;
    }
    // A generated machine is appended to the machines and read in its turn.
    let mut selected_methods = provider_methods::SelectedMethods::new(program, &selected_providers);
    let mut sites = Vec::new();
    let mut position = 0;
    loop {
        if position == program.machines().len() {
            let before = program.machines().len();
            selected_methods.prepare_applications(program, &mut generated)?;
            if program.machines().len() != before {
                index.mark_closed_requirements_dirty();
            }
            if position == program.machines().len() {
                break;
            }
        }
        if program.machines()[position].body_status
            == crate::source_state::machine::MachineBodyStatus::Deferred
        {
            position += 1;
            continue;
        }
        let holder = program.machines()[position].symbol;
        if position < original_machines && demanded.is_some_and(|d| !d.contains(holder)) {
            position += 1;
            continue;
        }
        let conditional = program.machines()[position].purpose
            == crate::source_state::machine::MachinePurpose::ActiveCaseBranch
            || case_branches
                .binary_search_by_key(&symbol_order(holder), |&symbol| symbol_order(symbol))
                .is_ok();
        let holder_in_generic_conformance = index.holder_in_generic_conformance(program, holder);
        let first_child = program.machines().len();
        if let Err((stop, span)) =
            reflected_fields::elaborate(program, position, &index.reflection_targets)
        {
            report_static_request(program, holder, stop, span, conditional)?;
        }
        sites.clear();
        match mathematical_definitions::close(
            program,
            position,
            index.has_generic_definitions,
            &mut generated.definitions,
        ) {
            Ok(formulas) => {
                for formula in formulas {
                    clause_sites(program, formula, &mut sites);
                }
            }
            Err((stop, span)) => report_static_request(program, holder, stop, span, false)?,
        }
        collect_call_sites(program, position, &mut sites);
        for site in sites.drain(..) {
            prepare_site(
                program,
                holder,
                site,
                &mut generated,
                &mut captures,
                &mut index,
                holder_in_generic_conformance,
                conditional,
            )?;
        }
        if conditional {
            let machines = program.machines();
            if first_child < machines.len() {
                let prev_len = case_branches.len();
                case_branches
                    .extend((first_child..machines.len()).map(|index| machines[index].symbol));
                if !case_branches[prev_len.saturating_sub(1)..]
                    .windows(2)
                    .all(|pair| symbol_order(pair[0]) < symbol_order(pair[1]))
                {
                    case_branches.sort_unstable_by_key(|&symbol| symbol_order(symbol));
                    case_branches.dedup();
                }
            }
        }
        position += 1;
    }
    finite_families::lower_all(program).map_err(|reason| {
        let detail = match reason {
            Stop::Unserved(reason) => reason.into_owned(),
            Stop::Rejected(reason) => reason,
            Stop::Defect(reason) => reason.to_owned(),
        };
        vec![
            Diagnostic::error(format!(
                "cannot prepare finite-family callable contracts: {detail}"
            ))
            .with_refusal_kind(PreparationRefusalKind::SelectedEntryPreparationFailed),
        ]
    })?;
    // Selected callback headers also create substituted types before copying
    // a body. Form their data views along with every other new type from this
    // pass, so later readers see the same exact application and field types.
    if program.type_reference_table.type_reference_count() > first_type {
        data_applications::prepare_from(program, first_type).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(PreparationRefusalKind::DataApplicationPreparationFailed),
            ]
        })?;
    }
    Ok(roots)
}

#[allow(clippy::too_many_arguments)]
fn prepare_site(
    program: &mut TypedTrees,
    holder: SymbolHandle,
    site: Site,
    generated: &mut GeneratedMachines,
    captures: &mut crate::source_state::NamedConformanceCaptureIndex,
    index: &mut SpecializationIndex,
    holder_in_generic_conformance: bool,
    conditional: bool,
) -> Result<(), Vec<Diagnostic>> {
    let served = named_conformances::serve(
        program,
        holder,
        site,
        captures,
        generated,
        index,
        holder_in_generic_conformance,
    )
    .and_then(|handled| {
        if handled {
            Ok(())
        } else {
            serve(program, site, generated, index)
        }
    })
    .and_then(|()| {
        let before = program.machines().len();
        let res = application::prepare_native_code_layout(program, holder, site, generated);
        if program.machines().len() != before {
            index.mark_closed_requirements_dirty();
        }
        res
    })
    .and_then(|()| {
        let Some(call) = site.call(program) else {
            return Ok(());
        };
        let dispatch = match call {
            StaticArgumentCall::Expression(_, call) => call.static_requirement_dispatch.clone(),
            StaticArgumentCall::Statement(call) => call.static_requirement_dispatch.clone(),
        };
        let Some(dispatch) = dispatch else {
            return Ok(());
        };
        let application = call.application();
        let original = call.registration_operation(program);
        program
            .prepare_selected_requirement_application(application, &dispatch, original)
            .map_err(unserved)
    });
    if let Err(stop) = served {
        let span = site.source_span(program);
        report_static_request(program, holder, stop, span, conditional)?;
    }
    Ok(())
}

/// Incremental call-target index maintained during `prepare_selected`.
///
/// Mutating `TypedTrees` while preparing bodyless applications or generating
/// specialized machines bumps arena revisions and invalidates `TypedTrees`'s
/// whole-program lazy indexes (`RequirementApplicationIndex`, `CallTargetIndex`,
/// `StatePositionIndex`, `TypeParameterIndex`). Indexing dense symbol slots in
/// a flat table avoids rebuilding whole-program indexes on every ordinary call
/// site without hashing per lookup.
struct SpecializationIndex {
    machines_scanned: usize,
    symbol_flags: Vec<(u32, u8)>,
    closed_requirement_slots: Vec<usize>,
    closed_requirements_dirty: bool,
    closed_requirements_revision: u64,
    has_generic_conformances: bool,
    reflection_targets: reflected_fields::ReflectionTargets,
    has_generic_definitions: bool,
}

const FLAG_BODYLESS_MACHINE: u8 = 1 << 0;
const FLAG_PROOF_PARAM_MACHINE: u8 = 1 << 1;
const FLAG_STATIC_MACHINE_CONTRACT: u8 = 1 << 2;
const FLAG_TRAIT_SIGNATURE: u8 = 1 << 3;
const FLAG_CLOSED_REQUIREMENT: u8 = 1 << 4;

impl SpecializationIndex {
    fn set_flag(
        symbol_flags: &mut Vec<(u32, u8)>,
        symbol: SymbolHandle,
        flag: u8,
    ) -> Option<usize> {
        if !symbol.is_valid() {
            return None;
        }
        let slot = symbol.arena_index() as usize;
        if slot >= symbol_flags.len() {
            symbol_flags.resize(slot + 1, (0, 0));
        }
        let entry = &mut symbol_flags[slot];
        if entry.0 != symbol.generation() {
            *entry = (symbol.generation(), flag);
        } else {
            entry.1 |= flag;
        }
        Some(slot)
    }

    fn has_flag(&self, symbol: SymbolHandle, flag: u8) -> bool {
        symbol.is_valid()
            && self
                .symbol_flags
                .get(symbol.arena_index() as usize)
                .is_some_and(|&(generation, bits)| {
                    generation == symbol.generation() && (bits & flag) != 0
                })
    }

    fn new(program: &TypedTrees) -> Self {
        use crate::source_state::data::TypeParameterKind;

        let mut symbol_flags = Vec::with_capacity(program.symbols.symbols().nodes().len());
        for trait_def in program.traits() {
            for param in program.trait_type_parameters(trait_def) {
                if matches!(param.kind, TypeParameterKind::Machine { .. }) {
                    Self::set_flag(
                        &mut symbol_flags,
                        param.symbol,
                        FLAG_STATIC_MACHINE_CONTRACT,
                    );
                }
            }
            for signature in program.trait_machine_signatures(trait_def) {
                Self::set_flag(&mut symbol_flags, signature.symbol, FLAG_TRAIT_SIGNATURE);
                for param in program.state_signature_type_parameters(signature) {
                    if matches!(param.kind, TypeParameterKind::Machine { .. }) {
                        Self::set_flag(
                            &mut symbol_flags,
                            param.symbol,
                            FLAG_STATIC_MACHINE_CONTRACT,
                        );
                    }
                }
            }
            for clause in &trait_def.refinement_clauses {
                Self::set_flag(
                    &mut symbol_flags,
                    clause.signature.symbol,
                    FLAG_TRAIT_SIGNATURE,
                );
                for param in program.state_signature_type_parameters(&clause.signature) {
                    if matches!(param.kind, TypeParameterKind::Machine { .. }) {
                        Self::set_flag(
                            &mut symbol_flags,
                            param.symbol,
                            FLAG_STATIC_MACHINE_CONTRACT,
                        );
                    }
                }
            }
        }
        for data in program.data_definitions() {
            for param in program.data_type_parameters(data) {
                if matches!(param.kind, TypeParameterKind::Machine { .. }) {
                    Self::set_flag(
                        &mut symbol_flags,
                        param.symbol,
                        FLAG_STATIC_MACHINE_CONTRACT,
                    );
                }
            }
        }
        let mut has_generic_conformances = false;
        for conformance in program.conformances() {
            if !conformance.type_parameters.is_empty() {
                has_generic_conformances = true;
            }
            for param in program.conformance_type_parameters(conformance) {
                if matches!(param.kind, TypeParameterKind::Machine { .. }) {
                    Self::set_flag(
                        &mut symbol_flags,
                        param.symbol,
                        FLAG_STATIC_MACHINE_CONTRACT,
                    );
                }
            }
        }
        let closed_requirements = program.closed_requirement_applications();
        let mut closed_requirement_slots = Vec::with_capacity(closed_requirements.size_hint().0);
        for closed in closed_requirements {
            if let Some(slot) = Self::set_flag(
                &mut symbol_flags,
                closed.signature.symbol,
                FLAG_CLOSED_REQUIREMENT,
            ) {
                closed_requirement_slots.push(slot);
            }
        }
        let reflection_targets = reflected_fields::ReflectionTargets::collect(program);
        let has_generic_definitions = program
            .mathematical_definitions()
            .iter()
            .any(|definition| !definition.binders.is_empty());

        let mut index = Self {
            machines_scanned: 0,
            symbol_flags,
            closed_requirement_slots,
            closed_requirements_dirty: false,
            closed_requirements_revision: program.applied_callable_signatures_revision(),
            has_generic_conformances,
            reflection_targets,
            has_generic_definitions,
        };
        index.sync_machines(program);
        index
    }

    fn sync_machines(&mut self, program: &TypedTrees) {
        use crate::source_state::data::TypeParameterKind;

        let machines = program.machines();
        if self.machines_scanned == machines.len() {
            return;
        }
        for position in self.machines_scanned..machines.len() {
            let machine = &machines[position];
            if machine.has_bodyless_signature() {
                Self::set_flag(
                    &mut self.symbol_flags,
                    machine.symbol,
                    FLAG_BODYLESS_MACHINE,
                );
            }
            for param in program.machine_type_parameters(machine) {
                match param.kind {
                    TypeParameterKind::Proof { .. } => {
                        Self::set_flag(
                            &mut self.symbol_flags,
                            machine.symbol,
                            FLAG_PROOF_PARAM_MACHINE,
                        );
                    }
                    TypeParameterKind::Machine { .. } => {
                        Self::set_flag(
                            &mut self.symbol_flags,
                            param.symbol,
                            FLAG_STATIC_MACHINE_CONTRACT,
                        );
                    }
                    _ => {}
                }
            }
        }
        self.machines_scanned = machines.len();
    }

    fn refresh_closed_requirements(&mut self, program: &TypedTrees) {
        if !self.closed_requirements_dirty {
            return;
        }
        self.closed_requirements_dirty = false;
        let current_revision = program.applied_callable_signatures_revision();
        if current_revision == self.closed_requirements_revision {
            return;
        }
        self.closed_requirements_revision = current_revision;
        for slot in self.closed_requirement_slots.drain(..) {
            if let Some(entry) = self.symbol_flags.get_mut(slot) {
                entry.1 &= !FLAG_CLOSED_REQUIREMENT;
            }
        }
        for closed in program.closed_requirement_applications() {
            if let Some(slot) = Self::set_flag(
                &mut self.symbol_flags,
                closed.signature.symbol,
                FLAG_CLOSED_REQUIREMENT,
            ) {
                self.closed_requirement_slots.push(slot);
            }
        }
    }

    pub(super) fn mark_closed_requirements_dirty(&mut self) {
        self.closed_requirements_dirty = true;
    }

    pub(super) fn is_bodyless_machine(
        &mut self,
        program: &TypedTrees,
        machine: SymbolHandle,
    ) -> bool {
        self.sync_machines(program);
        self.has_flag(machine, FLAG_BODYLESS_MACHINE)
    }

    pub(super) fn has_proof_parameter(
        &mut self,
        program: &TypedTrees,
        machine: SymbolHandle,
    ) -> bool {
        self.sync_machines(program);
        self.has_flag(machine, FLAG_PROOF_PARAM_MACHINE)
    }

    pub(super) fn is_static_machine_contract(
        &mut self,
        program: &TypedTrees,
        symbol: SymbolHandle,
    ) -> bool {
        self.sync_machines(program);
        self.has_flag(symbol, FLAG_STATIC_MACHINE_CONTRACT)
    }

    pub(super) fn is_closed_requirement(
        &mut self,
        program: &TypedTrees,
        symbol: SymbolHandle,
    ) -> bool {
        self.refresh_closed_requirements(program);
        self.has_flag(symbol, FLAG_CLOSED_REQUIREMENT)
    }

    pub(super) fn is_trait_or_closed_requirement(
        &mut self,
        program: &TypedTrees,
        symbol: SymbolHandle,
    ) -> bool {
        if self.has_flag(symbol, FLAG_TRAIT_SIGNATURE) {
            return true;
        }
        self.refresh_closed_requirements(program);
        self.has_flag(symbol, FLAG_CLOSED_REQUIREMENT)
    }

    fn holder_in_generic_conformance(&self, program: &TypedTrees, holder: SymbolHandle) -> bool {
        if !self.has_generic_conformances {
            return false;
        }
        if !holder.is_valid() || !program.symbols.symbols().nodes().is_valid(holder) {
            return false;
        }
        let owner = if program.symbols.get(holder).kind == symbols::SymbolKind::Machine {
            holder
        } else {
            let Some(machine) = program.machine_by_own_or_state_symbol(holder) else {
                return false;
            };
            machine.symbol
        };
        let authored = program.lifetime_declaration_owner(owner);
        program
            .enclosing_source_conformance(authored)
            .is_some_and(|implementation| !implementation.type_parameters.is_empty())
    }
}

/// A rejected reflection branch is diagnosed when lowering demands that branch.
fn report_static_request(
    program: &mut TypedTrees,
    holder: SymbolHandle,
    stop: Stop,
    span: SourceSpan,
    defer_rejection: bool,
) -> Result<(), Vec<Diagnostic>> {
    let (request, detail) = match stop {
        Stop::Unserved(detail) => (DeferredRequest::StaticApplication, detail),
        Stop::Rejected(message) if defer_rejection => {
            (DeferredRequest::InvalidStaticApplication, message.into())
        }
        Stop::Rejected(message) => {
            return Err(vec![
                Diagnostic::error(message)
                    .with_refusal_kind(PreparationRefusalKind::StaticApplicationRejected)
                    .with_source_span(span),
            ]);
        }
        Stop::Defect(message) => {
            return Err(vec![Diagnostic::error(message).with_refusal_kind(
                PreparationRefusalKind::StaticApplicationDefect,
            )]);
        }
    };
    program.record_deferred_refusal_with_detail(holder, request, span, detail);
    Ok(())
}

/// Enter the same specialization as an ordinary call without inventing a call
/// site in the authored body. The product later checks the closed entry shape.
fn close_entry(
    program: &mut TypedTrees,
    root: prepared_source::EntryApplication,
    generated: &mut GeneratedMachines,
) -> Served<SymbolHandle> {
    let application = root.in_source(program).ok_or(unserved(
        "the selected static application belongs to another typed source or is missing",
    ))?;
    let row = program
        .expression_table
        .static_machine_application(application);
    if !program
        .symbols
        .symbols()
        .nodes()
        .is_valid(row.lexical_owner)
    {
        return Err(unserved(
            "the selected entry application lost its supplying source scope",
        ));
    }
    let callee = row.registration_operation;
    let machine = program
        .machine_by_symbol(callee)
        .filter(|machine| machine.body_is_present)
        .ok_or(unserved(
            "the selected entry application has no ordinary machine body",
        ))?;
    if machine.type_parameters.is_empty() && machine.conformance_bounds.is_empty() {
        return Err(unserved(
            "the selected entry application must supply every declared static parameter",
        ));
    }
    let parameters = program.machine_callable_parameters(machine);
    let arg_slice = program
        .expression_table
        .static_machine_application_arguments(application);
    if parameters.len() != arg_slice.len() {
        return Err(unserved(
            "the selected entry application must supply every declared static parameter",
        ));
    }
    let mut arguments = arg_slice.to_vec();
    specialize_application(
        program,
        callee,
        &parameters,
        application,
        &mut arguments,
        generated,
    )?
    .map(|(machine, _)| machine)
    .ok_or(unserved(
        "the selected entry application must have a closed executable specialization",
    ))
}

#[derive(PartialEq, Eq)]
struct ApplicationKey {
    template: (u32, u32),
    // Each selected body implements the contract of one closed public method.
    requirement: Option<(u32, u32)>,
    arguments: Vec<Identity>,
}

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

#[inline]
fn mix_u32(mut hash: u64, value: u32) -> u64 {
    hash ^= u64::from(value);
    hash.wrapping_mul(FNV_PRIME)
}

#[inline]
fn mix_bytes(mut hash: u64, bytes: &[u8]) -> u64 {
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash
}

fn hash_application_parts<'a>(
    template: (u32, u32),
    requirement: Option<(u32, u32)>,
    arguments: impl ExactSizeIterator<Item = &'a Identity>,
) -> u64 {
    let mut hash = FNV_OFFSET_BASIS;
    hash = mix_u32(hash, template.0);
    hash = mix_u32(hash, template.1);
    match requirement {
        None => hash = mix_u32(hash, 0),
        Some((a, b)) => {
            hash = mix_u32(hash, 1);
            hash = mix_u32(hash, a);
            hash = mix_u32(hash, b);
        }
    }
    hash = mix_u32(hash, arguments.len() as u32);
    for arg in arguments {
        match arg {
            Identity::Type(id) => {
                hash = mix_u32(hash, 1);
                hash = mix_u32(hash, id.storage_index().map_or(0, |slot| slot as u32 + 1));
            }
            Identity::Declaration(symbol) => {
                let (a, b) = symbol_order(*symbol);
                hash = mix_u32(hash, 2);
                hash = mix_u32(hash, a);
                hash = mix_u32(hash, b);
            }
            Identity::BoundCallable {
                machine,
                requirement,
                trait_arguments,
            } => {
                let (ma, mb) = symbol_order(*machine);
                let (ra, rb) = symbol_order(*requirement);
                hash = mix_u32(hash, 3);
                hash = mix_u32(hash, ma);
                hash = mix_u32(hash, mb);
                hash = mix_u32(hash, ra);
                hash = mix_u32(hash, rb);
                hash = mix_u32(hash, trait_arguments.len() as u32);
                for id in trait_arguments {
                    hash = mix_u32(hash, id.storage_index().map_or(0, |slot| slot as u32 + 1));
                }
            }
            Identity::Scalar(text) => {
                hash = mix_u32(hash, 4);
                hash = mix_u32(hash, text.len() as u32);
                hash = mix_bytes(hash, text.as_bytes());
            }
            Identity::Value(text) => {
                hash = mix_u32(hash, 5);
                hash = mix_u32(hash, text.len() as u32);
                hash = mix_bytes(hash, text.as_bytes());
            }
            Identity::RuntimeValue(id) => {
                hash = mix_u32(hash, 6);
                hash = mix_u32(hash, id.storage_index().map_or(0, |slot| slot as u32 + 1));
            }
        }
    }
    hash
}

#[cfg(test)]
fn hash_application_key(key: &ApplicationKey) -> u64 {
    hash_application_parts(key.template, key.requirement, key.arguments.iter())
}

struct ApplicationIndex<V> {
    entries: Vec<(u64, ApplicationKey, V)>,
    buckets: Vec<u32>,
}

impl<V> Default for ApplicationIndex<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<V> ApplicationIndex<V> {
    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[cfg(test)]
    fn find(&self, hash: u64, key: &ApplicationKey) -> Option<usize> {
        self.find_by_parts(hash, key.template, key.requirement, key.arguments.iter())
    }

    fn find_by_parts<'a>(
        &self,
        hash: u64,
        template: (u32, u32),
        requirement: Option<(u32, u32)>,
        arguments: impl ExactSizeIterator<Item = &'a Identity> + Clone,
    ) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == u32::MAX {
                return None;
            }
            let index = entry as usize;
            let (entry_hash, entry_key, _) = &self.entries[index];
            if *entry_hash == hash
                && entry_key.template == template
                && entry_key.requirement == requirement
                && entry_key.arguments.len() == arguments.len()
                && entry_key.arguments.iter().eq(arguments.clone())
            {
                return Some(index);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, hash: u64, key: ApplicationKey, value: V) -> usize {
        if (self.entries.len() + 1) * 10 > self.buckets.len() * 7 {
            let new_len = if self.buckets.is_empty() {
                16
            } else {
                self.buckets.len() * 2
            };
            self.buckets.clear();
            self.buckets.resize(new_len, u32::MAX);
            let mask = new_len - 1;
            for (index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
                let mut slot = (*entry_hash as usize) & mask;
                while self.buckets[slot] != u32::MAX {
                    slot = (slot + 1) & mask;
                }
                self.buckets[slot] = index as u32;
            }
        }
        let index = self.entries.len();
        self.entries.push((hash, key, value));
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.buckets[slot] != u32::MAX {
            slot = (slot + 1) & mask;
        }
        self.buckets[slot] = index as u32;
        index
    }
}

struct Generated {
    machine: SymbolHandle,
    state: SymbolHandle,
}

/// A closed application generates its machine on first use. The program records
/// machines in that encounter order. This lookup only answers repeated calls.
#[derive(Default)]
struct GeneratedMachines {
    definitions: mathematical_definitions::GeneratedDefinitions,
    applications: ApplicationIndex<Generated>,
    conformances: ApplicationIndex<SymbolHandle>,
}

impl GeneratedMachines {
    #[cfg(test)]
    fn get_or_generate(
        &mut self,
        template: SymbolHandle,
        requirement: Option<SymbolHandle>,
        arguments: Vec<Identity>,
        generate: impl FnOnce() -> Served<Generated>,
    ) -> Served<&Generated> {
        let key = ApplicationKey {
            template: symbol_order(template),
            requirement: requirement.map(symbol_order),
            arguments,
        };
        let hash = hash_application_key(&key);
        let index = match self.applications.find(hash, &key) {
            Some(index) => index,
            None => {
                let generated = generate()?;
                self.applications.insert(hash, key, generated)
            }
        };
        Ok(&self.applications.entries[index].2)
    }

    fn get_or_generate_operands(
        &mut self,
        template: SymbolHandle,
        requirement: Option<SymbolHandle>,
        operands: &[typed_trees::static_operand_binding::Operand],
        generate: impl FnOnce() -> Served<Generated>,
    ) -> Served<&Generated> {
        let template_order = symbol_order(template);
        let requirement_order = requirement.map(symbol_order);
        let identities = operands.iter().map(|operand| &operand.identity);
        let hash = hash_application_parts(template_order, requirement_order, identities.clone());
        let index = match self.applications.find_by_parts(
            hash,
            template_order,
            requirement_order,
            identities,
        ) {
            Some(index) => index,
            None => {
                let generated = generate()?;
                let key = ApplicationKey {
                    template: template_order,
                    requirement: requirement_order,
                    arguments: operands
                        .iter()
                        .map(|operand| operand.identity.clone())
                        .collect(),
                };
                self.applications.insert(hash, key, generated)
            }
        };
        Ok(&self.applications.entries[index].2)
    }

    fn get_or_generate_conformance(
        &mut self,
        template: SymbolHandle,
        operands: &[typed_trees::static_operand_binding::Operand],
        generate: impl FnOnce(
            &mut mathematical_definitions::GeneratedDefinitions,
        ) -> Served<SymbolHandle>,
    ) -> Served<SymbolHandle> {
        let template_order = symbol_order(template);
        let identities = operands.iter().map(|operand| &operand.identity);
        let hash = hash_application_parts(template_order, None, identities.clone());
        if let Some(index) = self
            .conformances
            .find_by_parts(hash, template_order, None, identities)
        {
            return Ok(self.conformances.entries[index].2);
        }
        let generated = generate(&mut self.definitions)?;
        let key = ApplicationKey {
            template: template_order,
            requirement: None,
            arguments: operands
                .iter()
                .map(|operand| operand.identity.clone())
                .collect(),
        };
        self.conformances.insert(hash, key, generated);
        Ok(generated)
    }
}

/// A total order on symbols for sorted lookups: by arena slot, then by
/// generation, exactly the parts symbol equality compares.
fn symbol_order(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

#[cfg(test)]
#[path = "tests/tests.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/implementation_tests.rs"]
mod implementation_tests;

#[cfg(test)]
#[path = "tests/lifetime_tests.rs"]
mod lifetime_tests;

#[cfg(test)]
mod index_tests {
    use super::*;

    #[test]
    fn specialization_index_flags_isolate_generations_and_ignore_invalid_handles() {
        let mut symbol_flags = Vec::new();
        assert_eq!(
            SpecializationIndex::set_flag(
                &mut symbol_flags,
                SymbolHandle::invalid(),
                FLAG_TRAIT_SIGNATURE,
            ),
            None
        );

        let generation_one = SymbolHandle::from_parts(3, 1);
        let generation_two = SymbolHandle::from_parts(3, 2);
        assert_eq!(
            SpecializationIndex::set_flag(&mut symbol_flags, generation_one, FLAG_BODYLESS_MACHINE),
            Some(3)
        );
        assert_eq!(
            SpecializationIndex::set_flag(
                &mut symbol_flags,
                generation_one,
                FLAG_PROOF_PARAM_MACHINE,
            ),
            Some(3)
        );
        assert_eq!(
            symbol_flags[3],
            (1, FLAG_BODYLESS_MACHINE | FLAG_PROOF_PARAM_MACHINE)
        );

        // A newer generation reusing the same arena slot replaces stale bits cleanly.
        assert_eq!(
            SpecializationIndex::set_flag(
                &mut symbol_flags,
                generation_two,
                FLAG_CLOSED_REQUIREMENT,
            ),
            Some(3)
        );
        assert_eq!(symbol_flags[3], (2, FLAG_CLOSED_REQUIREMENT));
    }

    #[test]
    fn application_index_handles_hash_collisions_and_load_factor_rehash() {
        let mut table: ApplicationIndex<u32> = ApplicationIndex::default();
        assert!(table.is_empty());

        let first_key = ApplicationKey {
            template: (1, 1),
            requirement: None,
            arguments: vec![Identity::Scalar("alpha".into())],
        };
        let colliding_key = ApplicationKey {
            template: (1, 1),
            requirement: Some((2, 1)),
            arguments: vec![Identity::Value("alpha".into())],
        };
        assert_ne!(
            hash_application_key(&first_key),
            hash_application_key(&colliding_key)
        );

        // Force both distinct keys to share the exact same hash to exercise linear probing.
        let forced_hash = 0x1234_5678_9abc_def0;
        let first_entry = table.insert(forced_hash, first_key, 100);
        let second_entry = table.insert(forced_hash, colliding_key, 200);
        assert_eq!(first_entry, 0);
        assert_eq!(second_entry, 1);
        assert_eq!(table.buckets.len(), 16);

        // Insert enough additional entries to trigger growth past 16 buckets (70% load factor).
        for entry_number in 2u32..20u32 {
            let key = ApplicationKey {
                template: (entry_number, 1),
                requirement: None,
                arguments: vec![Identity::Declaration(SymbolHandle::from_parts(
                    entry_number + 10,
                    1,
                ))],
            };
            let hash = hash_application_key(&key);
            let inserted = table.insert(hash, key, entry_number * 10);
            assert_eq!(inserted, entry_number as usize);
        }
        assert!(table.buckets.len() >= 32);

        // Verify both forced-collision entries and post-rehash entries remain lookup-exact.
        let lookup_first = ApplicationKey {
            template: (1, 1),
            requirement: None,
            arguments: vec![Identity::Scalar("alpha".into())],
        };
        let lookup_second = ApplicationKey {
            template: (1, 1),
            requirement: Some((2, 1)),
            arguments: vec![Identity::Value("alpha".into())],
        };
        assert_eq!(table.find(forced_hash, &lookup_first), Some(0));
        assert_eq!(table.find(forced_hash, &lookup_second), Some(1));
        for entry_number in 2u32..20u32 {
            let key = ApplicationKey {
                template: (entry_number, 1),
                requirement: None,
                arguments: vec![Identity::Declaration(SymbolHandle::from_parts(
                    entry_number + 10,
                    1,
                ))],
            };
            let hash = hash_application_key(&key);
            let found = table.find(hash, &key);
            assert_eq!(found, Some(entry_number as usize));
            assert_eq!(table.entries[found.unwrap()].2, entry_number * 10);
        }
    }
}
