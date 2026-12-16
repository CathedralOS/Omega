//! Build the complete checking input while typed source is still available.
//! Generic dependency discovery, conformance proofs, and source mapping happen
//! here; stage 06 only checks the emitted modules and relationships.

mod source_roster;

pub use source_roster::LoweredRosterClosure;

use crate::publication::identity as foreign;
use crate::source_state::TypedTrees;
use diagnostics::Diagnostic;
use lowered_source_publication::issuer::LOWERING;
use lowered_source_publication::source_roster::SourceCompilationRoster;
use lowered_source_publication::{Compilation, LoweredSourcePublication, PublicationSource};
use prepared_source::PreparedTypedTrees;
use symbols::SymbolHandle;
use terminal_check_tables::RootPurpose;
use terminal_check_tables::compilation::{GenericForms, PreparedCompilation, TerminalCompilation};

mod sealed {
    pub trait Sealed {}
}

/// A lowering request accepted by Stage 05's single entry point [`lower`].
pub trait LoweringRequest: sealed::Sealed {
    type Output;

    #[doc(hidden)]
    fn lower(self) -> Result<Self::Output, Vec<Diagnostic>>;
}

/// Lower one explicit compilation (a Build or selected invocation) directly
/// into a source-bound terminal publication.
pub struct CompilationLowering<'a> {
    pub owner: PreparedTypedTrees,
    pub compilation: Compilation<'a>,
    pub publication: terminal_codec::TerminalPublication,
}

/// Lower a Product roster directly into a complete source-bound terminal
/// publication.
pub struct RosterLowering {
    pub owner: PreparedTypedTrees,
    pub roster: SourceCompilationRoster,
}

/// Lower a Product roster with conservative mutable callee stubs kept on every
/// conformance witness except `concrete_witnesses` (0-based witness indices).
/// Unstubbed witnesses are lowered sequentially to keep peak memory bounded.
pub struct RosterConcreteWitnessLowering {
    pub owner: PreparedTypedTrees,
    pub roster: SourceCompilationRoster,
    pub concrete_witnesses: Vec<usize>,
}

/// Lower only a Product roster's closure so provider resolution can inspect
/// it before deciding whether to complete or retry.
pub struct RosterClosureLowering<'source> {
    pub owner: &'source PreparedTypedTrees,
    pub roster: SourceCompilationRoster,
}

/// Lower a compilation while pruning unreachable `SourceOrigin::Toolchain`
/// declarations outside `demanded`.
pub struct DemandedCompilationLowering<'a> {
    pub owner: PreparedTypedTrees,
    pub compilation: Compilation<'a>,
    pub publication: terminal_codec::TerminalPublication,
    pub demanded: std::sync::Arc<crate::source_state::references::DeclarationSelection>,
}

/// Lower a Product roster while pruning unreachable `SourceOrigin::Toolchain`
/// declarations outside `demanded`.
pub struct DemandedRosterLowering {
    pub owner: PreparedTypedTrees,
    pub roster: SourceCompilationRoster,
    pub demanded: std::sync::Arc<crate::source_state::references::DeclarationSelection>,
}

/// Lower only a Product roster's closure while pruning unreachable
/// `SourceOrigin::Toolchain` declarations outside `demanded`.
pub struct DemandedRosterClosureLowering<'source> {
    pub owner: &'source PreparedTypedTrees,
    pub roster: SourceCompilationRoster,
    pub demanded: std::sync::Arc<crate::source_state::references::DeclarationSelection>,
}

impl sealed::Sealed for CompilationLowering<'_> {}
impl LoweringRequest for CompilationLowering<'_> {
    type Output = LoweredSourcePublication;

    fn lower(self) -> Result<Self::Output, Vec<Diagnostic>> {
        let prepared = prepare_compilation(&self.owner, self.compilation, self.publication)?;
        Ok(bind_source(self.owner, self.publication, prepared, None))
    }
}

impl sealed::Sealed for RosterLowering {}
impl LoweringRequest for RosterLowering {
    type Output = LoweredSourcePublication;

    fn lower(self) -> Result<Self::Output, Vec<Diagnostic>> {
        source_roster::lower_roster(self.roster, self.owner)
    }
}

impl sealed::Sealed for RosterConcreteWitnessLowering {}
impl LoweringRequest for RosterConcreteWitnessLowering {
    type Output = LoweredSourcePublication;

    fn lower(self) -> Result<Self::Output, Vec<Diagnostic>> {
        source_roster::lower_roster_concrete_witnesses(
            self.roster,
            self.owner,
            &self.concrete_witnesses,
        )
    }
}

impl sealed::Sealed for RosterClosureLowering<'_> {}
impl<'source> LoweringRequest for RosterClosureLowering<'source> {
    type Output = LoweredRosterClosure<'source>;

    fn lower(self) -> Result<Self::Output, Vec<Diagnostic>> {
        source_roster::lower_roster_closure(self.roster, self.owner)
    }
}

impl sealed::Sealed for DemandedCompilationLowering<'_> {}
impl LoweringRequest for DemandedCompilationLowering<'_> {
    type Output = LoweredSourcePublication;

    fn lower(self) -> Result<Self::Output, Vec<Diagnostic>> {
        let prepared = prepare_closure_with_demand(
            &self.owner,
            self.compilation,
            self.publication,
            Some(self.demanded),
        )?
        .complete(RootPurpose::Execution, MutableStubMode::None);
        Ok(bind_source(self.owner, self.publication, prepared, None))
    }
}

impl sealed::Sealed for DemandedRosterLowering {}
impl LoweringRequest for DemandedRosterLowering {
    type Output = LoweredSourcePublication;

    fn lower(self) -> Result<Self::Output, Vec<Diagnostic>> {
        source_roster::lower_roster_demanded(self.roster, self.owner, Some(self.demanded))
    }
}

impl sealed::Sealed for DemandedRosterClosureLowering<'_> {}
impl<'source> LoweringRequest for DemandedRosterClosureLowering<'source> {
    type Output = LoweredRosterClosure<'source>;

    fn lower(self) -> Result<Self::Output, Vec<Diagnostic>> {
        source_roster::lower_roster_closure_demanded(self.roster, self.owner, Some(self.demanded))
    }
}

/// Lower prepared typed source into a source-bound terminal compilation or
/// inspectable roster closure.
pub fn lower<R: LoweringRequest>(request: R) -> Result<R::Output, Vec<Diagnostic>> {
    request.lower()
}

type WitnessRow<'source> = (
    SymbolHandle,
    SymbolHandle,
    Vec<semantic_vocabulary::ScalarTerm>,
    SymbolHandle,
    Option<&'source crate::source_state::signature::StateSignature>,
);

/// Keeps source publication ownership in the driver while passing only `program`
/// into checking. Both come from the same source owner and traversal.
pub struct LoweredCompilationWithSource {
    pub program: TerminalCompilation,
    pub source: crate::SourceCorrespondence,
}

/// Bind what `prepare_compilation` derived from `owner` to that owner.
/// `roster` is the Product roster the roots were borrowed from, when there is one.
pub(super) fn bind_source(
    owner: PreparedTypedTrees,
    publication: terminal_codec::TerminalPublication,
    prepared: LoweredCompilationWithSource,
    roster: Option<SourceCompilationRoster>,
) -> LoweredSourcePublication {
    LoweredSourcePublication::from_lowering(
        LOWERING,
        prepared.program,
        PublicationSource {
            owner,
            publication,
            correspondence: prepared.source,
            roster,
        },
    )
}

/// Lower stage 04's output without binding publication ownership (for tests).
pub fn prepare_compilation(
    typed: &PreparedTypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Result<LoweredCompilationWithSource, Vec<Diagnostic>> {
    Ok(prepare_closure(typed, compilation, publication)?
        .complete(RootPurpose::Execution, MutableStubMode::None))
}

/// A compilation lowered through its closure: generic forms are prepared and
/// required conformance rows are listed. Provider resolution inspects only the
/// closure and may discard it, so `complete` builds conformance proofs and the
/// mathematical signature only for the final compilation.
pub(crate) struct PreparedClosure<'source> {
    typed: &'source TypedTrees,
    /// Compilation subjects and dependency scope used for mathematical reading
    /// and conformance proof reporting.
    roots: (
        Vec<Option<semantic_vocabulary::PackageKeyIdentity>>,
        source_provenance::DependencyScope,
    ),
    demanded: Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
    reading: ClosureReading<'source>,
}

enum ClosureReading<'source> {
    /// Bound callable shapes failed before reading any closure.
    Unformed(TerminalCompilation),
    Read(Box<ReadClosure<'source>>),
}

fn collect_callee_summaries(
    prepared: &crate::publication::PreparedProgram<'_>,
    summaries: &mut crate::CalleeSummaries,
    root: bool,
) {
    // Conformance proofs check full destructor and callee bodies to prove
    // automatic cleanup returns; ordinary call summaries do not carry that proof.
    let module = &prepared.program.module;
    let mut pending: Vec<_> = module
        .types
        .structural_types
        .iter()
        .filter_map(|ty| {
            ty.nominal_cleanup
                .as_ref()
                .map(|cleanup| cleanup.cleanup_machine)
        })
        .collect();
    let mut visited = SmallOpenSet::default();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        if let Some(machine) = module.machine(id) {
            if let Some(&symbol) = prepared.program.machines.get(id) {
                summaries.block(symbol);
            }
            pending.extend(machine.module_invocations().map(|call| call.inputs.callee));
        }
    }
    if prepared.has_type_alternative {
        return;
    }
    let mut requirements = prepared.program.requirements.clone();
    requirements.sort_unstable();
    let mut inferred_inputs = prepared.program.private_inputs.clone();
    inferred_inputs.sort_unstable();
    for (id, outcome) in prepared.outcomes.iter() {
        if requirements.binary_search(&id).is_ok() {
            continue;
        }
        let Some(&symbol) = prepared.program.machines.get(id) else {
            continue;
        };
        let Some(envelope) = prepared.source_envelopes.get(id).and_then(Option::as_ref) else {
            continue;
        };
        summaries.insert(
            symbol,
            crate::CalleeSummary {
                // A body checked under inferred entry conditions cannot satisfy an
                // unrestricted header; keep any narrower write frame on its body.
                fixed_inputs_and_full_write_ceiling: root
                    && inferred_inputs.binary_search(&id).is_err()
                    && module.machine(id).is_some_and(|body| {
                        body.contract.published_writes.as_ref().is_none_or(|frame| {
                            body.structural_parameters
                                .iter()
                                .enumerate()
                                .filter(|(_, formal)| {
                                    matches!(
                                        formal.access,
                                        terminal_psi::exclusive_borrow_pair_pattern!()
                                    )
                                })
                                .all(|(index, _)| {
                                    frame.iter().any(|(formal, path)| {
                                        *formal as usize == index && path.is_empty()
                                    })
                                })
                        })
                    }),
                fixed_root_body: (root
                    && inferred_inputs.binary_search(&id).is_err()
                    && module
                        .machine(id)
                        .is_some_and(|body| !body.blocks.is_empty()))
                .then_some(id),
                fixed_root_write_frame: (root && inferred_inputs.binary_search(&id).is_err())
                    .then(|| {
                        let body = module.machine(id).filter(|body| !body.blocks.is_empty())?;
                        terminal_semantics::borrowed_storage::portable_write_frame(
                            module,
                            &body.contract,
                        )
                        .ok()
                    })
                    .flatten(),
                envelope: envelope.clone(),
                crash_routes: outcome.crash_routes.clone(),
                completes_normally: outcome.completes_normally,
                all_result_lifetimes_derived_from_inputs: module
                    .machine(id)
                    .is_some_and(|body| body.contract.result_lifetimes.is_some()),
            },
        );
    }
}

struct ReadClosure<'source> {
    captures: crate::SharedReading,
    publication: terminal_codec::TerminalPublication,
    closure: terminal_check_tables::Checked<crate::Elaboration>,
    further: Vec<terminal_check_tables::Refusal>,
    arrivals: Vec<terminal_check_tables::Checked<crate::CallableArrivalWitness>>,
    source: crate::SourceCorrespondence,
    forms: Vec<GenericForms>,
    template_contracts: crate::declare::TemplateCommitments,
    rows: Vec<WitnessRow<'source>>,
    callback_witnesses: Vec<crate::CallbackWitness>,
    specializations: arena::IdTable<semantic_vocabulary::MachineId, Option<SymbolHandle>>,
    selection_witnesses: Vec<(usize, usize)>,
    callee_summaries: crate::CalleeSummaries,
    selected_boundary_providers: crate::read::SelectedBoundaryProviders,
}

pub(crate) enum MutableStubMode<'a> {
    /// Lower every witness with concrete mutable callees.
    None,
    /// Stub eligible mutable callees in every witness.
    All,
    /// Stub eligible mutable callees in every witness except the listed 0-based
    /// witness indices (and any transitive witnesses they discover).
    Except(&'a [usize]),
}

impl<'source> PreparedClosure<'source> {
    /// Returns the lowered closure if bound shapes succeeded and reading passed.
    pub(crate) fn closure(&self) -> Option<&crate::Elaboration> {
        match &self.reading {
            ClosureReading::Read(read) => read.closure.as_ref().ok(),
            ClosureReading::Unformed(_) => None,
        }
    }

    /// Builds the mathematical signature and all conformance proofs required by
    /// the closure, generic forms, and any transitive rows they discover.
    pub(crate) fn complete(
        self,
        root_purpose: RootPurpose,
        mutable_stubs: MutableStubMode<'_>,
    ) -> LoweredCompilationWithSource {
        let read = match self.reading {
            ClosureReading::Unformed(program) => {
                return LoweredCompilationWithSource {
                    program,
                    source: Default::default(),
                };
            }
            ClosureReading::Read(read) => *read,
        };
        let ReadClosure {
            captures,
            publication,
            closure,
            mut further,
            arrivals,
            mut source,
            forms,
            template_contracts,
            mut rows,
            callback_witnesses,
            specializations,
            selection_witnesses,
            mut callee_summaries,
            selected_boundary_providers,
        } = read;
        let use_any_mutable_stubs = !matches!(mutable_stubs, MutableStubMode::None);
        callee_summaries.mutable_stubs = use_any_mutable_stubs.then(Default::default);
        let typed = self.typed;
        let (subjects, purpose) = &self.roots;
        // Read recursive data declarations separately into a single kernel signature.
        let (mathematics_result, mut witnesses) = if worker_budget::current_workers() > 1 {
            worker_budget::join(
                || {
                    crate::mathematics::read_demanded(
                        typed,
                        &self.roots,
                        captures.clone(),
                        self.demanded.clone(),
                    )
                },
                || {
                    prepare_witnesses(
                        typed,
                        &mut rows,
                        &template_contracts,
                        &callee_summaries,
                        mutable_stubs,
                        &selected_boundary_providers,
                        &captures,
                        *purpose,
                        subjects,
                        &mut source,
                    )
                },
            )
        } else {
            (
                crate::mathematics::read_demanded(
                    typed,
                    &self.roots,
                    captures.clone(),
                    self.demanded.clone(),
                ),
                prepare_witnesses(
                    typed,
                    &mut rows,
                    &template_contracts,
                    &callee_summaries,
                    mutable_stubs,
                    &selected_boundary_providers,
                    &captures,
                    *purpose,
                    subjects,
                    &mut source,
                ),
            )
        };
        for witness in callback_witnesses {
            let prepared = crate::prepare_callback_witness(
                typed,
                witness,
                *purpose,
                captures.clone(),
                publication,
            )
            .and_then(|mut prepared| {
                crate::declare::close_specializations(
                    &template_contracts,
                    std::mem::take(&mut prepared.prepared_applications),
                    &mut prepared.program,
                )?;
                prepared
                    .finalize_check_form()
                    .map(|prepared| (prepared.source, prepared.program))
            });
            match prepared {
                Ok((witness_source, program)) => {
                    source.forms.push(Some(witness_source));
                    witnesses.push(Ok(program));
                }
                Err(refusal) => {
                    source.forms.push(None);
                    witnesses.push(Err(refusal));
                }
            }
        }
        let mut mathematics: terminal_check_tables::mathematics::MathematicalSignature =
            match mathematics_result {
                Ok(mathematics) => mathematics,
                Err(mut refused) => {
                    further.append(&mut refused);
                    Default::default()
                }
            };
        source.used_mutable_stubs = callee_summaries
            .mutable_stubs
            .is_some_and(|used| used.into_inner());
        mathematics.identities = crate::identity_tables::of_forms(&forms);
        let mut synchronization_providers = Vec::new();
        if let Ok(program) = &closure {
            for candidate in &program.provider_candidate_intents {
                let Some(requirement) = program.boundaries.get(candidate.boundary) else {
                    continue;
                };
                let key = (requirement.arena_index(), requirement.generation());
                if let Some(Some(selected)) = selected_boundary_providers.get(&key)
                    && program.machines.get(candidate.candidate) == Some(selected)
                {
                    synchronization_providers.push((candidate.boundary, candidate.candidate));
                }
            }
        }
        synchronization_providers.sort_unstable();
        synchronization_providers.dedup();
        LoweredCompilationWithSource {
            source,
            program: TerminalCompilation::Prepared(PreparedCompilation {
                root_purpose,
                synchronization_providers,
                closure,
                further,
                arrivals,
                forms,
                witnesses,
                specializations,
                selection_witnesses,
                mathematics,
            }),
        }
    }
}

/// Lower the closure of `compilation` (`PreparedClosure`).
pub(crate) fn prepare_closure<'source>(
    owner: &'source PreparedTypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Result<PreparedClosure<'source>, Vec<diagnostics::Diagnostic>> {
    prepare_closure_with_address_type(
        owner,
        compilation,
        publication,
        semantic_vocabulary::IntegerType::supported_address_representation(),
    )
}

/// Lower the closure of `compilation` (`PreparedClosure`) with an explicit address representation.
pub(crate) fn prepare_closure_with_address_type<'source>(
    owner: &'source PreparedTypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
    address_type: semantic_vocabulary::IntegerType,
) -> Result<PreparedClosure<'source>, Vec<diagnostics::Diagnostic>> {
    prepare_closure_with_address_type_and_demand(
        owner,
        compilation,
        publication,
        address_type,
        None,
        None,
        &[],
    )
}

/// Lower the closure of `compilation`, optionally pruning unreachable
/// `SourceOrigin::Toolchain` declarations outside `demanded`.
pub(crate) fn prepare_closure_with_demand<'source>(
    owner: &'source PreparedTypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
    demanded: Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
) -> Result<PreparedClosure<'source>, Vec<diagnostics::Diagnostic>> {
    prepare_closure_with_address_type_and_demand(
        owner,
        compilation,
        publication,
        semantic_vocabulary::IntegerType::supported_address_representation(),
        demanded,
        None,
        &[],
    )
}

/// Lower the closure of `compilation` with an explicit address representation and
/// optional toolchain demand pruning.
pub(crate) fn prepare_closure_with_address_type_and_demand<'source>(
    owner: &'source PreparedTypedTrees,
    compilation: Compilation<'_>,
    publication: terminal_codec::TerminalPublication,
    address_type: semantic_vocabulary::IntegerType,
    demanded: Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
    deferred_subject_machines: Option<&crate::source_state::references::DeclarationSelection>,
    cpu_feature_policies: &[Option<language_core::cpu_features::TargetCpuFeaturePolicies>],
) -> Result<PreparedClosure<'source>, Vec<diagnostics::Diagnostic>> {
    let domain_schemas = owner.domain_schemas();
    let typed = owner.trees();
    let roots = (compilation.subjects.to_vec(), compilation.purpose);
    let unformed = |program| PreparedClosure {
        typed,
        roots: roots.clone(),
        demanded: demanded.clone(),
        reading: ClosureReading::Unformed(program),
    };
    use crate::callables::formations::FormationError;
    let source_error = match crate::check_bound_callable_shapes(typed, compilation.bindings) {
        Ok(failures) if !failures.is_empty() => {
            return Ok(unformed(TerminalCompilation::FormationFailures(failures)));
        }
        Ok(_) => None,
        Err(FormationError::Defect(defect)) => {
            return Ok(unformed(TerminalCompilation::FormationDefect(defect)));
        }
        Err(FormationError::UndeclaredType(row)) => Some(row),
    };
    let captures = crate::shared::shared_reading_with_cpu_policies(typed, cpu_feature_policies);
    let build_arrivals = || {
        compilation
            .bindings
            .iter()
            .map(|binding| {
                let requirement = crate::source_symbols::rejoin_declaration(
                    &binding.requirement,
                    &typed.symbols,
                    typed.traits().iter().flat_map(|owner| {
                        typed
                            .trait_machine_signatures(owner)
                            .iter()
                            .map(|row| row.symbol)
                    }),
                )
                .map_err(|detail| terminal_check_tables::Refusal {
                    reason: terminal_check_tables::RefusalReason::ForeignIdentity,
                    site: terminal_check_tables::RefusalSite::Program,
                    source_span: None,
                    detail: detail.to_owned(),
                    obligation: None,
                })?;
                let (_, required) =
                    typed.trait_machine_signature(requirement).ok_or_else(|| {
                        foreign(
                            semantic_vocabulary::MachineId::new(1)
                                .expect("nonzero diagnostic identity"),
                            "bound arrival lost its exact source signature",
                        )
                    })?;
                let source = binding.source_span.map_or(
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::ConformanceWitness),
                    crate::SourceOrigin::Authored,
                );
                let mut witness = crate::read::logical::projected_arrival(
                    typed,
                    compilation.purpose,
                    required,
                    binding.implementation,
                    &binding.visible_parameters,
                    binding.address_model.as_ref(),
                    source,
                    captures.clone(),
                )?;
                witness.slot = binding.slot.clone();
                Ok(witness)
            })
            .collect::<Vec<_>>()
    };
    let demanded_for_primary = demanded.clone();
    let elaborate_primary = || {
        crate::elaborate_source_with_address_type_and_demand_for(
            typed,
            compilation,
            publication,
            captures.clone(),
            domain_schemas,
            address_type,
            demanded_for_primary,
            deferred_subject_machines,
        )
    };
    let (arrivals, elaborated_primary) = if let Some(row) = source_error {
        // The binding did not form. Report the typing violation through
        // the usual closure verdict without inventing a machine or arrival.
        let refusal = terminal_check_tables::Refusal::at(
            terminal_check_tables::RefusalReason::Violation,
            terminal_check_tables::RefusalSite::Program,
            format!("{}: {}", row.request.construct(), row.detail),
        )
        .with_source_span(Some(row.source_span));
        (Vec::new(), Err(vec![refusal]))
    } else if worker_budget::current_workers() > 1 && !compilation.bindings.is_empty() {
        worker_budget::join(build_arrivals, elaborate_primary)
    } else {
        (build_arrivals(), elaborate_primary())
    };
    // Report every read refusal: the first as the closure verdict, the rest in
    // `PreparedCompilation::further`.
    let mut further = Vec::new();
    let mut callee_summaries = crate::CalleeSummaries::default();
    let (
        mut closure,
        primary_source,
        signatures,
        prepared_applications,
        callback_witnesses,
        selected_boundary_providers,
        pending_publication,
    ) = match elaborated_primary {
        Ok(prepared) => {
            collect_callee_summaries(&prepared, &mut callee_summaries, true);
            (
                Ok(prepared.program),
                Some(prepared.source),
                prepared.selected_calls,
                prepared.prepared_applications,
                prepared.callback_witnesses,
                prepared.selected_boundary_providers,
                prepared.pending_publication,
            )
        }
        Err(mut refused) => {
            let first = refused.remove(0);
            further = refused;
            (
                Err(first),
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Default::default(),
                None,
            )
        }
    };
    let mut source = crate::SourceCorrespondence {
        entries: compilation.entries.to_vec(),
        forms: vec![primary_source],
        used_mutable_stubs: false,
    };
    let mut templates = Vec::new();
    let mut rows: Vec<WitnessRow<'_>> = Vec::new();
    let mut selected_failure = None;
    let mut specializations = arena::IdTable::default();
    let mut selection_witnesses = Vec::new();
    if let Ok(closure) = &mut closure {
        templates = std::mem::take(&mut closure.generic_templates);
        let mut indexed_templates = SmallOpenSet::default();
        for template in &templates {
            indexed_templates.insert((template.arena_index(), template.generation()));
        }
        rows.extend(
            std::mem::take(&mut closure.conformance_witnesses)
                .into_iter()
                .map(|row| {
                    (
                        row.declaring_trait,
                        row.requirement,
                        row.value_arguments,
                        row.implementation,
                        None,
                    )
                }),
        );
        for (_, symbol) in closure.machines.iter() {
            let template = crate::template_of(typed, *symbol);
            // Even a closed invocation requires universal checking of its generic
            // template (and any parent template it was generated from).
            let mut next = template;
            while let Some(current) = next
                && indexed_templates.insert((current.arena_index(), current.generation()))
            {
                if !typed
                    .machine_by_symbol(current)
                    .is_some_and(|machine| crate::is_generic_template(typed, machine))
                {
                    break;
                }
                templates.push(current);
                next = crate::template_of(typed, current);
            }
            specializations.push(template);
        }
    }
    // Generic proof forms keep both the checked source context and the caller's
    // publication mode.
    let (mut forms, form_summaries, template_contracts) = if let Ok(closure_ref) = &closure {
        let mut resolve_selections = || {
            for (selection, selected) in closure_ref.selections.iter().enumerate() {
                if selected_failure.is_some() {
                    break;
                }
                let Some(implementation) = closure_ref.machines.get(selected.implementation) else {
                    continue;
                };
                let signature = match selected_signature_key(selected).and_then(|key| {
                    signatures
                        .binary_search_by_key(&key, |row| row.key)
                        .map(|position| signatures[position].signature)
                        .map_err(|_| {
                            foreign(
                                selected.caller,
                                "selected witness has no exact source call correspondence",
                            )
                        })
                }) {
                    Ok(signature) => signature,
                    Err(reason) => {
                        selected_failure = Some(reason);
                        break;
                    }
                };
                let row = (
                    selected.declaring_trait,
                    selected.requirement,
                    selected.value_arguments.clone(),
                    *implementation,
                    Some(signature),
                );
                // Reuse an existing conformance row for the same implementation when this
                // call's header passes its checks and adds no extra contract; otherwise
                // prove it separately.
                let position = rows
                    .iter()
                    .position(|known| *known == row)
                    .or_else(|| {
                        rows.iter()
                            .position(|known| {
                                known.4.is_none()
                                    && (known.0, known.1, &known.2, known.3)
                                        == (row.0, row.1, &row.2, row.3)
                            })
                            .filter(|_| {
                                crate::selected_witness_is_declared(
                                    typed,
                                    row.0,
                                    row.1,
                                    &row.2,
                                    row.3,
                                    signature,
                                    crate::WitnessInputs {
                                        captures: captures.clone(),
                                        purpose: compilation.purpose,
                                        outcome_subjects: Some(compilation.subjects),
                                        callee_summaries: None,
                                        selected_boundary_providers: Some(
                                            &selected_boundary_providers,
                                        ),
                                        parallel_machines: false,
                                    },
                                )
                            })
                    })
                    .unwrap_or_else(|| {
                        rows.push(row);
                        rows.len() - 1
                    });
                selection_witnesses.push((selection, position));
            }
        };
        if worker_budget::current_workers() > 1
            && !templates.is_empty()
            && !closure_ref.selections.is_empty()
        {
            let (_, forms) = worker_budget::join(resolve_selections, || {
                prepare_generic_forms(
                    typed,
                    compilation.purpose,
                    templates,
                    &captures,
                    publication,
                    &mut source,
                )
            });
            forms
        } else {
            resolve_selections();
            prepare_generic_forms(
                typed,
                compilation.purpose,
                templates,
                &captures,
                publication,
                &mut source,
            )
        }
    } else {
        prepare_generic_forms(
            typed,
            compilation.purpose,
            templates,
            &captures,
            publication,
            &mut source,
        )
    };
    callee_summaries.merge(form_summaries);
    if let Some(reason) = selected_failure {
        closure = Err(reason);
    }
    // Policies found inside a check form also need conformance proofs; queue them.
    for generic in &mut forms {
        for form in generic.forms.iter_mut().flatten() {
            for witness in std::mem::take(&mut form.conformance_witnesses) {
                let row = (
                    witness.declaring_trait,
                    witness.requirement,
                    witness.value_arguments,
                    witness.implementation,
                    None,
                );
                if !rows.contains(&row) {
                    rows.push(row);
                }
            }
        }
    }
    closure = closure.and_then(|mut elaboration| {
        crate::declare::close_specializations(
            &template_contracts,
            prepared_applications,
            &mut elaboration,
        )?;
        // Retain completed callable headers (including capture commitments) for
        // later acceptance checks.
        crate::publication::finalize_source(
            typed,
            &mut elaboration,
            &signatures,
            pending_publication,
        )?;
        Ok(elaboration)
    });
    if let Ok(elaboration) = &mut closure {
        retain_installation_reach(&mut elaboration.module)?;
        artifacts::compile_timings::counters::record_lowered_machines(
            elaboration.module.machines.len(),
        );
    }
    Ok(PreparedClosure {
        typed,
        roots,
        demanded,
        reading: ClosureReading::Read(Box::new(ReadClosure {
            captures,
            publication,
            closure,
            further,
            arrivals,
            source,
            forms,
            template_contracts,
            rows,
            callback_witnesses,
            specializations,
            selection_witnesses,
            callee_summaries,
            selected_boundary_providers,
        })),
    })
}

/// Prepares conformance proofs for every row and any rows they discover, in
/// waves, appending each source form to `source`. Each group shares the worker
/// budget. Finish the stubbed group before starting concrete closures.
#[allow(clippy::too_many_arguments)]
fn prepare_witnesses<'source>(
    typed: &'source TypedTrees,
    rows: &mut Vec<WitnessRow<'source>>,
    template_contracts: &crate::declare::TemplateCommitments,
    callee_summaries: &crate::CalleeSummaries,
    mutable_stubs: MutableStubMode<'_>,
    selected_boundary_providers: &crate::read::SelectedBoundaryProviders,
    captures: &crate::SharedReading,
    purpose: source_provenance::DependencyScope,
    subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
    source: &mut crate::SourceCorrespondence,
) -> Vec<terminal_check_tables::Checked<crate::Elaboration>> {
    let concrete_summaries = matches!(mutable_stubs, MutableStubMode::Except(_))
        .then(|| callee_summaries.without_mutable_stubs());
    let mut row_is_concrete: Vec<bool> = (0..rows.len())
        .map(|index| match mutable_stubs {
            MutableStubMode::None => true,
            MutableStubMode::All => false,
            MutableStubMode::Except(concrete) => concrete.contains(&index),
        })
        .collect();
    let mut witnesses = Vec::new();
    let mut next = 0;
    while next < rows.len() {
        let wave_end = rows.len();
        let prepare_one =
            |(declaring_trait, requirement, arguments, implementation, signature): &(
                SymbolHandle,
                SymbolHandle,
                Vec<semantic_vocabulary::ScalarTerm>,
                SymbolHandle,
                Option<&_>,
            ),
             summaries: &crate::CalleeSummaries| {
                let mut prepared = crate::prepare_witness(
                    typed,
                    *declaring_trait,
                    *requirement,
                    arguments,
                    *implementation,
                    *signature,
                    crate::WitnessInputs {
                        captures: captures.clone(),
                        purpose,
                        outcome_subjects: Some(subjects),
                        callee_summaries: Some(summaries),
                        selected_boundary_providers: Some(selected_boundary_providers),
                        parallel_machines: false,
                    },
                )?;
                // Skip templates already queued for universal checking in this compilation.
                prepared
                    .program
                    .generic_templates
                    .retain(|template| !template_contracts.contains_key(template));
                crate::declare::close_specializations(
                    template_contracts,
                    std::mem::take(&mut prepared.prepared_applications),
                    &mut prepared.program,
                )?;
                prepared
                    .finalize_check_form()
                    .map(|prepared| (prepared.source, prepared.program))
            };
        // Both groups write directly into the same row-ordered wave. A retry
        // can mix the groups, but most waves need just one pass.
        let modes = &row_is_concrete[next..wave_end];
        let concrete_count = modes.iter().filter(|&&concrete| concrete).count();
        let mut wave_results: Vec<_> = (0..modes.len()).map(|_| None).collect();
        for (concrete, count) in [
            (false, modes.len() - concrete_count),
            (true, concrete_count),
        ] {
            if count == 0 {
                continue;
            }
            let summaries = if concrete {
                concrete_summaries.as_ref().unwrap_or(callee_summaries)
            } else {
                callee_summaries
            };
            let prepare = |(offset, slot): (usize, &mut Option<_>)| {
                if modes[offset] == concrete {
                    *slot = Some(prepare_one(&rows[next + offset], summaries));
                }
            };
            if worker_budget::current_workers() == 1 || count == 1 {
                wave_results.iter_mut().enumerate().for_each(prepare);
            } else {
                use worker_budget::prelude::*;
                wave_results.par_iter_mut().enumerate().for_each(prepare);
            }
        }
        for (offset, slot) in wave_results.into_iter().enumerate() {
            let prepared = slot.expect("every wave row prepared");
            let parent_concrete = row_is_concrete[next + offset];
            let mut witness = match prepared {
                Ok((witness_source, program)) => {
                    source.forms.push(Some(witness_source));
                    Ok(program)
                }
                Err(refusal) => {
                    source.forms.push(None);
                    Err(refusal)
                }
            };
            if let Ok(witness) = &mut witness {
                for row in std::mem::take(&mut witness.conformance_witnesses) {
                    let row = (
                        row.declaring_trait,
                        row.requirement,
                        row.value_arguments,
                        row.implementation,
                        None,
                    );
                    if !rows.contains(&row) {
                        rows.push(row);
                        row_is_concrete.push(parent_concrete);
                    }
                }
            }
            witnesses.push(witness);
        }
        next = wave_end;
    }
    witnesses
}

/// Record which installed services the entry can reach before the checker judges it.
fn retain_installation_reach(
    module: &mut terminal_psi::TerminalModule,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
        return Ok(());
    };
    let requirements = module.installation_reach_requirements();
    if requirements.is_empty() {
        return Ok(());
    }
    let reach = terminal_semantics::synchronous_calls::call_analyses(module)
        .and_then(|analyses| analyses.calls().service_reach_from(entry, &requirements))
        .map_err(|reason| {
            vec![diagnostics::Diagnostic::error(reason).with_refusal_kind(
                diagnostics::LoweringRefusalKind::InstallationReachAnalysisFailed,
            )]
        })?;
    if !reach.installation_dependencies.is_empty() {
        module.interfaces.root_service_reach = reach;
    }
    Ok(())
}

type SelectedSignatureKey = (
    semantic_vocabulary::MachineId,
    semantic_vocabulary::ContractId,
    semantic_vocabulary::MachineId,
);
/// Links a source call to its emitted operation during preparation, then drops
/// it before checking. Records the chosen contract without accepting any call.
pub(crate) struct SelectedSourceCall<'source> {
    pub key: SelectedSignatureKey,
    pub signature: &'source crate::source_state::signature::StateSignature,
    pub call: crate::source_state::references::StaticArgumentCall<'source>,
    pub emitted_caller: semantic_vocabulary::MachineId,
}

fn selected_signature_key(
    selected: &crate::Selected,
) -> terminal_check_tables::Checked<SelectedSignatureKey> {
    let required = selected
        .required_contract
        .ok_or_else(|| foreign(selected.caller, "selected witness has no public header"))?;
    Ok((selected.caller, required, selected.implementation))
}

/// Joins each source call to its emitted site once so independent conformance
/// proofs can reuse its applied signature when multiple contracts pick one body.
pub(crate) fn prepare_selected_signatures<'source>(
    typed: &'source TypedTrees,
    closure: &crate::Elaboration,
    source: &crate::SourceFormCorrespondence,
) -> terminal_check_tables::Checked<Vec<SelectedSourceCall<'source>>> {
    use crate::source_state::expression::ExpressionNode;
    let mut demanded = closure
        .selections
        .iter()
        .filter(|selected| closure.machines.get(selected.implementation).is_some())
        .map(selected_signature_key)
        .collect::<terminal_check_tables::Checked<Vec<_>>>()?;
    demanded.sort_unstable();
    demanded.dedup();
    if demanded.is_empty() {
        return Ok(Vec::new());
    }
    let mut invocations = closure
        .module
        .machines
        .iter()
        .flat_map(|machine| {
            machine.module_invocations().filter_map(move |invocation| {
                invocation.inputs.required_contract.map(|required| {
                    (
                        (machine.id, invocation.site),
                        required,
                        invocation.inputs.callee,
                    )
                })
            })
        })
        .collect::<Vec<_>>();
    invocations.sort_unstable_by_key(|(site, _, _)| *site);
    if let Some(pair) = invocations.windows(2).find(|pair| pair[0].0 == pair[1].0) {
        return Err(foreign(
            pair[0].0.0,
            "selected source call has duplicate emitted sites",
        ));
    }
    let mut signatures = Vec::new();
    for correspondence in &source.calls {
        let caller = correspondence.machine;
        let member = correspondence.source_member;
        let site = (caller, correspondence.site);
        let Ok(position) = invocations.binary_search_by_key(&site, |(site, _, _)| *site) else {
            continue;
        };
        let (_, required, body) = invocations[position];
        let key = (member, required, body);
        if demanded.binary_search(&key).is_err() {
            continue;
        }
        let unavailable = |reason| foreign(member, reason);
        let declaration = closure
            .module
            .declaration_contract(required)
            .ok_or_else(|| unavailable("selected witness lost its public header"))?
            .declaration
            .as_ref()
            .ok_or_else(|| unavailable("selected witness lost its public source declaration"))?;
        let source_owner = closure
            .machines
            .get(member)
            .ok_or_else(|| unavailable("source call lost its requesting member"))?;
        if *source_owner != correspondence.owner
            || !typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(correspondence.owner)
        {
            return Err(unavailable(
                "source call lost its exact original declaration owner",
            ));
        }
        let call = match correspondence.source {
            crate::source_state::SourceNode::Expression(expression) => {
                if !typed.expression_table.expression_is_valid(expression) {
                    return Err(unavailable("source call has a stale expression coordinate"));
                }
                let ExpressionNode::Call(call) = typed.expression_table.expression(expression)
                else {
                    return Err(unavailable(
                        "source call no longer names its retained expression",
                    ));
                };
                crate::source_state::references::StaticArgumentCall::Expression(expression, call)
            }
            crate::source_state::SourceNode::Statement(statement) => {
                if !typed.statement_table.statement_is_valid(statement) {
                    return Err(unavailable("source call has a stale statement coordinate"));
                }
                let crate::source_state::statement::StatementNode::Call(call) =
                    typed.statement_table.statement(statement)
                else {
                    return Err(unavailable(
                        "selected requirement call has no retained static-call statement",
                    ));
                };
                crate::source_state::references::StaticArgumentCall::Statement(call)
            }
        };
        let lexical_owner = call.lexical_owner(typed);
        let owner = if lexical_owner == SymbolHandle::invalid() {
            correspondence.owner
        } else {
            lexical_owner
        };
        if !typed.symbols.symbols().nodes().is_valid(owner) {
            return Err(unavailable(
                "selected source call has a stale supplying declaration",
            ));
        }
        let applied = typed
            .source_call_requirement_signature(owner, call)
            .map_err(|reason| {
                let mut refusal = unavailable("applied public requirement");
                refusal.detail.push_str(": ");
                refusal.detail.push_str(&reason);
                refusal
            })?;
        let (declaring, _) = typed
            .trait_machine_signature(applied.symbol)
            .ok_or_else(|| unavailable("selected witness lost its exact declaring trait"))?;
        let identity = typed.trait_requirement_callable_identity_text(declaring, applied);
        if closure.module.identities.text(declaration.callable) != Some(identity.as_str()) {
            return Err(unavailable(
                "selected witness differs from the invocation's public signature",
            ));
        }
        signatures.push(SelectedSourceCall {
            key,
            signature: applied,
            call,
            emitted_caller: caller,
        });
    }
    signatures.sort_unstable_by_key(|row| row.key);
    for pair in signatures.windows(2) {
        if pair[0].key == pair[1].key && pair[0].signature != pair[1].signature {
            let (caller, _, _) = pair[0].key;
            return Err(foreign(
                caller,
                "selected witness has different applied public signatures",
            ));
        }
    }
    // Keep every call occurrence for declaration checks even when signatures match;
    // conformance proofs reuse matching signatures only after equality is verified.
    for (caller, required, body) in demanded {
        if signatures
            .binary_search_by_key(&(caller, required, body), |row| row.key)
            .is_err()
        {
            return Err(foreign(
                caller,
                "selected witness has no exact source call correspondence",
            ));
        }
    }
    Ok(signatures)
}

fn prepare_generic_forms(
    typed: &TypedTrees,
    purpose: source_provenance::DependencyScope,
    mut templates: Vec<SymbolHandle>,
    captures: &crate::SharedReading,
    publication: terminal_codec::TerminalPublication,
    source: &mut crate::SourceCorrespondence,
) -> (
    Vec<GenericForms>,
    crate::CalleeSummaries,
    crate::declare::TemplateCommitments,
) {
    struct PreparedGeneric<'source> {
        template: SymbolHandle,
        name: String,
        forms: terminal_check_tables::Checked<Vec<crate::publication::PreparedProgram<'source>>>,
        applies: Option<Vec<usize>>,
    }
    let mut bases = crate::declare::TemplateCommitments::default();
    let mut prepared = Vec::new();
    if templates.len() >= 2 {
        captures.prebuild_private_target_references(typed);
    }
    let mut next = 0;
    while next < templates.len() {
        let mut wave_end = templates.len();
        let parallel_machines = worker_budget::current_workers() > 1 && wave_end - next < 2;
        let prepare_one = |&template: &SymbolHandle| {
            let elaborated = crate::prepare_generic_forms(
                typed,
                purpose,
                &[template],
                captures.clone(),
                publication,
                parallel_machines,
            );
            (
                template,
                typed.symbols.name(template).to_owned(),
                elaborated,
            )
        };
        let mut wave_results: Vec<_> =
            if worker_budget::current_workers() == 1 || wave_end - next < 2 {
                templates[next..wave_end].iter().map(prepare_one).collect()
            } else {
                use worker_budget::prelude::*;
                templates[next..wave_end]
                    .par_iter()
                    .with_max_len(1)
                    .map(prepare_one)
                    .collect()
            };
        // Every specialization needs its template's exact contract, including helpers
        // checked inside their enclosing owner.
        for (template, _, result) in &wave_results {
            let commitment = match result {
                Ok(forms) => crate::declare::template_commitment_for(
                    *template,
                    forms.iter().map(|form| &form.program),
                ),
                Err(_) => Ok(None),
            };
            bases.insert(*template, commitment);
        }
        // Inherited helpers are checked at their call sites inside their lexical owner;
        // re-rooting them with arbitrary arguments would drop private entry facts.
        // Unreached helpers still get a standalone check.
        if next == 0 {
            let mut covered: Vec<(u32, u32)> = Vec::new();
            for (owner, _, result) in &wave_results {
                if typed
                    .machine_by_symbol(typed.symbols.get(*owner).parent)
                    .is_some()
                {
                    continue;
                }
                let Ok(forms) = result else { continue };
                let Some(first) = forms.first() else { continue };
                for id in &first.program.private_inputs {
                    let Some(&helper) = first.program.machines.get(*id) else {
                        continue;
                    };
                    if matches!(bases.get(&helper), Some(Ok(Some(_))))
                        && typed.symbols.get(helper).parent == *owner
                        && typed.machine_by_symbol(helper).is_some_and(|machine| {
                            !machine.type_parameters.is_empty()
                                && machine.lifetime_parameters.is_empty()
                                && machine.conformance_bounds.is_empty()
                                && typed
                                    .machine_type_parameters(machine)
                                    .iter()
                                    .all(|binder| typed.symbols.get(binder.symbol).parent == *owner)
                        })
                        && forms[1..].iter().all(|form| {
                            form.program
                                .private_inputs
                                .iter()
                                .any(|id| form.program.machines.get(*id) == Some(&helper))
                        })
                    {
                        covered.push((helper.arena_index(), helper.generation()));
                    }
                }
            }
            covered.sort_unstable();
            covered.dedup();
            let is_covered = |template: &SymbolHandle| {
                covered
                    .binary_search(&(template.arena_index(), template.generation()))
                    .is_ok()
            };
            templates.retain(|template| !is_covered(template));
            wave_results.retain(|(template, _, _)| !is_covered(template));
            wave_end = templates.len();
        }
        for (template, name, mut elaborated) in wave_results {
            let mut applies = Some(Vec::new());
            for form in elaborated.iter_mut().flatten() {
                for application in &form.program.applications {
                    let Some(symbol) = form.program.machines.get(*application).copied() else {
                        applies = None;
                        continue;
                    };
                    let position = templates
                        .iter()
                        .position(|known| *known == symbol)
                        .unwrap_or_else(|| {
                            templates.push(symbol);
                            templates.len() - 1
                        });
                    if let Some(applies) = &mut applies {
                        applies.push(position);
                    }
                }
                for discovered in std::mem::take(&mut form.program.generic_templates) {
                    if !templates.contains(&discovered) {
                        templates.push(discovered);
                    }
                }
                // A check form can close a generic machine the root closure
                // never reached, such as a policy operator a library body
                // applies. That closed copy needs its template's contract
                // as much as one in the root closure does.
                for (_, symbol) in form.program.machines.iter() {
                    let mut next = crate::template_of(typed, *symbol);
                    while let Some(current) = next
                        && !templates.contains(&current)
                        && typed
                            .machine_by_symbol(current)
                            .is_some_and(|machine| crate::is_generic_template(typed, machine))
                    {
                        templates.push(current);
                        next = crate::template_of(typed, current);
                    }
                }
            }
            prepared.push(PreparedGeneric {
                template,
                name,
                forms: elaborated,
                applies,
            });
        }
        next = wave_end;
    }
    let mut summaries = crate::CalleeSummaries::default();
    for generic in &prepared {
        if let Ok(forms) = &generic.forms {
            for form in forms {
                collect_callee_summaries(form, &mut summaries, false);
            }
        }
    }
    let finalize_one = |generic: PreparedGeneric<'_>| {
        let forms = generic.forms.and_then(|forms| {
            let forms = forms
                .into_iter()
                .map(|mut prepared| {
                    crate::declare::close_specializations(
                        &bases,
                        std::mem::take(&mut prepared.prepared_applications),
                        &mut prepared.program,
                    )?;
                    prepared.finalize_check_form()
                })
                .collect::<terminal_check_tables::Checked<Vec<_>>>()?;
            Ok(forms
                .into_iter()
                .map(|mut prepared| {
                    use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
                    prepared.source.generic_callable = typed
                        .machine_by_symbol(generic.template)
                        .filter(|machine| {
                            machine.supplies_checked_body()
                                && machine.interface_exposure
                                    == AuthoredDeclarationSelectionExposure::PublicInterface
                        })
                        .map(|machine| machine.symbol);
                    (prepared.source, prepared.program)
                })
                .collect::<Vec<_>>())
        });
        (generic.template, generic.name, generic.applies, forms)
    };
    let finalized: Vec<_> = if worker_budget::current_workers() == 1 || prepared.len() < 2 {
        prepared.into_iter().map(finalize_one).collect()
    } else {
        use worker_budget::prelude::*;
        prepared
            .into_par_iter()
            .with_max_len(1)
            .map(finalize_one)
            .collect()
    };
    let forms = finalized
        .into_iter()
        .map(|(template, name, applies, forms)| {
            let forms = match forms {
                Ok(entries) => {
                    let mut programs = Vec::with_capacity(entries.len());
                    for (form_source, program) in entries {
                        source.forms.push(Some(form_source));
                        programs.push(program);
                    }
                    Ok(programs)
                }
                Err(refusal) => {
                    source.forms.push(None);
                    Err(refusal)
                }
            };
            GenericForms {
                template,
                name,
                forms,
                applies,
            }
        })
        .collect();
    (forms, summaries, bases)
}

fn mix_compilation_key_u64(raw_value: u64) -> usize {
    let mut mixed = raw_value ^ (raw_value >> 30);
    mixed ^= (mixed & 0xFFFF_FFFF) << 27;
    mixed ^= mixed >> 31;
    mixed as usize
}

trait CompilationSetKey: Copy + Eq {
    fn key_hash(self) -> usize;
}

impl CompilationSetKey for semantic_vocabulary::MachineId {
    fn key_hash(self) -> usize {
        mix_compilation_key_u64(self.get())
    }
}

impl CompilationSetKey for (u32, u32) {
    fn key_hash(self) -> usize {
        let arena_bits = u64::from(self.0);
        let generation_bits = u64::from(self.1);
        mix_compilation_key_u64(arena_bits ^ (generation_bits << 17) ^ (generation_bits >> 11))
    }
}

struct SmallOpenSet<K> {
    entries: Vec<K>,
    slots: Vec<Option<usize>>,
}

impl<K> Default for SmallOpenSet<K> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<K: CompilationSetKey> SmallOpenSet<K> {
    const INLINE_LIMIT: usize = 16;

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, &entry_key) in self.entries.iter().enumerate() {
            let mut slot_index = entry_key.key_hash() & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn insert(&mut self, key: K) -> bool {
        if self.slots.is_empty() {
            if self.entries.contains(&key) {
                return false;
            }
            self.entries.push(key);
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return true;
        }
        if (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = key.key_hash() & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(entry_index) => {
                    if self.entries[entry_index] == key {
                        return false;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push(key);
                    self.slots[slot_index] = Some(entry_index);
                    return true;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::SmallOpenSet;
    use semantic_vocabulary::MachineId;

    #[test]
    fn compilation_small_open_set_handles_inline_and_open_spill() {
        let mut templates = SmallOpenSet::<(u32, u32)>::default();
        assert!(templates.insert((5, 1)));
        assert!(!templates.insert((5, 1)));
        assert!(templates.slots.is_empty());
        for arena_index in (10u32..=90u32).rev() {
            assert!(templates.insert((arena_index, 1)));
        }
        assert!(!templates.slots.is_empty());
        assert!(!templates.insert((5, 1)));
        assert!(!templates.insert((42, 1)));
        assert!(templates.insert((42, 2)));
        assert!(!templates.insert((42, 2)));

        let mut machines = SmallOpenSet::<MachineId>::default();
        for raw in (1u64..=64u64).rev() {
            assert!(machines.insert(MachineId::new(raw).unwrap()));
        }
        assert!(!machines.slots.is_empty());
        assert!(!machines.insert(MachineId::new(32).unwrap()));
        assert!(machines.insert(MachineId::new(99).unwrap()));
    }
}
