//! The exact typed owner and the first accepted closure of its whole
//! compilation. Source is retained before judgement; another source cannot
//! be attached to an artifact after the route has decided it.

#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::FrozenTypedTrees;
use checked_program::CheckedProgram;
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use prepared_source::ConstantRead;
use std::sync::Arc;
use terminal_check_tables::program::Elaboration;

#[derive(Debug)]
#[cfg(feature = "legacy-typed-trees")]
pub struct AcceptedTerminalSource {
    source: prepared_source::PreparedTypedTrees,
    closure: Arc<CheckedProgram>,
    pub(super) correspondence: lowered_source_publication::SourceCorrespondence,
    requirement_reviews: Vec<lowered_source_publication::RequirementReview>,
    generic_callables: Vec<GenericCallableForm>,
    publication: terminal_codec::TerminalPublication,
    pub(crate) package_review_numeric: crate::source::package_review::NumericReviewInventory,
}

/// The checked module and entry facts used to review one generic alternative.
#[derive(Debug)]
#[cfg(feature = "legacy-typed-trees")]
pub struct GenericCallableForm {
    declaration: symbols::SymbolHandle,
    program: Arc<Elaboration>,
    pub entry_owner: Option<symbols::SymbolHandle>,
    pub entry_reach: Result<Option<GenericServiceReach>, &'static str>,
    pub entry_value_parameters: Option<usize>,
}

#[cfg(feature = "legacy-typed-trees")]
impl GenericCallableForm {
    pub fn declaration(&self) -> symbols::SymbolHandle {
        self.declaration
    }

    pub fn elaboration(&self) -> &Elaboration {
        &self.program
    }

    pub fn module(&self) -> &terminal_psi::TerminalModule {
        &self.program.module
    }
}

/// The fixed services and selected record members in an accepted generic body.
#[derive(Debug)]
#[cfg(feature = "legacy-typed-trees")]
pub struct GenericServiceReach {
    pub concrete: Vec<semantic_vocabulary::ServiceId>,
    pub parameters: Vec<u32>,
    pub members: Vec<GenericReachMember>,
}

#[derive(Debug)]
#[cfg(feature = "legacy-typed-trees")]
pub struct GenericReachMember {
    pub parameter: u32,
    pub declaring_trait: symbols::SymbolHandle,
    pub requirement: symbols::SymbolHandle,
    pub trait_application: String,
    pub arguments: Vec<String>,
}

#[cfg(feature = "legacy-typed-trees")]
impl GenericServiceReach {
    fn from_entry(
        program: &Elaboration,
        typed: &FrozenTypedTrees,
        declaration: symbols::SymbolHandle,
        entry: semantic_vocabulary::MachineId,
    ) -> Result<Option<Self>, &'static str> {
        let Some(row) = program
            .static_reach_summaries
            .iter()
            .find(|row| row.machine == entry)
        else {
            return Ok(None);
        };
        if row.term.parameters.is_empty() {
            return Ok(Some(Self {
                parameters: Vec::new(),
                concrete: row.term.concrete.clone(),
                members: Vec::new(),
            }));
        }
        let mut entry_origins: Vec<_> = program
            .static_reach_parameters
            .iter()
            .filter(|parameter| parameter.owner == entry)
            .collect();
        if entry_origins.len() > 1
            && !entry_origins.is_sorted_by_key(|parameter| parameter.requirement)
        {
            entry_origins.sort_unstable_by_key(|parameter| parameter.requirement);
        }
        let mut direct = Vec::new();
        let mut members = Vec::new();
        let mut schema_instances = None;
        let parameters = typed.declaration_type_parameters(declaration);
        for &requirement in &row.term.parameters {
            let start = entry_origins.partition_point(|origin| origin.requirement < requirement);
            let origin = entry_origins
                .get(start)
                .filter(|origin| origin.requirement == requirement)
                .filter(|_| {
                    entry_origins
                        .get(start + 1)
                        .is_none_or(|next| next.requirement != requirement)
                })
                .ok_or("the selected requirement's unique static parameter")?;
            let binder = parameters
                .get(origin.parameter as usize)
                .ok_or("the selected requirement's declared parameter")?;
            // A direct call uses the binder itself as its requirement machine's
            // source owner. Its telescope already publishes the whole contract.
            if program.machines.get(requirement) == Some(&binder.symbol)
                && let crate::source_state::data::TypeParameterKind::Machine { contract } =
                    &binder.kind
            {
                let signature = typed
                    .machine_parameter_contract_view(contract)
                    .ok_or("the direct callback's declared contract")?
                    .signature();
                if !signature.type_parameters.is_empty()
                    || !signature.lifetime_parameters.is_empty()
                    || program
                        .value_arguments
                        .get(requirement)
                        .is_none_or(|arguments| !arguments.is_empty())
                {
                    return Err("the direct callback's applied arguments");
                }
                direct.push(origin.parameter);
                continue;
            }
            let indexed_instances = schema_instances.get_or_insert_with(|| {
                let mut indexed: Vec<_> = program
                    .static_schemas
                    .iter()
                    .flat_map(|schema| &schema.bindings)
                    .flat_map(|binding| {
                        binding.members.iter().flat_map(move |member| {
                            member.instances.iter().map(move |instance| {
                                (
                                    (
                                        binding.parameter.arena_index(),
                                        binding.parameter.generation(),
                                        instance.machine,
                                    ),
                                    (member, instance),
                                )
                            })
                        })
                    })
                    .collect();
                if indexed.len() > 1 && !indexed.is_sorted_by_key(|(key, _)| *key) {
                    indexed.sort_unstable_by_key(|(key, _)| *key);
                }
                indexed
            });
            let lookup_key = (
                binder.symbol.arena_index(),
                binder.symbol.generation(),
                requirement,
            );
            let instance_start = indexed_instances.partition_point(|(key, _)| *key < lookup_key);
            let (member, instance) = indexed_instances
                .get(instance_start)
                .filter(|(key, _)| *key == lookup_key)
                .filter(|_| {
                    indexed_instances
                        .get(instance_start + 1)
                        .is_none_or(|(key, _)| *key != lookup_key)
                })
                .map(|(_, entry)| *entry)
                .ok_or("the static reach parameter's exact member instance")?;
            if !instance.arguments.is_empty() {
                return Err("the selected requirement's symbolic value arguments");
            }
            let mut arguments = Vec::new();
            if let Some(applied) = typed.closed_requirement_application(instance.signature) {
                if applied.template != member.requirement
                    || applied.declaring_trait != member.declaring_trait
                    || typed
                        .type_identity_text(applied.portable_trait_application_identity)
                        .as_ref()
                        != Some(&member.application)
                {
                    return Err("the selected requirement's applied trait identity");
                }
                for argument in applied.portable_local_arguments.iter() {
                    arguments.push(
                        typed
                            .type_identity_text(*argument)
                            .ok_or("a selected requirement argument's portable identity")?,
                    );
                }
            } else if instance.signature != member.signature {
                return Err("the selected requirement's applied signature");
            }
            members.push(GenericReachMember {
                parameter: origin.parameter,
                declaring_trait: member.declaring_trait,
                requirement: member.requirement,
                trait_application: member.application.clone(),
                arguments,
            });
        }
        canonicalize_direct_parameters(&mut direct);
        Ok(Some(Self {
            parameters: direct,
            concrete: row.term.concrete.clone(),
            members,
        }))
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn canonicalize_direct_parameters(direct: &mut Vec<u32>) {
    if direct.len() > 1 {
        if !direct.is_sorted() {
            direct.sort_unstable();
        }
        direct.dedup();
    }
}

fn canonicalize_unsafe_service_identities<Atom: Copy>(identities: &mut Vec<(String, Atom)>) {
    if identities.len() > 1 {
        if !identities.is_sorted_by(|left, right| left.0 <= right.0) {
            identities.sort_by(|left, right| left.0.cmp(&right.0));
        }
        identities.dedup_by(|later, earlier| {
            if later.0 == earlier.0 {
                earlier.1 = later.1;
                true
            } else {
                false
            }
        });
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl GenericCallableForm {
    fn from_checked(
        declaration: symbols::SymbolHandle,
        program: Arc<Elaboration>,
        typed: &FrozenTypedTrees,
    ) -> Self {
        let entry = match program.module.entry {
            Some(terminal_psi::TargetMachineCallable::Machine(entry)) => Some(entry),
            _ => None,
        };
        let entry_owner = entry.and_then(|entry| program.machines.get(entry).copied());
        let entry_value_parameters =
            entry.and_then(|entry| program.value_parameters.get(entry).copied());
        let entry_reach = entry.map_or(Ok(None), |entry| {
            GenericServiceReach::from_entry(&program, typed, declaration, entry)
        });
        Self {
            declaration,
            program,
            entry_owner,
            entry_reach,
            entry_value_parameters,
        }
    }
}

/// The checked module and the owned declarations, source locations and Build
/// operations needed to publish it. Dropping the source producer is safe here.
pub struct PreparedTerminalPublication {
    kind: terminal_codec::TerminalPublication,
    module: checked_program::CheckedPublicationModule,
    #[cfg(feature = "legacy-typed-trees")]
    selections: Option<crate::source::selection_publication::PreparedSelections>,
    #[cfg(not(feature = "legacy-typed-trees"))]
    selections: Option<semantic_vocabulary::source_selections::SelectionQuestions>,
    provenance: psi_publication_records::TerminalMachineProvenance,
    calling_locations: Vec<(
        terminal_psi::TerminalIdentityIndex,
        psi_publication_records::CallingRelationshipLocation,
    )>,
    #[cfg(feature = "legacy-typed-trees")]
    companions: crate::build::companions::BuildCompanions,
    #[cfg(feature = "legacy-typed-trees")]
    source_records: Vec<crate::source_state::SourceRecordCorrespondence>,
}

fn build_machine_provenance(
    elaboration: &Elaboration,
    entry: Option<semantic_vocabulary::MachineId>,
) -> Result<psi_publication_records::TerminalMachineProvenance, Vec<Diagnostic>> {
    let mut provenance = psi_publication_records::TerminalMachineProvenance::default();
    for (machine, _) in elaboration.machines.iter() {
        let name = elaboration.names.get(machine).ok_or_else(|| {
            vec![
                Diagnostic::error(
                    "no product route yet: accepted machine lost its source name correspondence",
                )
                .with_refusal_kind(diagnostics::PublicationRefusalKind::AcceptedPublicationFailed),
            ]
        })?;
        // The saved name carries no source span: a span's `SourceId` is
        // the capture number this invocation gave the file, which means
        // nothing to a reader of the saved artifact and would make the
        // published bytes depend on the order the loader met the files.
        provenance.name(machine, name.machine.clone(), None);
    }
    // A declaration module has no entry: every machine keeps its name,
    // and there is no call chain from a root to record.
    Ok(match entry {
        Some(entry) => provenance.for_root(&elaboration.module, entry, None),
        None => provenance,
    })
}

/// Publish a checked program directly from Stage 06 without retaining
/// `FrozenTypedTrees`, `PreparedTypedTrees`, or any frontend AST tables.
pub fn publish_checked_program(
    closure: &CheckedProgram,
    kind: terminal_codec::TerminalPublication,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<crate::ProducedTerminalProgram, Vec<Diagnostic>> {
    PreparedTerminalPublication::from_checked_program(closure, kind)?.publish(timings)
}

impl PreparedTerminalPublication {
    /// Prepare publication solely from a Stage 06 `CheckedProgram` with zero
    /// frontend AST dependencies.
    pub fn from_checked_program(
        closure: &CheckedProgram,
        kind: terminal_codec::TerminalPublication,
    ) -> Result<Self, Vec<Diagnostic>> {
        let module = closure.prepare_publication().map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "no product route yet: accepted Terminal publication failed: {error:?}"
                ))
                .with_refusal_kind(diagnostics::PublicationRefusalKind::AcceptedPublicationFailed),
            ]
        })?;
        let elaboration = closure.elaboration();
        let entry = match elaboration.module.entry {
            Some(semantic_vocabulary::TargetMachineCallable::Machine(machine)) => Some(machine),
            _ => None,
        };
        let provenance = build_machine_provenance(elaboration, entry)?;
        Ok(Self {
            kind,
            module,
            selections: None,
            provenance,
            calling_locations: Vec::new(),
            #[cfg(feature = "legacy-typed-trees")]
            companions: Default::default(),
            #[cfg(feature = "legacy-typed-trees")]
            source_records: Vec::new(),
        })
    }

    pub fn uses_build_filesystem(&self) -> bool {
        #[cfg(feature = "legacy-typed-trees")]
        {
            !self.companions.filesystem.is_empty()
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            false
        }
    }

    /// Attach authenticated source selection questions to this prepared
    /// publication so `into_portable_publication` issues `ProductSchemaCustody`
    /// for side-table entry contracts and calling policies without `TypedTrees`.
    pub fn with_selection_questions(
        mut self,
        questions: semantic_vocabulary::source_selections::SelectionQuestions,
    ) -> Self {
        #[cfg(feature = "legacy-typed-trees")]
        {
            self.selections = Some(crate::source::selection_publication::PreparedSelections {
                questions,
                invocation_consent: Vec::new(),
                captured_entry: None,
            });
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            self.selections = Some(questions);
        }
        self
    }

    pub fn publish(
        self,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<crate::ProducedTerminalProgram, Vec<Diagnostic>> {
        let lowered_instructions = timings
            .is_enabled()
            .then(|| self.module.lowered_instruction_count());
        let (program, evidence, semantic_facts) = timings.record_result_counted(
            artifacts::compile_timings::source::PUBLISH,
            || {
                let published = match self.kind {
                    terminal_codec::TerminalPublication::Portable => {
                        self.module.publish().map(|publication| {
                            (
                                terminal_codec::TerminalProgramProduct::Portable(
                                    publication.artifact,
                                ),
                                publication.seals,
                                publication.semantic_facts,
                            )
                        })
                    }
                    terminal_codec::TerminalPublication::Invocation
                    | terminal_codec::TerminalPublication::LayoutPolicyInvocation => {
                        self.module.publish_invocation().map(|publication| {
                            (
                                terminal_codec::TerminalProgramProduct::Invocation(
                                    publication.artifact,
                                ),
                                publication.seals,
                                publication.semantic_facts,
                            )
                        })
                    }
                };
                published.map_err(|error| {
                    vec![
                        Diagnostic::error(format!(
                            "no product route yet: accepted Terminal publication failed: {error:?}"
                        ))
                        .with_refusal_kind(
                            diagnostics::PublicationRefusalKind::AcceptedPublicationFailed,
                        ),
                    ]
                })
            },
            |result| {
                let input = lowered_instructions.unwrap_or(0);
                match result {
                    Ok((program, _, _)) => artifacts::compile_timings::BoundaryCounts::new(
                        input,
                        "lowered_instructions",
                        program.semantic_byte_count() as u64,
                        "psi_bytes",
                    ),
                    Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                        input,
                        "lowered_instructions",
                    ),
                }
            },
        )?;
        #[cfg(feature = "legacy-typed-trees")]
        let source_selections = self.selections.map(|selections| {
            Arc::new(crate::TerminalSourceSelections::new(
                program.view(),
                selections.questions,
                selections.invocation_consent,
                selections.captured_entry,
            ))
        });
        #[cfg(not(feature = "legacy-typed-trees"))]
        let source_selections = self.selections.map(|questions| {
            Arc::new(crate::TerminalSourceSelections::new(
                program.view(),
                questions,
                Vec::new(),
                None,
            ))
        });
        let provenance = self.provenance;
        #[cfg(feature = "legacy-typed-trees")]
        let (build_bindings, build_requests, build_filesystem) = {
            let companions = self.companions;
            crate::build::bindings::validate_companions(program.view(), &companions).map_err(
                |reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::PublicationRefusalKind::BuildCompanionRefused,
                    )]
                },
            )?;
            (
                crate::TerminalBuildBindings::new(
                    program.view(),
                    companions.bindings,
                    companions.declarations,
                    companions.queries,
                    companions.native_formations,
                ),
                crate::TerminalBuildRequests::new(program.view(), companions.requests),
                crate::TerminalBuildFilesystem::new(program.view(), companions.filesystem),
            )
        };
        #[cfg(not(feature = "legacy-typed-trees"))]
        let (build_bindings, build_requests, build_filesystem) = (
            crate::TerminalBuildBindings::new(
                program.view(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            ),
            crate::TerminalBuildRequests::new(program.view(), Vec::new()),
            crate::TerminalBuildFilesystem::new(program.view(), Vec::new()),
        );
        Ok(crate::ProducedTerminalProgram {
            program,
            evidence: Some(Arc::new(evidence)),
            semantic_facts,
            build_bindings,
            build_requests,
            build_filesystem,
            provenance,
            calling_locations: self.calling_locations,
            exported_data: Vec::new(),
            #[cfg(feature = "legacy-typed-trees")]
            source_records: self.source_records,
            source_selections,
        })
    }
}

/// One boundary requirement an accepted module declares.
///
/// `boundary` is the callable the module declares for it, `requirement` the
/// source declaration of that callable and `slot` the boundary trait that
/// owns the requirement: the two declarations a provider selection can name.
/// `name` is the authored `Trait::requirement` spelling, for messages only.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredBoundaryRequirement {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub requirement: symbols::SymbolHandle,
    pub slot: symbols::SymbolHandle,
    pub(crate) application: Option<DeclaredRequirementApplication>,
    pub name: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredRequirementApplication {
    pub template: symbols::SymbolHandle,
    pub receiving_trait: String,
    pub callable: String,
}

/// Source-free summary of one boundary requirement's owning slot, display name,
/// and optional closed trait application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRequirementSourceSummary {
    pub slot: symbols::SymbolHandle,
    pub application: Option<DeclaredRequirementApplication>,
    pub name: String,
}

/// Source context for resolving declared boundary requirements without walking
/// `FrozenTypedTrees` directly.
pub trait BoundaryRequirementSourceContext {
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str>;
}

impl<T: BoundaryRequirementSourceContext + ?Sized> BoundaryRequirementSourceContext
    for std::sync::Arc<T>
{
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        (**self).describe_boundary_requirement(symbol, boundary_owner)
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl BoundaryRequirementSourceContext for crate::source_state::TypedTrees {
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        if let Some(operator) = self
            .operator_definition_by_symbol(symbol)
            .filter(|operator| operator.is_boundary)
        {
            return Ok(BoundaryRequirementSourceSummary {
                slot: operator.symbol,
                application: None,
                name: self.symbols.display_path(operator.symbol, "::"),
            });
        }
        if let Some(machine) = self.machine_by_symbol(symbol).filter(|machine| {
            !machine.body_is_present
                && machine.supply_mode
                    == source_declarations::MachineSupplyMode::TopLevelRequirement
        }) {
            return Ok(BoundaryRequirementSourceSummary {
                slot: machine.symbol,
                application: None,
                name: self.symbols.display_path(machine.symbol, "::"),
            });
        }
        let (declaring_owner, requirement) = self
            .trait_machine_signature(symbol)
            .filter(|(_, requirement)| requirement.symbol == symbol)
            .ok_or("lost the boundary trait that owns a requirement")?;
        let slot_owner = boundary_owner
            .and_then(|owner| self.trait_definition_by_symbol(owner))
            .filter(|owner| owner.is_boundary)
            .or_else(|| declaring_owner.is_boundary.then_some(declaring_owner))
            .ok_or("lost the boundary trait that owns a requirement")?;
        let application = self
            .closed_requirement_application(symbol)
            .map(|closed| {
                let receiving_trait = self
                    .type_identity_text(closed.portable_trait_application_identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or("lost the complete application of a boundary trait")?;
                let callable =
                    self.trait_requirement_callable_identity_text(declaring_owner, requirement);
                if callable.is_empty() {
                    return Err("lost the complete application of a boundary requirement");
                }
                Ok(DeclaredRequirementApplication {
                    template: closed.template,
                    receiving_trait,
                    callable,
                })
            })
            .transpose()?;
        Ok(BoundaryRequirementSourceSummary {
            slot: slot_owner.symbol,
            application,
            name: format!(
                "{}::{}",
                slot_owner.name.as_str(),
                requirement.name.as_str()
            ),
        })
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl BoundaryRequirementSourceContext for FrozenTypedTrees {
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        let typed: &crate::source_state::TypedTrees = self;
        typed.describe_boundary_requirement(symbol, boundary_owner)
    }
}

/// Fail-closed [`BoundaryRequirementSourceContext`] for source-free
/// publications that carry no boundary-requirement metadata.
#[derive(Debug, Default, Clone, Copy)]
pub struct SourceFreeBoundaryRequirementContext;

impl BoundaryRequirementSourceContext for SourceFreeBoundaryRequirementContext {
    fn describe_boundary_requirement(
        &self,
        _symbol: symbols::SymbolHandle,
        _boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        Err("boundary requirement metadata is unavailable in source-free context")
    }
}

/// Pre-populated [`BoundaryRequirementSourceContext`] backed by flat summaries
/// rather than `FrozenTypedTrees`.
#[derive(Debug, Default, Clone)]
pub struct StaticBoundaryRequirementContext {
    pub requirements: Vec<(symbols::SymbolHandle, BoundaryRequirementSourceSummary)>,
}

impl BoundaryRequirementSourceContext for StaticBoundaryRequirementContext {
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        _boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        self.requirements
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
            .map(|(_, summary)| summary.clone())
            .ok_or("lost the boundary trait that owns a requirement")
    }
}

/// Flat, AST-free declaration row for [`SideTableBoundaryRequirementContext`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableBoundaryRequirementEntry {
    pub symbol: symbols::SymbolHandle,
    pub is_top_level_requirement: bool,
    pub display_path: String,
    pub declaring_owner: symbols::SymbolHandle,
    pub declaring_owner_is_boundary: bool,
    pub declaring_owner_name: String,
    pub requirement_name: String,
    pub application: Option<DeclaredRequirementApplication>,
}

/// Side-table [`BoundaryRequirementSourceContext`] enforcing boundary-trait
/// ownership and `boundary_owner` override rules without `FrozenTypedTrees`.
#[derive(Debug, Default, Clone)]
pub struct SideTableBoundaryRequirementContext {
    pub requirements: Vec<SideTableBoundaryRequirementEntry>,
    /// Flat `(trait_symbol, trait_name)` rows for boundary traits eligible as `boundary_owner`.
    pub boundary_traits: Vec<(symbols::SymbolHandle, String)>,
}

impl BoundaryRequirementSourceContext for SideTableBoundaryRequirementContext {
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        let entry = self
            .requirements
            .iter()
            .find(|candidate| candidate.symbol == symbol)
            .ok_or("lost the boundary trait that owns a requirement")?;
        if entry.is_top_level_requirement {
            return Ok(BoundaryRequirementSourceSummary {
                slot: entry.symbol,
                application: None,
                name: entry.display_path.clone(),
            });
        }
        let (slot_symbol, slot_name) = boundary_owner
            .and_then(|owner| {
                self.boundary_traits
                    .iter()
                    .find(|(candidate, _)| *candidate == owner)
                    .map(|(candidate, name)| (*candidate, name.as_str()))
            })
            .or_else(|| {
                entry
                    .declaring_owner_is_boundary
                    .then_some((entry.declaring_owner, entry.declaring_owner_name.as_str()))
            })
            .ok_or("lost the boundary trait that owns a requirement")?;
        if let Some(application) = &entry.application {
            if application.receiving_trait.is_empty() {
                return Err("lost the complete application of a boundary trait");
            }
            if application.callable.is_empty() {
                return Err("lost the complete application of a boundary requirement");
            }
        }
        Ok(BoundaryRequirementSourceSummary {
            slot: slot_symbol,
            application: entry.application.clone(),
            name: format!("{slot_name}::{}", entry.requirement_name),
        })
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl AcceptedTerminalSource {
    /// Receive the whole-program judgment of lowering's exact frozen input.
    /// Replacing the terminal program while keeping the original source makes
    /// the resulting judgment ineligible for publication.
    ///
    /// ```compile_fail,E0308
    /// use checked_program_to_psi::AcceptedTerminalSource;
    /// use lowered_program_to_checked_program::judge_publication;
    /// use terminal_check_tables::compilation::{CompilationForPublication, TerminalCompilation};
    /// use lowered_source_publication::LoweredSourcePublication;
    ///
    /// struct Replacement<Source>(TerminalCompilation, Source);
    /// impl<Source> CompilationForPublication for Replacement<Source> {
    ///     type Source = Source;
    ///     fn into_program_and_source(self) -> (TerminalCompilation, Source) { (self.0, self.1) }
    /// }
    /// fn splice(input: LoweredSourcePublication, other: TerminalCompilation) {
    ///     let (_, source) = input.into_program_and_source();
    ///     let (replaced, _) = judge_publication(Replacement(other, source), Default::default(), Default::default()).unwrap();
    ///     let _ = AcceptedTerminalSource::from_judgment(replaced);
    /// }
    /// ```
    ///
    /// Publication cannot issue a judgment either. Only stage 06 links the
    /// crate that supplies the capability `CheckedPublication::from_judgment`
    /// asks for, and only stage 05 the one a lowered source publication needs:
    ///
    /// ```compile_fail,E0433
    /// let _ = checked_program_issuer::CHECKER;
    /// ```
    ///
    /// ```compile_fail,E0433
    /// let _ = lowered_source_publication_issuer::LOWERING;
    /// ```
    pub fn from_judgment(
        judgment: checked_program::CheckedPublication<
            lowered_source_publication::LoweredSourcePublication,
        >,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::accept_judgment(judgment).map(|(accepted, _)| accepted)
    }

    pub(crate) fn accept_judgment(
        judgment: checked_program::CheckedPublication<
            lowered_source_publication::LoweredSourcePublication,
        >,
    ) -> Result<(Self, Option<crate::SourceCompilationRoster>), Vec<Diagnostic>> {
        let (mut source, closure, further_forms) = judgment.into_source_and_program();
        if source.correspondence.forms.len() != 1 + further_forms.len()
            || source.correspondence.forms.iter().any(Option::is_none)
        {
            return Err(vec![Diagnostic::error(
                "not supported yet: the checker could not judge this program (accepted forms lost their exact source correspondence); this is a defect of the checker, and the program is refused rather than accepted without a verdict",
            )
            .with_refusal_kind(diagnostics::PublicationRefusalKind::AcceptedPublicationFailed)]);
        }
        // Both selection checking and publication join these occurrences to the emitted
        // machine. Preserve authored order among folded calls in the same machine.
        let primary = source.correspondence.forms[0]
            .as_mut()
            .expect("checked above");
        if primary.constructions.len() > 1
            && !primary
                .constructions
                .is_sorted_by_key(|&(machine, operation, ..)| (machine, operation))
        {
            primary
                .constructions
                .sort_unstable_by_key(|&(machine, operation, ..)| (machine, operation));
        }
        if primary.folded_calls.len() > 1
            && !primary.folded_calls.is_sorted_by_key(|call| call.machine)
        {
            primary.folded_calls.sort_by_key(|call| call.machine);
        }
        let generic_callables = source.correspondence.forms[1..]
            .iter()
            .zip(further_forms)
            .filter_map(|(form, program)| {
                Some(GenericCallableForm::from_checked(
                    form.as_ref()?.generic_callable?,
                    program,
                    source.owner.trees(),
                ))
            })
            .collect();
        let mut requirement_reviews: Vec<_> = source
            .correspondence
            .forms
            .iter_mut()
            .flatten()
            .flat_map(|form| std::mem::take(&mut form.review_requirements))
            .collect();
        if requirement_reviews.len() > 1
            && !requirement_reviews.is_sorted_by_key(|row| {
                (row.declaration.arena_index(), row.declaration.generation())
            })
        {
            requirement_reviews
                .sort_by_key(|row| (row.declaration.arena_index(), row.declaration.generation()));
        }
        Ok((
            Self {
                source: source.owner,
                closure,
                correspondence: source.correspondence,
                requirement_reviews,
                generic_callables,
                publication: source.publication,
                package_review_numeric: Default::default(),
            },
            source.roster,
        ))
    }

    /// Preserve every emitted site of this exact typed call and source member.
    /// The canonical caller is part of the coordinate because specializations
    /// can reuse an authored expression while emitting distinct invocations.
    pub fn source_call_sites(
        &self,
        declaration: symbols::SymbolHandle,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> impl Iterator<
        Item = (
            semantic_vocabulary::MachineId,
            semantic_vocabulary::InvocationSite,
        ),
    > + '_ {
        self.correspondence().calls.iter().filter_map(move |call| {
            (call.source == crate::source_state::SourceNode::Expression(expression)
                && call.owner == declaration
                && self.closure.elaboration().machines.get(call.source_member)
                    == Some(&declaration))
            .then_some((call.machine, call.site))
        })
    }

    pub fn emitted_source_calls(&self) -> &[crate::source_state::SourceCallCorrespondence] {
        &self.correspondence().calls
    }

    /// Join the loader's actual package edge to the lowered call. The same
    /// declaration may be named through several distinct requester-local aliases.
    pub(crate) fn dependency_calls(
        &self,
    ) -> semantic_vocabulary::dependency_reach::DependencyCallOrigins {
        dependency_calls_from_summaries(&self.correspondence().dependency_calls)
    }

    pub(crate) fn correspondence_set(&self) -> &lowered_source_publication::SourceCorrespondence {
        &self.correspondence
    }

    pub(crate) fn selection_view(
        &self,
    ) -> crate::source::selection_publication::SelectionSourceView<'_> {
        crate::source::selection_publication::SelectionSourceView::new(
            self.source(),
            self.closure.elaboration(),
            &self.correspondence,
        )
    }

    /// Capture the selections and source coordinates while their typed owner is
    /// available. Publishing the resulting module no longer reads that owner.
    pub fn prepare_publication(
        &self,
        invocation_sources: Option<&dyn crate::source_inputs::InvocationSourceConsent>,
    ) -> Result<PreparedTerminalPublication, Vec<Diagnostic>> {
        self.prepare_publication_timed(invocation_sources, &mut Default::default())
    }

    pub fn prepare_publication_timed(
        &self,
        invocation_sources: Option<&dyn crate::source_inputs::InvocationSourceConsent>,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<PreparedTerminalPublication, Vec<Diagnostic>> {
        self.prepare_for(
            checked_program::PublicationPurpose::Program,
            invocation_sources,
            timings,
        )
    }

    pub(crate) fn prepare_for(
        &self,
        purpose: checked_program::PublicationPurpose,
        invocation_sources: Option<&dyn crate::source_inputs::InvocationSourceConsent>,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<PreparedTerminalPublication, Vec<Diagnostic>> {
        use artifacts::compile_timings::StageMeta;
        let elaboration = self.closure.elaboration();
        let capture =
            |module: &terminal_psi::TerminalModule,
             timings: &mut artifacts::compile_timings::CompileTimings| {
                timings
                    .record_result(
                        StageMeta::new(
                            "publication / capture Build inputs",
                            "CheckedProgram",
                            "BuildCompanions",
                        ),
                        || crate::build::companions::produce(self, module),
                    )
                    .map_err(|diagnostic| vec![diagnostic])
            };
        // Only a local Build needs the source-issued request sites before
        // closing the module. Publication checks the same records against
        // the final emitted calls before transferring them to the host.
        let build = if purpose == checked_program::PublicationPurpose::Program
            && self.publication == terminal_codec::TerminalPublication::Invocation
            && self.source().build_invocation_entry.is_some()
            && !elaboration
                .module
                .execution
                .suspension_call_sites
                .is_empty()
        {
            Some(capture(&elaboration.module, timings)?)
        } else {
            None
        };
        let module = timings
            .record_result(
                StageMeta::new(
                    "publication / encode checked module",
                    "CheckedProgram",
                    "ClosedModule",
                ),
                || {
                    let Some(inputs) = &build else {
                        return self.closure.prepare_for(purpose);
                    };
                    use crate::TerminalBuildRequestOperation::PrepareDependency;
                    let waits: Vec<_> = inputs
                        .requests
                        .iter()
                        .filter(|call| call.action == PrepareDependency)
                        .map(|call| call.site)
                        .collect();
                    self.closure.prepare_build_invocation(&waits)
                },
            )
            .map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "no product route yet: accepted Terminal publication failed: {error:?}"
                    ))
                    .with_refusal_kind(
                        diagnostics::PublicationRefusalKind::AcceptedPublicationFailed,
                    ),
                ]
            })?;
        let selections = timings
            .record_result(
                StageMeta::new(
                    "publication / capture selections",
                    "CheckedProgram",
                    "SelectionQuestions",
                ),
                || {
                    crate::source::selection_publication::prepare(
                        self,
                        module.module(),
                        invocation_sources,
                    )
                },
            )
            .map_err(|diagnostic| vec![diagnostic])?;
        let provenance = build_machine_provenance(elaboration, self.entry())?;
        let companions = match build {
            Some(inputs) => inputs,
            None => capture(module.module(), timings)?,
        };
        let mut calling_locations =
            Vec::with_capacity(elaboration.calling_relationship_spans.len());
        for &(declaration, span) in &elaboration.calling_relationship_spans {
            if span == source_text::SourceSpan::default() {
                continue;
            }
            if let Some(file) = self.source().symbols.source_file(span) {
                let position = source_text::SourcePosition::of(&file.source, span.span.start);
                let path = file
                    .logical_filename()
                    .unwrap_or_else(|_| file.path.to_string_lossy().into_owned());
                calling_locations.push((
                    declaration,
                    psi_publication_records::CallingRelationshipLocation {
                        path,
                        line: position.line as u32,
                        column: position.column as u32,
                    },
                ));
            }
        }
        Ok(PreparedTerminalPublication {
            kind: self.publication,
            module,
            selections: Some(selections),
            provenance,
            calling_locations,
            companions,
            source_records: self.correspondence().records.clone(),
        })
    }

    pub fn produce(
        &self,
        custody: crate::TerminalProductionCustody<'_>,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<crate::ProducedTerminalProgram, Vec<Diagnostic>> {
        self.prepare_publication_timed(custody.invocation_sources, timings)?
            .publish(timings)
    }

    /// Constant inputs of this judged preparation, including the expressions that
    /// became type arguments or array extents before lowering.
    pub fn constants_read(&self) -> Vec<ConstantRead> {
        ConstantRead::from_preparation(self.prepared())
    }

    /// The boundary requirements this accepted module declares, in the
    /// order the module declares them.
    ///
    /// The module declares a boundary callable when one of its machines
    /// calls one, and for every requirement a chosen provider supplies. Its
    /// machines are the closure of every root of the compilation: the
    /// entries, the subject's declarations and the providers chosen for
    /// every target. So a declared requirement is not yet a demand on any
    /// one target: which of them a target must supply is decided by
    /// following its entries through the providers that target chose
    /// (`supplied_requirements`, and `target_supply`).
    /// Each row is rejoined to the source declaration the elaboration
    /// lowered it from.
    pub fn boundary_requirements_declared(
        &self,
    ) -> Result<Vec<DeclaredBoundaryRequirement>, Diagnostic> {
        boundary_requirements_declared_for(self.source(), self.closure.elaboration())
    }

    /// Follow the entry and its demanded scalar evaluations through actual
    /// invocations and exact selected code values. Retained headers are not
    /// roots, and a retained body alone contributes no invoked machine or
    /// boundary demand.
    pub fn boundary_call_reach(
        &self,
        entry: semantic_vocabulary::MachineId,
        implementations: &[terminal_semantics::callable_values::CallableBoundaryImplementation],
        target: Option<&str>,
    ) -> Result<terminal_semantics::callable_values::ReachedBoundaryCalls, Diagnostic> {
        psi_provider_selections::logical_reach::boundary_call_reach(
            self.module(),
            entry,
            implementations,
            target,
        )
    }

    /// The supply a Build names as the backing of a provider readiness
    /// request: `declaration_path` is a public implementation of `package`,
    /// and the supply is that implementation for the boundary trait it
    /// implements. provider_selection.md, "Build provider readiness": the
    /// backing is an exact named implementation of the awaited requirement
    /// in the registered dependency. Nothing is judged here; a source judged
    /// with this supply in its roster holds the provider's machines
    /// (`produce_build_provider`).
    pub fn build_backing_supply(
        source: &FrozenTypedTrees,
        package: semantic_vocabulary::PackageKeyIdentity,
        declaration_path: &str,
    ) -> Result<crate::source_state::trait_definition::Supply, Vec<Diagnostic>> {
        let selected = build_backing(source, package, declaration_path)?;
        Ok(crate::source_state::trait_definition::Supply {
            slot: selected.trait_symbol,
            provider: selected.symbol,
        })
    }

    /// Resolve the backing in the authoring file's ordinary Build scope before entry.
    pub fn resolve_build_backing(
        &self,
        operand: &crate::declaration_selection::ProductDeclarationOperand,
    ) -> Result<crate::BuildProviderDeclaration, Vec<Diagnostic>> {
        let refuse = |why: &str| {
            vec![
                Diagnostic::error(why)
                    .with_source_span(operand.source_span)
                    .with_refusal_kind(
                        diagnostics::PublicationRefusalKind::BuildProviderPublicationFailed,
                    ),
            ]
        };
        let source = self.source();
        let symbol = source
            .build_provider_backing(operand)
            .map_err(refuse)?
            .symbol;
        let package = source
            .symbols
            .symbol_package_identity(symbol)
            .ok_or_else(|| {
                refuse("Build backing must name an implementation in its supplied package")
            })?;
        let toolchain = source
            .symbols
            .toolchain_source_identities()
            .map_err(|_| refuse("Build backing has no exact toolchain source identity"))?;
        let identity = source
            .exact_owner_nominal_identity(symbol, toolchain)
            .and_then(|id| source.type_identity_text(id))
            .ok_or_else(|| refuse("Build backing has no exact declaration owner"))?;
        Ok(crate::BuildProviderDeclaration {
            package,
            path: source.symbols.display_path(symbol, "::"),
            identity,
        })
    }

    /// Publishes this accepted source as the provider `declaration_path`
    /// of `package` for a Build host to install. The source must have been
    /// judged with the backing's supply (`build_backing_supply`), so the
    /// module holds a machine for each requirement the implementation
    /// supplies and states it as a provider candidate. The identities are
    /// the ones the awaiting Build's own module states for the same
    /// declarations: the implementation and its trait by exact owner, and
    /// the trait's application.
    pub fn produce_build_provider(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
        declaration_path: &str,
    ) -> Result<crate::ProducedBuildProvider, Vec<Diagnostic>> {
        let refuse = |reason: &str| {
            vec![Diagnostic::error(reason).with_refusal_kind(
                diagnostics::PublicationRefusalKind::BuildProviderPublicationFailed,
            )]
        };
        let source = self.source();
        let selected = build_backing(source, package, declaration_path)?;
        let scope = crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
            source, selected,
        )
        .ok_or_else(|| refuse("Build backing has no complete checked requirement application"))?;
        let sources = source
            .symbols
            .toolchain_source_identities()
            .map_err(|_| refuse("Build backing has a toolchain source with no exact identity"))?;
        let nominal = |symbol| {
            source
                .exact_owner_nominal_identity(symbol, sources)
                .and_then(|identity| source.type_identity_text(identity))
                .filter(|text| !text.is_empty())
                .ok_or_else(|| refuse("Build provider declaration lost its exact portable owner"))
        };
        let declaration = nominal(selected.symbol)?;
        let requirement = nominal(scope.declaration.symbol)?;
        let application = scope
            .portable_application_identity(source)
            .and_then(|identity| source.type_identity_text(identity))
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                refuse("Build backing requirement application is not closed and portable")
            })?;
        let supplied = self
            .supplied_requirements()
            .iter()
            .any(|row| row.provider == selected.symbol);
        if !supplied && !selected.rows.is_empty() {
            return Err(refuse(
                "Build backing was not judged as a supply of its dependency's source",
            ));
        }
        let code = if supplied {
            let publication = self.closure.publish().map_err(|error| {
                vec![
                    Diagnostic::error(format!("Build provider publication: {error:?}"))
                        .with_refusal_kind(
                            diagnostics::PublicationRefusalKind::BuildProviderPublicationFailed,
                        ),
                ]
            })?;
            Some(Arc::new(publication.artifact))
        } else {
            None
        };
        Ok(crate::ProducedBuildProvider::new(
            code,
            declaration_path.to_owned(),
            package,
            declaration,
            requirement,
            application,
        ))
    }

    /// The machine of this module each chosen provider gives each
    /// requirement of the slot it supplies.
    pub fn supplied_requirements(&self) -> &[terminal_check_tables::program::SuppliedRequirement] {
        &self.closure.elaboration().supplied
    }

    /// The provider schema of the boundary trait `slot`: every requirement a
    /// provider of the slot must supply, with the identities a provider
    /// plan binds its rows by. provider_selection.md: "The assembled record
    /// must satisfy the slot's complete schema". It is projected from the
    /// slot's declaration in the judged source, not from the requirements
    /// this module happens to declare, so a plan missing one is refused
    /// rather than shrunk to fit. `None` when `slot` is not a boundary trait
    /// of the product.
    pub fn slot_schema(
        &self,
        slot: symbols::SymbolHandle,
    ) -> Option<Arc<service_surface::ServiceSurface>> {
        let declaration = self.source().trait_definition_by_symbol(slot)?;
        crate::source_state::service_declarations::projection::from_typed(
            crate::source_state::provider_declarations::ProviderPlanningContext::new(
                self.source(),
                source_provenance::DependencyScope::Product,
            ),
            declaration,
        )
        .ok()
        .map(|projected| projected.declaration)
    }

    /// The machine of this module that elaborates the source machine
    /// `declaration`, when the module holds it.
    pub fn machine_of(
        &self,
        declaration: symbols::SymbolHandle,
    ) -> Option<semantic_vocabulary::MachineId> {
        self.closure
            .elaboration()
            .machines
            .iter()
            .find_map(|(machine, symbol)| (*symbol == declaration).then_some(machine))
    }

    /// The module the route judged and accepted, as publication emits it.
    pub fn module(&self) -> &terminal_psi::TerminalModule {
        &self.closure.elaboration().module
    }

    /// Resolve only service declarations issued by the installed core into this
    /// module's service indices. Source spellings alone cannot acquire an opt-in.
    pub fn unsafe_services(
        &self,
    ) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
        let typed = self.source();
        let module = self.module();
        let mut identities = Vec::new();
        for (id, row) in typed.service_reaches.all_definitions() {
            if let Some(language_core::core_vocabulary::CoreVocabulary::UnsafeAtom(atom)) =
                typed.core_vocabulary(row.symbol)
            {
                if let Some(identity) = typed.service_reach_application_identity(id) {
                    identities.push((identity, atom));
                } else if let Some(service) =
                    module
                        .retained_core_unsafe_service(atom)
                        .map_err(|reason| {
                            vec![Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::PublicationRefusalKind::AcceptedPublicationFailed,
                            )]
                        })?
                {
                    let identity = module.identities.text(service.identity).ok_or_else(|| {
                        vec![
                            Diagnostic::error("missing retained Core service identity")
                                .with_refusal_kind(
                                    diagnostics::PublicationRefusalKind::AcceptedPublicationFailed,
                                ),
                        ]
                    })?;
                    identities.push((identity.to_owned(), atom));
                }
            }
        }
        if identities.is_empty() {
            return Ok(Default::default());
        }
        unsafe_services_from_identities(module, &identities)
    }

    pub fn source(&self) -> &Arc<FrozenTypedTrees> {
        self.source.trees()
    }

    pub fn prepared(&self) -> &prepared_source::PreparedTypedTrees {
        &self.source
    }

    pub fn closure(&self) -> &CheckedProgram {
        &self.closure
    }

    /// Exact source owners of checked mathematical functions and laws.
    pub fn mathematical_bodies(&self) -> &[symbols::SymbolHandle] {
        &self.correspondence().mathematical_bodies
    }

    /// Every accepted generic check form retained on this compilation.
    pub fn all_generic_callable_forms(&self) -> &[GenericCallableForm] {
        &self.generic_callables
    }

    /// Each accepted check form rooted at this public generic declaration, including
    /// the alternatives of a complete static partition.
    pub fn generic_callable_forms(
        &self,
        declaration: symbols::SymbolHandle,
    ) -> impl Iterator<Item = &GenericCallableForm> {
        self.generic_callables
            .iter()
            .filter(move |form| form.declaration == declaration)
    }

    /// Facts from the requirement's own accepted declaration form. Equal
    /// duplicate readings agree; an applied or ambiguous account refuses.
    pub fn requirement_review(
        &self,
        declaration: symbols::SymbolHandle,
    ) -> Result<&lowered_source_publication::RequirementReviewMetadata, String> {
        if self.source().trait_machine_signature(declaration).is_none() {
            return Err("requirement review names a foreign declaration".to_owned());
        }
        let key = (declaration.arena_index(), declaration.generation());
        let start = self.requirement_reviews.partition_point(|row| {
            (row.declaration.arena_index(), row.declaration.generation()) < key
        });
        let end = start
            + self.requirement_reviews[start..].partition_point(|row| {
                (row.declaration.arena_index(), row.declaration.generation()) == key
            });
        let rows = &self.requirement_reviews[start..end];
        let first = rows
            .first()
            .ok_or_else(|| "public requirement has no accepted declaration metadata".to_owned())?;
        if rows[1..].iter().any(|row| row.metadata != first.metadata) {
            return Err("public requirement has competing applied declaration metadata".to_owned());
        }
        first.metadata.as_ref().map_err(Clone::clone)
    }

    /// The predicate signature for this boundary of the accepted executable
    /// form. A method's own const and lifetime arguments bind at the call.
    pub fn boundary_predicate_signature(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        declaration: symbols::SymbolHandle,
    ) -> Result<&terminal_check_tables::contracts::StaticSignature, &'static str> {
        let original = *self
            .closure()
            .elaboration()
            .boundaries
            .get(boundary)
            .ok_or("the checked boundary source")?;
        let template = self
            .source()
            .closed_requirement_application(original)
            .map_or(original, |application| application.template);
        if template != declaration {
            return Err("the original boundary declaration");
        }
        self.correspondence()
            .boundary_signatures
            .get(boundary)
            .ok_or("the checked declaration predicate signature")
    }

    /// Source record associations for the accepted executable form.
    pub fn source_records(&self) -> &[crate::source_state::SourceRecordCorrespondence] {
        &self.correspondence().records
    }

    pub(crate) fn correspondence(&self) -> &lowered_source_publication::SourceFormCorrespondence {
        self.correspondence.forms[0]
            .as_ref()
            .expect("judge retained every accepted source form")
    }

    pub const fn publication(&self) -> terminal_codec::TerminalPublication {
        self.publication
    }

    pub fn entry(&self) -> Option<semantic_vocabulary::MachineId> {
        match self.closure.elaboration().module.entry {
            Some(terminal_psi::TargetMachineCallable::Machine(machine)) => Some(machine),
            _ => None,
        }
    }

    pub fn is_invocation(&self) -> bool {
        self.publication != terminal_codec::TerminalPublication::Portable
    }
}

/// The one public implementation of `package` that a Build backing path
/// names: a closed implementation of a boundary trait.
#[cfg(feature = "legacy-typed-trees")]
fn build_backing<'source>(
    source: &'source FrozenTypedTrees,
    package: semantic_vocabulary::PackageKeyIdentity,
    declaration_path: &str,
) -> Result<&'source crate::source_state::trait_definition::Conformance, Vec<Diagnostic>> {
    let refuse =
        |reason: &str| {
            vec![Diagnostic::error(reason).with_refusal_kind(
                diagnostics::PublicationRefusalKind::BuildProviderPublicationFailed,
            )]
        };
    let mut candidates = source.conformances().iter().filter(|conformance| {
        conformance.is_public
            && source
                .symbols
                .symbol_product_package_identity(conformance.symbol)
                == Some(package)
            && source.symbols.display_path(conformance.symbol, "::") == declaration_path
    });
    let selected = candidates.next().ok_or_else(|| {
        refuse("Build backing names no public implementation in its exact dependency package")
    })?;
    if candidates.next().is_some() {
        return Err(refuse(
            "Build backing declaration is ambiguous in its dependency package",
        ));
    }
    let boundary = source
        .trait_definition_by_symbol(selected.trait_symbol)
        .is_some_and(|declaration| declaration.is_boundary);
    if !boundary || !selected.type_parameters.is_empty() || !selected.lifetime_parameters.is_empty()
    {
        return Err(refuse(
            "Build backing must name a closed implementation of a boundary requirement",
        ));
    }
    Ok(selected)
}

#[cfg(feature = "legacy-typed-trees")]
pub fn boundary_requirements_declared_for(
    source: &FrozenTypedTrees,
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Result<Vec<DeclaredBoundaryRequirement>, Diagnostic> {
    boundary_requirements_declared_with_context(source, elaboration)
}

/// Resolve declared boundary requirements from an [`Elaboration`] via
/// [`BoundaryRequirementSourceContext`] without walking `FrozenTypedTrees`.
pub fn boundary_requirements_declared_with_context(
    source: &dyn BoundaryRequirementSourceContext,
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Result<Vec<DeclaredBoundaryRequirement>, Diagnostic> {
    let lost = |detail: &str| {
        Diagnostic::error(format!(
            "cannot determine executable boundary supply: {detail}"
        ))
        .with_refusal_kind(diagnostics::PublicationRefusalKind::BoundarySupplyDeterminationFailed)
    };
    if elaboration.module.interfaces.boundary_machines.len() != elaboration.boundaries.len() {
        return Err(lost(
            "differ from the requirements the module was lowered from",
        ));
    }
    let generated_accessors =
        crate::provider_supply::generated_accessor_boundaries(&elaboration.module);
    let mut declared = Vec::with_capacity(elaboration.boundaries.len());
    for (boundary, symbol) in elaboration.boundaries.iter() {
        let declaration = elaboration
            .module
            .boundary_machine(boundary)
            .ok_or_else(|| lost("omit a requirement the module was lowered from"))?;
        if crate::provider_supply::is_direct_compiler_primitive(declaration)
            || generated_accessors.contains(boundary)
        {
            terminal_semantics::closed_conformances::validate_boundary_callable(
                &elaboration.module,
                declaration,
            )
            .map_err(|reason| {
                let identity = declaration
                    .declaration
                    .as_ref()
                    .and_then(|checked| {
                        elaboration
                            .module
                            .identities
                            .text(checked.source.semantic_declaration)
                    })
                    .unwrap_or("missing declaration identity");
                lost(&format!("{reason}: {identity}"))
            })?;
            continue;
        }
        let boundary_owner = elaboration.boundary_owners.get(boundary).copied();
        let summary = source
            .describe_boundary_requirement(*symbol, boundary_owner)
            .map_err(lost)?;
        declared.push(DeclaredBoundaryRequirement {
            boundary,
            requirement: *symbol,
            slot: summary.slot,
            application: summary.application,
            name: summary.name,
        });
    }
    Ok(declared)
}

/// Build [`DependencyCallOrigins`](semantic_vocabulary::dependency_reach::DependencyCallOrigins)
/// directly from Stage 05's pre-extracted [`SourceDependencyCallSummary`](lowered_source_publication::SourceDependencyCallSummary)
/// rows without reading `FrozenTypedTrees` expression or statement tables.
pub fn dependency_calls_from_summaries(
    summaries: &[lowered_source_publication::SourceDependencyCallSummary],
) -> semantic_vocabulary::dependency_reach::DependencyCallOrigins {
    use semantic_vocabulary::CallableInvocationSite;
    let entries = summaries
        .iter()
        .filter_map(|summary| {
            let origin = summary.origin.clone()?;
            Some((
                (
                    summary.machine,
                    CallableInvocationSite::Invocation(summary.site),
                ),
                origin,
            ))
        })
        .collect();
    semantic_vocabulary::dependency_reach::DependencyCallOrigins::from_entries(entries)
}

/// Flat source-free summary of one conformance candidate for Build provider
/// backing resolution without reading `FrozenTypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildBackingSummary {
    pub symbol: symbols::SymbolHandle,
    pub trait_symbol: symbols::SymbolHandle,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub display_path: String,
    pub is_public: bool,
    pub trait_is_boundary: bool,
    pub has_type_parameters: bool,
    pub has_lifetime_parameters: bool,
}

/// Source-free provider backing supply pair (`slot` boundary trait + `provider`
/// conformance symbol) decoupled from `typed_trees::source_state::trait_definition::Supply`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceFreeBuildBackingSupply {
    pub slot: symbols::SymbolHandle,
    pub provider: symbols::SymbolHandle,
}

/// Resolve the unique public closed boundary-trait implementation in `package`
/// matching `declaration_path` from flat [`BuildBackingSummary`] rows without
/// walking `FrozenTypedTrees`.
pub fn build_backing_supply_from_summaries(
    summaries: &[BuildBackingSummary],
    package: semantic_vocabulary::PackageKeyIdentity,
    declaration_path: &str,
) -> Result<SourceFreeBuildBackingSupply, Vec<Diagnostic>> {
    let refuse =
        |reason: &str| {
            vec![Diagnostic::error(reason).with_refusal_kind(
                diagnostics::PublicationRefusalKind::BuildProviderPublicationFailed,
            )]
        };
    let mut candidates = summaries.iter().filter(|summary| {
        summary.is_public
            && summary.package == Some(package)
            && summary.display_path == declaration_path
    });
    let selected = candidates.next().ok_or_else(|| {
        refuse("Build backing names no public implementation in its exact dependency package")
    })?;
    if candidates.next().is_some() {
        return Err(refuse(
            "Build backing declaration is ambiguous in its dependency package",
        ));
    }
    if !selected.trait_is_boundary
        || selected.has_type_parameters
        || selected.has_lifetime_parameters
    {
        return Err(refuse(
            "Build backing must name a closed implementation of a boundary requirement",
        ));
    }
    Ok(SourceFreeBuildBackingSupply {
        slot: selected.trait_symbol,
        provider: selected.symbol,
    })
}

/// Resolve core unsafe service atoms onto `module`'s published service indices
/// directly from pre-extracted `(identity, atom)` pairs without `FrozenTypedTrees`.
pub fn unsafe_services_from_identities(
    module: &terminal_psi::TerminalModule,
    identities: &[(String, language_core::core_vocabulary::UnsafeAtom)],
) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
    if identities.is_empty() {
        return Ok(Default::default());
    }
    let mut canonical = identities.to_vec();
    canonicalize_unsafe_service_identities(&mut canonical);
    semantic_vocabulary::dependency_reach::UnsafeServices::from_rows(
        module.interfaces.services.iter().map(|row| {
            let atom = module.identities.text(row.identity).and_then(|identity| {
                canonical
                    .binary_search_by(|(existing, _)| existing.as_str().cmp(identity))
                    .ok()
                    .map(|index| canonical[index].1)
            });
            (row.id, atom)
        }),
    )
    .map_err(|_| {
        vec![
            Diagnostic::error("published service identities are not dense")
                .with_refusal_kind(diagnostics::PublicationRefusalKind::AcceptedPublicationFailed),
        ]
    })
}

// A side-table producer can discard the source before publication. Authenticate
// installed Core markers in the checked module even when it supplied no mappings.
fn summary_unsafe_services(
    module: &terminal_psi::TerminalModule,
    identities: &[(String, language_core::core_vocabulary::UnsafeAtom)],
) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
    use diagnostics::PublicationRefusalKind;
    use language_core::core_vocabulary::UnsafeAtom;

    let refused = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(PublicationRefusalKind::AcceptedPublicationFailed),
        ]
    };
    let mut services = std::borrow::Cow::Borrowed(identities);
    if !module.interfaces.services.is_empty() {
        for atom in UnsafeAtom::ALL {
            let Some(service) = module.retained_core_unsafe_service(atom).map_err(refused)? else {
                continue;
            };
            let identity = module
                .identities
                .text(service.identity)
                .ok_or_else(|| refused("missing retained Core service identity".into()))?;
            if identities
                .iter()
                .any(|(name, mapped)| name == identity && *mapped != atom)
            {
                return Err(refused("conflicting retained Core service identity".into()));
            }
            services.to_mut().push((identity.to_owned(), atom));
        }
    }
    unsafe_services_from_identities(module, &services)
}

/// Source-free accepted program summary over Stage 06's [`CheckedProgram`] and
/// flat metadata tables, retaining zero `FrozenTypedTrees` or `PreparedTypedTrees`.
#[derive(Debug)]
pub struct AcceptedTerminalSummary {
    closure: Arc<CheckedProgram>,
    publication: terminal_codec::TerminalPublication,
    source_map: Option<Arc<crate::source_inputs::SourceMap>>,
    symbol_spans: Vec<(symbols::SymbolHandle, source_text::SourceSpan)>,
    dependency_calls: Vec<lowered_source_publication::SourceDependencyCallSummary>,
    unsafe_service_identities: Vec<(String, language_core::core_vocabulary::UnsafeAtom)>,
    build_backings: Vec<BuildBackingSummary>,
    source_selections: Option<crate::TerminalSourceSelections>,
}

impl AcceptedTerminalSummary {
    pub fn from_checked_program(
        closure: Arc<CheckedProgram>,
        publication: terminal_codec::TerminalPublication,
    ) -> Self {
        Self {
            closure,
            publication,
            source_map: None,
            symbol_spans: Vec::new(),
            dependency_calls: Vec::new(),
            unsafe_service_identities: Vec::new(),
            build_backings: Vec::new(),
            source_selections: None,
        }
    }

    pub fn with_source_map(mut self, source_map: Arc<crate::source_inputs::SourceMap>) -> Self {
        self.source_map = Some(source_map);
        self
    }

    pub fn with_symbol_spans(
        mut self,
        symbol_spans: Vec<(symbols::SymbolHandle, source_text::SourceSpan)>,
    ) -> Self {
        self.symbol_spans = symbol_spans;
        self
    }

    pub fn with_dependency_calls(
        mut self,
        dependency_calls: Vec<lowered_source_publication::SourceDependencyCallSummary>,
    ) -> Self {
        self.dependency_calls = dependency_calls;
        self
    }

    pub fn with_unsafe_service_identities(
        mut self,
        unsafe_service_identities: Vec<(String, language_core::core_vocabulary::UnsafeAtom)>,
    ) -> Self {
        self.unsafe_service_identities = unsafe_service_identities;
        self
    }

    pub fn with_build_backings(mut self, build_backings: Vec<BuildBackingSummary>) -> Self {
        self.build_backings = build_backings;
        self
    }

    pub fn with_source_selections(
        mut self,
        source_selections: crate::TerminalSourceSelections,
    ) -> Self {
        self.source_selections = Some(source_selections);
        self
    }

    pub fn closure(&self) -> &CheckedProgram {
        &self.closure
    }

    pub fn module(&self) -> &terminal_psi::TerminalModule {
        &self.closure.elaboration().module
    }

    pub const fn publication(&self) -> terminal_codec::TerminalPublication {
        self.publication
    }

    pub fn is_invocation(&self) -> bool {
        self.publication != terminal_codec::TerminalPublication::Portable
    }

    pub fn entry(&self) -> Option<semantic_vocabulary::MachineId> {
        match self.closure.elaboration().module.entry {
            Some(terminal_psi::TargetMachineCallable::Machine(machine)) => Some(machine),
            _ => None,
        }
    }

    pub fn machine_of(
        &self,
        declaration: symbols::SymbolHandle,
    ) -> Option<semantic_vocabulary::MachineId> {
        self.closure
            .elaboration()
            .machines
            .iter()
            .find_map(|(machine, symbol)| (*symbol == declaration).then_some(machine))
    }

    pub fn symbol_of_machine(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<symbols::SymbolHandle> {
        self.closure.elaboration().machines.get(machine).copied()
    }

    pub fn source_span_of_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<source_text::SourceSpan> {
        self.symbol_spans
            .iter()
            .find_map(|(candidate, span)| (*candidate == symbol).then_some(*span))
    }

    pub fn source_map(&self) -> Option<&Arc<crate::source_inputs::SourceMap>> {
        self.source_map.as_ref()
    }

    pub fn machine_sources(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<&terminal_check_tables::program::MachineSources> {
        self.closure.elaboration().sources.get(machine)
    }

    pub fn supplied_requirements(&self) -> &[terminal_check_tables::program::SuppliedRequirement] {
        &self.closure.elaboration().supplied
    }

    pub fn dependency_calls(&self) -> semantic_vocabulary::dependency_reach::DependencyCallOrigins {
        dependency_calls_from_summaries(&self.dependency_calls)
    }

    pub fn source_selections(&self) -> Option<&crate::TerminalSourceSelections> {
        self.source_selections.as_ref()
    }

    pub fn unsafe_services(
        &self,
    ) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
        summary_unsafe_services(self.module(), &self.unsafe_service_identities)
    }

    pub fn boundary_requirements_declared(
        &self,
        context: &dyn BoundaryRequirementSourceContext,
    ) -> Result<Vec<DeclaredBoundaryRequirement>, Diagnostic> {
        boundary_requirements_declared_with_context(context, self.closure.elaboration())
    }

    pub fn boundary_call_reach(
        &self,
        entry: semantic_vocabulary::MachineId,
        implementations: &[terminal_semantics::callable_values::CallableBoundaryImplementation],
        target: Option<&str>,
    ) -> Result<terminal_semantics::callable_values::ReachedBoundaryCalls, Diagnostic> {
        psi_provider_selections::logical_reach::boundary_call_reach(
            self.module(),
            entry,
            implementations,
            target,
        )
    }

    pub fn build_backing_supply(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
        declaration_path: &str,
    ) -> Result<SourceFreeBuildBackingSupply, Vec<Diagnostic>> {
        build_backing_supply_from_summaries(&self.build_backings, package, declaration_path)
    }

    pub fn publish(
        &self,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<crate::ProducedTerminalProgram, Vec<Diagnostic>> {
        publish_checked_program(&self.closure, self.publication, timings)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn publication_survives_releasing_the_typed_source_and_checker() {
        let accepted = contract_fixture(
            "specialized_branch_selection_quiet_exit",
            terminal_codec::TerminalPublication::Portable,
        );
        let expected = terminal_codec::terminal_psi_identity(accepted.module()).unwrap();
        let owner = Arc::downgrade(accepted.source());
        let prepared = accepted.prepare_publication(None).unwrap();
        drop(accepted);
        assert!(owner.upgrade().is_none());
        let published = prepared
            .publish(&mut artifacts::compile_timings::CompileTimings::default())
            .unwrap()
            .into_portable_publication()
            .unwrap();

        let reopened =
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&published.to_bytes()).unwrap();
        assert_eq!(reopened.view().identity(), expected);
        assert_eq!(
            reopened.publication_metadata(),
            published.publication_metadata()
        );
        assert_eq!(reopened.published_evidence().unwrap().module, expected);
        assert_eq!(
            reopened.published_evidence(),
            published.published_evidence()
        );
    }

    fn contract_fixture(
        name: &str,
        publication: terminal_codec::TerminalPublication,
    ) -> AcceptedTerminalSource {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../../../../tests/fixtures/contracts/pass")
            .join(name)
            .join("main.omg");
        let text = std::fs::read_to_string(path).unwrap();
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xa7; 32]).unwrap();
        let path = format!("accepted/{name}/main.omg");
        let file = crate::FixtureFile {
            path: &path,
            text: &text,
            root: "accepted",
            package: Some(package),
            origin: source_admission::SourceOrigin::User,
            scope: source_provenance::DependencyScope::Product,
        };
        let (typed, _) = crate::fixture_trees(&[file], |_| Vec::new());
        crate::judge_entry(
            crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap(),
            "main",
            &[Some(package)],
            source_provenance::DependencyScope::Product,
            publication,
        )
        .unwrap()
    }

    #[test]
    fn dependency_calls_record_file_qualified_boundary_receivers() {
        let root_pkg = semantic_vocabulary::PackageKeyIdentity::from_digest([0xb1; 32]).unwrap();
        let dep_pkg = semantic_vocabulary::PackageKeyIdentity::from_digest([0xb2; 32]).unwrap();
        let dep_file = crate::FixtureFile {
            path: "dep/port.omg",
            text: "public boundary trait Port { machine write(v: i32) reaches none; machine read() -> i32 reaches none; }\n",
            root: "dep",
            package: Some(dep_pkg),
            origin: source_admission::SourceOrigin::User,
            scope: source_provenance::DependencyScope::Product,
        };
        let main_file = crate::FixtureFile {
            path: "app/main.omg",
            text: "machine main() -> i32 { |port|::Port::write(1); let v: i32 = |port|::Port::read(); v }\n",
            root: "app",
            package: Some(root_pkg),
            origin: source_admission::SourceOrigin::User,
            scope: source_provenance::DependencyScope::Product,
        };
        let (typed, _) = crate::fixture_trees(&[dep_file, main_file], |sources| {
            vec![
                crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                    sources[1], sources[0], "port",
                )
                .from_dependency(Some(("dep", dep_pkg))),
            ]
        });
        let accepted = crate::judge_entry(
            crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap(),
            "main",
            &[Some(root_pkg)],
            source_provenance::DependencyScope::Product,
            terminal_codec::TerminalPublication::Portable,
        )
        .unwrap();
        let origins = accepted.dependency_calls();
        let expected = semantic_vocabulary::dependency_reach::DependencyCallOrigin {
            alias: "dep".to_owned(),
            package: dep_pkg,
        };
        assert_eq!(origins.len(), 2);
        assert!(
            origins
                .values()
                .all(|choices| choices.len() == 1 && choices.contains(&expected))
        );
    }

    #[test]
    fn canonicalize_direct_parameters_and_unsafe_service_identities_preserve_semantics() {
        let mut sorted = vec![1, 3, 5];
        canonicalize_direct_parameters(&mut sorted);
        assert_eq!(sorted, vec![1, 3, 5]);

        let mut unsorted = vec![4, 1, 4, 2, 1];
        canonicalize_direct_parameters(&mut unsorted);
        assert_eq!(unsorted, vec![1, 2, 4]);

        let mut identities = vec![
            ("svc::z".to_owned(), 1u8),
            ("svc::a".to_owned(), 2u8),
            ("svc::z".to_owned(), 9u8),
            ("svc::m".to_owned(), 5u8),
        ];
        canonicalize_unsafe_service_identities(&mut identities);
        assert_eq!(
            identities,
            vec![
                ("svc::a".to_owned(), 2u8),
                ("svc::m".to_owned(), 5u8),
                ("svc::z".to_owned(), 9u8),
            ]
        );
    }

    #[test]
    fn publish_checked_program_publishes_portable_artifact_without_typed_trees() {
        let lowered = crate::lower_fixture_via_side_tables(
            &[crate::FixtureFile {
                path: "source_free_pub/main.omg",
                text: "machine helper(value: u64) -> u64 { value }\nmachine main() -> u64 { helper(7u64) }\n",
                root: "source_free_pub",
                package: Some(
                    semantic_vocabulary::PackageKeyIdentity::from_digest([0x31; 32]).unwrap(),
                ),
                origin: source_admission::SourceOrigin::User,
                scope: source_provenance::DependencyScope::Product,
            }],
            |_| Vec::new(),
        );
        let (judgment, _) =
            crate::checking::judge_publication(lowered, Default::default(), Default::default())
                .expect("check fixture");

        // Publish directly from Stage 06's `CheckedProgram` without reading
        // `AcceptedTerminalSource` or `FrozenTypedTrees`.
        let produced = publish_checked_program(
            judgment.program(),
            terminal_codec::TerminalPublication::Portable,
            &mut Default::default(),
        )
        .expect("source-free Stage 07 publish");
        assert!(produced.source_selections().is_none());
        assert!(produced.source_records().is_empty());
        assert!(produced.evidence().is_some());

        let artifact = produced
            .into_portable_publication()
            .expect("seal portable artifact");
        assert!(!artifact.view().module().machines.is_empty());

        // Also verify `SourceFreeTargetSupplyContext` runs target supply on a
        // pure module without `TypedTrees`.
        let module = &judgment.program().elaboration().module;
        let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
            panic!("entry machine");
        };
        let supply = crate::PreparedTargetSupply::prepare(crate::TargetSupplyRequest {
            purpose: crate::SupplyPurpose::Product,
            source: &crate::SourceFreeTargetSupplyContext,
            module,
            declared: &[],
            boundary_symbols: None,
            roots: &[entry],
            judged: &[],
            build: &[],
            native_bindings: &[],
            defaults: &[],
            target: Some("linux_x86_64"),
            numeric_support: None,
        })
        .expect("source-free target supply");
        assert!(supply.requirements().is_empty());
    }

    #[test]
    fn publish_checked_program_round_trips_portable_and_invocation_artifacts_without_typed_trees() {
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x42; 32]).unwrap();
        let fixture = crate::FixtureFile {
            path: "source_free_round_trip/main.omg",
            text: "machine add_one(value: u64) -> u64 requires value < 100u64 ensures result == value + 1u64 { value + 1u64 }\nmachine main() -> u64 { add_one(7u64) }\n",
            root: "source_free_round_trip",
            package: Some(package),
            origin: source_admission::SourceOrigin::User,
            scope: source_provenance::DependencyScope::Product,
        };

        // 1. Portable publication round-trip + fail-closed mismatch on Invocation.
        let portable_lowered = crate::lower_fixture_via_side_tables_for(
            &[fixture],
            |_| Vec::new(),
            terminal_codec::TerminalPublication::Portable,
        );
        let (portable_judgment, _) = crate::checking::judge_publication(
            portable_lowered,
            Default::default(),
            Default::default(),
        )
        .expect("check portable fixture");
        let expected_portable_identity = terminal_codec::terminal_psi_identity(
            &portable_judgment.program().elaboration().module,
        )
        .unwrap();
        let portable_produced = publish_checked_program(
            portable_judgment.program(),
            terminal_codec::TerminalPublication::Portable,
            &mut artifacts::compile_timings::CompileTimings::default(),
        )
        .expect("source-free portable publish");
        let published = portable_produced.into_portable_publication().unwrap();
        let reopened =
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&published.to_bytes()).unwrap();
        assert_eq!(reopened.view().identity(), expected_portable_identity);
        assert_eq!(
            reopened.publication_metadata(),
            published.publication_metadata()
        );
        assert_eq!(
            reopened.published_evidence().unwrap().module,
            expected_portable_identity
        );
        assert_eq!(
            reopened.published_evidence(),
            published.published_evidence()
        );
        assert!(
            publish_checked_program(
                portable_judgment.program(),
                terminal_codec::TerminalPublication::Invocation,
                &mut artifacts::compile_timings::CompileTimings::default(),
            )
            .is_err(),
            "portable-scoped CheckedProgram must fail closed on Invocation publication"
        );

        // 2. Invocation publication + fail-closed mismatch on Portable.
        let invocation_lowered = crate::lower_fixture_via_side_tables_for(
            &[crate::FixtureFile {
                path: "source_free_round_trip/main.omg",
                text: "machine add_one(value: u64) -> u64 requires value < 100u64 ensures result == value + 1u64 { value + 1u64 }\nmachine main() -> u64 { add_one(7u64) }\n",
                root: "source_free_round_trip",
                package: Some(package),
                origin: source_admission::SourceOrigin::User,
                scope: source_provenance::DependencyScope::Product,
            }],
            |_| Vec::new(),
            terminal_codec::TerminalPublication::Invocation,
        );
        let (invocation_judgment, _) = crate::checking::judge_publication(
            invocation_lowered,
            Default::default(),
            Default::default(),
        )
        .expect("check invocation fixture");
        let invocation_produced = publish_checked_program(
            invocation_judgment.program(),
            terminal_codec::TerminalPublication::Invocation,
            &mut artifacts::compile_timings::CompileTimings::default(),
        )
        .expect("source-free invocation publish");
        assert!(invocation_produced.source_selections().is_none());
        assert!(invocation_produced.source_records().is_empty());
        assert!(!invocation_produced.view().module().machines.is_empty());
        assert!(
            publish_checked_program(
                invocation_judgment.program(),
                terminal_codec::TerminalPublication::Portable,
                &mut artifacts::compile_timings::CompileTimings::default(),
            )
            .is_err(),
            "invocation-scoped CheckedProgram must fail closed on Portable publication"
        );
    }

    #[test]
    fn dependency_calls_from_summaries_works_without_frozen_typed_trees() {
        use lowered_source_publication::SourceDependencyCallSummary;
        use semantic_vocabulary::{
            CallableInvocationSite, InvocationSite, MachineId, OperationId, PackageKeyIdentity,
            dependency_reach::DependencyCallOrigin,
        };

        let machine = MachineId::new(1).unwrap();
        let op1 = OperationId::new(1).unwrap();
        let op2 = OperationId::new(2).unwrap();
        let package = PackageKeyIdentity::from_digest([11u8; 32]).unwrap();
        let summaries = vec![
            SourceDependencyCallSummary {
                machine,
                site: InvocationSite::Operation(op1),
                path: "dep::call".into(),
                span: source_text::SourceSpan::new(
                    source_text::SourceId(1),
                    source_text::Span::new(0, 9),
                ),
                origin: Some(DependencyCallOrigin {
                    alias: "dep".into(),
                    package,
                }),
            },
            SourceDependencyCallSummary {
                machine,
                site: InvocationSite::Operation(op2),
                path: "local_call".into(),
                span: source_text::SourceSpan::new(
                    source_text::SourceId(1),
                    source_text::Span::new(10, 20),
                ),
                origin: None,
            },
        ];

        let origins = super::dependency_calls_from_summaries(&summaries);
        let found = origins
            .get(&(
                machine,
                CallableInvocationSite::Invocation(InvocationSite::Operation(op1)),
            ))
            .and_then(|list| list.iter().next())
            .expect("dependency call origin should be preserved");
        assert_eq!(found.alias, "dep");
        assert_eq!(found.package, package);
        assert!(
            origins
                .get(&(
                    machine,
                    CallableInvocationSite::Invocation(InvocationSite::Operation(op2)),
                ))
                .is_none()
        );
    }

    #[test]
    fn boundary_requirements_declared_with_context_works_without_frozen_typed_trees() {
        use super::{
            BoundaryRequirementSourceSummary, SourceFreeBoundaryRequirementContext,
            StaticBoundaryRequirementContext, boundary_requirements_declared_with_context,
        };
        use semantic_vocabulary::{BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind};
        use terminal_psi::{
            BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
            NominalDeclarationIdentity, TerminalIdentityTableBuilder, TerminalModule,
        };

        let boundary_id = BoundaryMachineId::new(1).unwrap();
        let req_symbol = symbols::SymbolHandle::from_parts(3, 1);
        let slot_symbol = symbols::SymbolHandle::from_parts(2, 1);

        let mut identities = TerminalIdentityTableBuilder::default();
        let boundary_identity = identities.intern("pkg::Service::op");
        let owner_identity = identities.intern("pkg::Service");

        let mut module = TerminalModule {
            identities: identities.build(),
            ..TerminalModule::declarations()
        };
        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: boundary_id,
                declaration: None,
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Trait,
                completion: BoundaryCompletion::NormalReturn,
                unconditional_termination: false,
                identity: boundary_identity,
                owner: NominalDeclarationIdentity::new(owner_identity),
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                result_reference_regions: Vec::new(),
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
            });

        let mut elaboration = crate::empty_test_elaboration(module);
        let pushed = elaboration.boundaries.push(req_symbol);
        assert_eq!(pushed, boundary_id);

        // Fail closed when source-free context has no boundary metadata.
        let err = boundary_requirements_declared_with_context(
            &SourceFreeBoundaryRequirementContext,
            &elaboration,
        )
        .unwrap_err();
        assert!(err.message.contains("source-free"));

        // Succeed with flat StaticBoundaryRequirementContext (zero FrozenTypedTrees).
        let static_context = StaticBoundaryRequirementContext {
            requirements: vec![(
                req_symbol,
                BoundaryRequirementSourceSummary {
                    slot: slot_symbol,
                    application: None,
                    name: "Service::op".into(),
                },
            )],
        };
        let declared = boundary_requirements_declared_with_context(&static_context, &elaboration)
            .expect("static boundary requirement context must resolve without FrozenTypedTrees");
        assert_eq!(declared.len(), 1);
        assert_eq!(declared[0].boundary, boundary_id);
        assert_eq!(declared[0].requirement, req_symbol);
        assert_eq!(declared[0].slot, slot_symbol);
        assert_eq!(declared[0].name, "Service::op");
    }

    #[test]
    fn accepted_terminal_summary_serves_machine_symbol_dependency_and_publish_without_typed_trees()
    {
        use lowered_source_publication::SourceDependencyCallSummary;
        use semantic_vocabulary::{
            CallableInvocationSite, InvocationSite, OperationId, PackageKeyIdentity,
            dependency_reach::DependencyCallOrigin,
        };

        let package = PackageKeyIdentity::from_digest([0x55; 32]).unwrap();
        let dep_package = PackageKeyIdentity::from_digest([0x66; 32]).unwrap();
        let text =
            "machine helper(value: u64) -> u64 { value }\nmachine main() -> u64 { helper(9u64) }\n";
        let lowered = crate::lower_fixture_via_side_tables(
            &[crate::FixtureFile {
                path: "summary_test/main.omg",
                text,
                root: "summary_test",
                package: Some(package),
                origin: source_admission::SourceOrigin::User,
                scope: source_provenance::DependencyScope::Product,
            }],
            |_| Vec::new(),
        );
        let (judgment, _) =
            crate::checking::judge_publication(lowered, Default::default(), Default::default())
                .expect("check summary fixture");
        let (_, closure, _) = judgment.into_source_and_program();

        let mut source_map = crate::source_inputs::SourceMap::default();
        let source_id = source_map
            .add_checked_instance(
                "summary_test/main.omg".into(),
                text,
                "summary_test".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let source_map = Arc::new(source_map);
        let span = source_text::SourceSpan::new(source_id, source_text::Span::new(0, 14));
        let symbol = symbols::SymbolHandle::from_parts(7, 1);
        let entry_machine = match closure.elaboration().module.entry {
            Some(terminal_psi::TargetMachineCallable::Machine(machine)) => machine,
            other => panic!("expected entry machine, got {other:?}"),
        };
        let op_id = OperationId::new(1).unwrap();

        let summary = AcceptedTerminalSummary::from_checked_program(
            closure,
            terminal_codec::TerminalPublication::Portable,
        )
        .with_source_map(Arc::clone(&source_map))
        .with_symbol_spans(vec![(symbol, span)])
        .with_dependency_calls(vec![SourceDependencyCallSummary {
            machine: entry_machine,
            site: InvocationSite::Operation(op_id),
            path: "dep::call".into(),
            span,
            origin: Some(DependencyCallOrigin {
                alias: "dep".into(),
                package: dep_package,
            }),
        }]);

        assert_eq!(summary.entry(), Some(entry_machine));
        assert!(!summary.is_invocation());
        assert_eq!(
            summary.publication(),
            terminal_codec::TerminalPublication::Portable
        );
        assert!(Arc::ptr_eq(summary.source_map().unwrap(), &source_map));
        assert_eq!(summary.source_span_of_symbol(symbol), Some(span));
        assert_eq!(
            summary.source_span_of_symbol(symbols::SymbolHandle::from_parts(99, 1)),
            None
        );
        if let Some(entry_symbol) = summary.symbol_of_machine(entry_machine) {
            assert_eq!(summary.machine_of(entry_symbol), Some(entry_machine));
        }
        assert!(summary.source_selections().is_none());
        assert!(summary.supplied_requirements().is_empty());
        assert!(
            summary
                .boundary_requirements_declared(&SourceFreeBoundaryRequirementContext)
                .unwrap()
                .is_empty()
        );
        assert!(summary.unsafe_services().is_ok());

        let dep_origins = summary.dependency_calls();
        let found = dep_origins
            .get(&(
                entry_machine,
                CallableInvocationSite::Invocation(InvocationSite::Operation(op_id)),
            ))
            .and_then(|list| list.iter().next())
            .expect("dependency call origin preserved on AcceptedTerminalSummary");
        assert_eq!(found.alias, "dep");
        assert_eq!(found.package, dep_package);

        let produced = summary
            .publish(&mut artifacts::compile_timings::CompileTimings::default())
            .expect("source-free publish via AcceptedTerminalSummary");
        let artifact = produced.into_portable_publication().unwrap();
        assert!(!artifact.view().module().machines.is_empty());
    }

    #[test]
    fn build_backing_supply_from_summaries_selects_unique_closed_boundary_and_refuses_invalid() {
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x71; 32]).unwrap();
        let other_package =
            semantic_vocabulary::PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
        let slot = symbols::SymbolHandle::from_parts(10, 1);
        let provider = symbols::SymbolHandle::from_parts(11, 1);
        let valid = BuildBackingSummary {
            symbol: provider,
            trait_symbol: slot,
            package: Some(package),
            display_path: "pkg::HostProvider".into(),
            is_public: true,
            trait_is_boundary: true,
            has_type_parameters: false,
            has_lifetime_parameters: false,
        };

        let resolved = build_backing_supply_from_summaries(
            std::slice::from_ref(&valid),
            package,
            "pkg::HostProvider",
        )
        .expect("unique public closed boundary conformance must resolve");
        assert_eq!(resolved, SourceFreeBuildBackingSupply { slot, provider });

        // Missing package / path refuses.
        let missing = build_backing_supply_from_summaries(
            std::slice::from_ref(&valid),
            other_package,
            "pkg::HostProvider",
        )
        .unwrap_err();
        assert_eq!(
            missing[0].refusal_kind,
            Some(diagnostics::PublicationRefusalKind::BuildProviderPublicationFailed.into())
        );

        // Ambiguous duplicate refuses.
        let ambiguous = build_backing_supply_from_summaries(
            &[valid.clone(), valid.clone()],
            package,
            "pkg::HostProvider",
        )
        .unwrap_err();
        assert!(ambiguous[0].message.contains("ambiguous"));

        // Non-boundary trait refuses.
        let non_boundary = BuildBackingSummary {
            trait_is_boundary: false,
            ..valid.clone()
        };
        let err =
            build_backing_supply_from_summaries(&[non_boundary], package, "pkg::HostProvider")
                .unwrap_err();
        assert!(err[0].message.contains("closed implementation"));

        // Generic conformance refuses.
        let generic = BuildBackingSummary {
            has_type_parameters: true,
            ..valid
        };
        let err = build_backing_supply_from_summaries(&[generic], package, "pkg::HostProvider")
            .unwrap_err();
        assert!(err[0].message.contains("closed implementation"));
    }

    #[test]
    fn unsafe_services_from_identities_resolves_retained_core_atoms_without_typed_trees() {
        use language_core::core_vocabulary::UnsafeAtom;
        use semantic_vocabulary::ServiceId;
        use terminal_psi::{ServiceDeclaration, TerminalIdentityTableBuilder, TerminalModule};

        let service_1 = ServiceId::new(1).unwrap();
        let service_2 = ServiceId::new(2).unwrap();
        let mut identities = TerminalIdentityTableBuilder::default();
        let unsafe_id = identities.intern("core::unsafe::Memory");
        let safe_id = identities.intern("pkg::Console");
        let mut module = TerminalModule {
            identities: identities.build(),
            ..TerminalModule::declarations()
        };
        module.interfaces.services.push(ServiceDeclaration {
            id: service_1,
            identity: unsafe_id,
            parents: Vec::new(),
        });
        module.interfaces.services.push(ServiceDeclaration {
            id: service_2,
            identity: safe_id,
            parents: Vec::new(),
        });

        let resolved = unsafe_services_from_identities(
            &module,
            &[
                ("core::unsafe::Memory".into(), UnsafeAtom::RawMemoryRead),
                ("core::unsafe::Memory".into(), UnsafeAtom::RawMemoryRead),
            ],
        )
        .expect("source-free unsafe service resolution");
        assert_eq!(
            resolved.get(service_1).copied().flatten(),
            Some(UnsafeAtom::RawMemoryRead)
        );
        assert_eq!(resolved.get(service_2).copied().flatten(), None);
    }

    #[test]
    fn summary_distinguishes_an_ordinary_service_from_an_unauthenticated_core_marker() {
        use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog, UnsafeAtom};
        use semantic_vocabulary::ServiceId;
        use terminal_psi::{ServiceDeclaration, TerminalIdentityTableBuilder, TerminalModule};

        let core = CoreVocabularyCatalog::declaration(CoreVocabulary::UnsafeAtom(
            UnsafeAtom::RawMemoryRead,
        ))
        .expect("Core marker");
        let mut identities = TerminalIdentityTableBuilder::default();
        let ordinary = identities.intern("pkg::RawMemoryRead");
        let marker = identities.intern(&terminal_psi::core_marker_service_application(
            core.declaration,
        ));
        let mut module = TerminalModule {
            identities: identities.build(),
            ..TerminalModule::declarations()
        };
        module.interfaces.services.push(ServiceDeclaration {
            id: ServiceId::new(1).unwrap(),
            identity: ordinary,
            parents: Vec::new(),
        });
        assert!(summary_unsafe_services(&module, &[]).unwrap().is_empty());
        module.interfaces.services[0].identity = marker;
        assert!(summary_unsafe_services(&module, &[]).is_err());
    }

    #[test]
    fn side_table_boundary_requirement_context_validates_owner_and_fails_closed() {
        use super::{
            BoundaryRequirementSourceContext, DeclaredRequirementApplication,
            SideTableBoundaryRequirementContext, SideTableBoundaryRequirementEntry,
        };

        let req_symbol = symbols::SymbolHandle::from_parts(10, 1);
        let declaring_trait = symbols::SymbolHandle::from_parts(20, 1);
        let override_boundary = symbols::SymbolHandle::from_parts(21, 1);
        let top_level_symbol = symbols::SymbolHandle::from_parts(30, 1);

        let context = SideTableBoundaryRequirementContext {
            requirements: vec![
                SideTableBoundaryRequirementEntry {
                    symbol: req_symbol,
                    is_top_level_requirement: false,
                    display_path: "pkg::BaseTrait::read".into(),
                    declaring_owner: declaring_trait,
                    declaring_owner_is_boundary: false,
                    declaring_owner_name: "BaseTrait".into(),
                    requirement_name: "read".into(),
                    application: Some(DeclaredRequirementApplication {
                        template: req_symbol,
                        receiving_trait: "pkg::IoBoundary<1>".into(),
                        callable: "pkg::BaseTrait::read#callable".into(),
                    }),
                },
                SideTableBoundaryRequirementEntry {
                    symbol: top_level_symbol,
                    is_top_level_requirement: true,
                    display_path: "pkg::top_req".into(),
                    declaring_owner: symbols::SymbolHandle::invalid(),
                    declaring_owner_is_boundary: false,
                    declaring_owner_name: String::new(),
                    requirement_name: "top_req".into(),
                    application: None,
                },
            ],
            boundary_traits: vec![(override_boundary, "IoBoundary".into())],
        };

        // Positive case 1: non-boundary declaring trait promoted via explicit boundary_owner.
        let summary = context
            .describe_boundary_requirement(req_symbol, Some(override_boundary))
            .expect("explicit boundary owner must resolve");
        assert_eq!(summary.slot, override_boundary);
        assert_eq!(summary.name, "IoBoundary::read");

        // Positive case 2: top-level requirement resolves directly.
        let top = context
            .describe_boundary_requirement(top_level_symbol, None)
            .expect("top-level requirement must resolve");
        assert_eq!(top.slot, top_level_symbol);
        assert_eq!(top.name, "pkg::top_req");

        // Negative twin 1: non-boundary declaring trait without valid boundary_owner fails closed.
        assert!(
            context
                .describe_boundary_requirement(req_symbol, None)
                .is_err()
        );

        // Negative twin 2: unknown symbol fails closed.
        assert!(
            context
                .describe_boundary_requirement(symbols::SymbolHandle::from_parts(99, 1), None)
                .is_err()
        );
    }
}
