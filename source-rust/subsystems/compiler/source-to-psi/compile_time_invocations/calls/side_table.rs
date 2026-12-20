// Plans closed compile-time calls and executes lowered entry specializations in `terminal_interpreter` over frozen side-tables.

use artifacts::compile_timings::CompileTimings;
use checked_program_to_psi::publish_checked_program;
use diagnostics::{Diagnostic, DriverRefusalKind};
use lowered_program_to_checked_program::{ProofWorkPolicy, judge_publication};
use optimization::PsiOptimizationSelections;
use prepared_source::side_table::{PreparedCallTarget, SpecId};
use prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection;
use prepared_typed_trees_to_lowered_program::{
    SideTableLoweringInput, lower_from_side_tables_entry_only,
    lower_from_side_tables_entry_only_with_providers, lower_from_side_tables_initializer,
    lower_from_side_tables_initializer_with_providers,
};
use symbol_resolved_trees_to_typed_trees::LATE_CODE_LAYOUT_REASON;
use terminal_check_tables::compilation::CompilationForPublication;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
    TerminalRuntimeSupplyRequest, TerminalScalarValue, TerminalStructuralInputs,
    TerminalStructuralValue,
};

use super::execution::pure_terminal_invocation_account;
use crate::compile_time_invocations::BuildTimeValue;
use crate::compile_time_invocations::side_table::SideTableContext;

/// One closed compile-time call planned directly from [`prepared_source::side_table::PreparedSideTable`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SideTablePlannedInvocation {
    pub caller_spec: SpecId,
    pub caller_symbol_id: u32,
    pub local_expression_index: u32,
    pub target: PreparedCallTarget,
}

/// Source-free lowered Terminal Psi wrapper for Stage 06 checking of side-table invocations.
struct SideTableInvocationCompilation {
    program: TerminalCompilation,
}

impl SideTableInvocationCompilation {
    fn from_elaboration(elaboration: Elaboration) -> Self {
        artifacts::compile_timings::counters::record_lowered_machines(
            elaboration.module.machines.len(),
        );
        let prepared = PreparedCompilation {
            root_purpose: RootPurpose::Execution,
            synchronization_providers: Vec::new(),
            closure: Ok(elaboration),
            further: Vec::new(),
            arrivals: Vec::new(),
            forms: Vec::new(),
            witnesses: Vec::new(),
            specializations: arena::IdTable::default(),
            selection_witnesses: Vec::new(),
            mathematics: Default::default(),
        };
        Self {
            program: TerminalCompilation::Prepared(prepared),
        }
    }
}

impl CompilationForPublication for SideTableInvocationCompilation {
    type Source = ();

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self.program, ())
    }
}

/// Collects all closed call sites across every prepared specialization in
/// `context.prepared` without touching `TypedTrees`.
pub fn plan_calls_from_side_tables(
    context: &SideTableContext<'_>,
) -> Vec<SideTablePlannedInvocation> {
    let mut planned = Vec::with_capacity(context.prepared.closed_calls.len());
    for entry in &context.prepared.closed_calls {
        let caller_symbol_id = context
            .prepared
            .specialization(entry.caller_spec)
            .map_or(0, |spec| spec.declaration_symbol_id);
        planned.push(SideTablePlannedInvocation {
            caller_spec: entry.caller_spec,
            caller_symbol_id,
            local_expression_index: entry.local_expression_index,
            target: entry.target,
        });
    }
    planned
}

/// Lowers one prepared compile-time entry specialization directly to canonical
/// Terminal Psi ([`Elaboration`]) via the zero-copy additive side-table Stage 05
/// lowering pass, with zero `TypedTrees` involvement.
pub fn lower_side_table_invocation(
    context: &SideTableContext<'_>,
    entry_specialization: SpecId,
) -> Result<Elaboration, Vec<Diagnostic>> {
    lower_invocation(context, Some(entry_specialization), None)
}

fn lower_invocation(
    context: &SideTableContext<'_>,
    entry_specialization: Option<SpecId>,
    initializer: Option<syntax_trees::item::ItemHandle>,
) -> Result<Elaboration, Vec<Diagnostic>> {
    if !context.prepared.is_ok() {
        return Err(context
            .prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "compile-time side-table preparation refused ({:?})",
                    refusal.kind
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed)
            })
            .collect());
    }
    let input = SideTableLoweringInput {
        syntax: context.syntax,
        dense_index: context.dense_index,
        resolved: context.resolved,
        typed: context.typed,
        prepared: context.prepared,
        entry_specialization,
    };
    match initializer {
        Some(item) => lower_from_side_tables_initializer(input, item),
        None => lower_from_side_tables_entry_only(input),
    }
    .map_err(|refusal| {
        vec![
            Diagnostic::error(format!(
                "compile-time side-table lowering refused ({:?}: {})",
                refusal.reason, refusal.detail
            ))
            .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })
}

/// A lowered, proof-checked, and published pure compile-time specialization
/// ready to be executed repeatedly with different arguments without re-running
/// Stage 05 lowering, Stage 06 checking, or Stage 07 publication.
pub struct CompiledSideTableInvocation {
    produced: checked_program_to_psi::ProducedTerminalProgram,
}

impl CompiledSideTableInvocation {
    fn from_elaboration(elaboration: Elaboration) -> Result<Self, Vec<Diagnostic>> {
        let compilation = SideTableInvocationCompilation::from_elaboration(elaboration);
        artifacts::compile_timings::counters::record_compile_time_judgment();
        let (checked, _advisories) = judge_publication(
            compilation,
            PsiOptimizationSelections::default(),
            ProofWorkPolicy::default(),
        )?;
        let mut timings = CompileTimings::default();
        let produced = publish_checked_program(
            checked.program(),
            terminal_codec::TerminalPublication::default(),
            &mut timings,
        )?;
        Ok(Self { produced })
    }

    pub fn require_crash_free(&self) -> Result<(), Vec<Diagnostic>> {
        let module = self.produced.view().module();
        let Some(entry_target) = module.entry else {
            return Ok(());
        };
        let terminal_psi::TargetMachineCallable::Machine(entry_id) = entry_target else {
            return Ok(());
        };
        let Some(entry_machine) = module.machine(entry_id) else {
            return Ok(());
        };
        let root_decl = module
            .scalars
            .scalar_applications
            .proof_scope
            .callable_declaration(entry_target);
        if let Some(root) = root_decl {
            terminal_semantics::evaluation_crashes::require_crash_free_evaluation(module, root)
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
                    ]
                })?;
        } else if let Some(bucket) = entry_machine.contract.crash_routes.first() {
            let cause_name = match bucket.cause {
                semantic_vocabulary::CrashCause::Trap => "Trap",
                semantic_vocabulary::CrashCause::Abort => "Abort",
            };
            return Err(vec![
                Diagnostic::error(format!(
                    "machine is not build-time admissible: the checked {cause_name} crash route can occur; constant evaluation requires proof that no crash route can occur before execution"
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
            ]);
        }
        Ok(())
    }

    pub fn execute(
        &self,
        scalar_arguments: &[TerminalScalarValue],
        structural_inputs: &[BuildTimeValue],
    ) -> Result<BuildTimeValue, Vec<Diagnostic>> {
        execute_produced(&self.produced, scalar_arguments, structural_inputs)
    }
}

/// Compiles a pure compile-time entry specialization through Stage 05 -> Stage 06 ->
/// Stage 07 once so callers (such as fixed-layout policy planners) can execute it
/// across many inputs without repeating lowering and proof checking.
pub fn compile_side_table_invocation(
    context: &SideTableContext<'_>,
    entry_specialization: SpecId,
) -> Result<CompiledSideTableInvocation, Vec<Diagnostic>> {
    let elaboration = lower_side_table_invocation(context, entry_specialization)?;
    CompiledSideTableInvocation::from_elaboration(elaboration)
}

/// Executes a pure compile-time entry specialization end-to-end through
/// Stage 05 (`lower_side_table_invocation`) -> Stage 06 (`judge_publication`) ->
/// Stage 07 (`publish_checked_program`) -> `terminal_interpreter` without
/// touching `TypedTrees`.
pub fn execute_side_table_invocation(
    context: &SideTableContext<'_>,
    entry_specialization: SpecId,
    scalar_arguments: &[TerminalScalarValue],
    structural_inputs: &[BuildTimeValue],
) -> Result<BuildTimeValue, Vec<Diagnostic>> {
    compile_side_table_invocation(context, entry_specialization)?
        .execute(scalar_arguments, structural_inputs)
}

pub(crate) fn execute_side_table_invocation_with_providers(
    context: &SideTableContext<'_>,
    entry_specialization: SpecId,
    provider_conformance_symbols: &[(u32, bool)],
    prepared_provider_selections: &[PreparedProviderSelection],
) -> Result<BuildTimeValue, Vec<Diagnostic>> {
    if !context.prepared.is_ok() {
        return Err(context
            .prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "compile-time side-table preparation refused ({:?})",
                    refusal.kind
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed)
            })
            .collect());
    }
    let input = SideTableLoweringInput {
        syntax: context.syntax,
        dense_index: context.dense_index,
        resolved: context.resolved,
        typed: context.typed,
        prepared: context.prepared,
        entry_specialization: Some(entry_specialization),
    };
    let elaboration = lower_from_side_tables_entry_only_with_providers(
        input,
        provider_conformance_symbols,
        prepared_provider_selections,
    )
    .map_err(|refusal| {
        vec![
            Diagnostic::error(format!(
                "compile-time side-table lowering refused ({:?}: {})",
                refusal.reason, refusal.detail
            ))
            .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })?;
    let compiled = CompiledSideTableInvocation::from_elaboration(elaboration)?;
    compiled.require_crash_free()?;
    compiled.execute(&[], &[])
}

pub(crate) fn execute_initializer(
    context: &SideTableContext<'_>,
    entry_specialization: Option<SpecId>,
    item: syntax_trees::item::ItemHandle,
) -> Result<BuildTimeValue, Vec<Diagnostic>> {
    let elaboration = lower_invocation(context, entry_specialization, Some(item))?;
    CompiledSideTableInvocation::from_elaboration(elaboration)?.execute(&[], &[])
}

pub(crate) fn execute_initializer_with_providers(
    context: &SideTableContext<'_>,
    entry_specialization: Option<SpecId>,
    item: syntax_trees::item::ItemHandle,
    provider_conformance_symbols: &[(u32, bool)],
    prepared_provider_selections: &[PreparedProviderSelection],
) -> Result<BuildTimeValue, Vec<Diagnostic>> {
    if !context.prepared.is_ok() {
        return Err(context
            .prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "compile-time side-table preparation refused ({:?})",
                    refusal.kind
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed)
            })
            .collect());
    }
    let input = SideTableLoweringInput {
        syntax: context.syntax,
        dense_index: context.dense_index,
        resolved: context.resolved,
        typed: context.typed,
        prepared: context.prepared,
        entry_specialization,
    };
    let elaboration = lower_from_side_tables_initializer_with_providers(
        input,
        item,
        provider_conformance_symbols,
        prepared_provider_selections,
    )
    .map_err(|refusal| {
        vec![
            Diagnostic::error(format!(
                "compile-time side-table lowering refused ({:?}: {})",
                refusal.reason, refusal.detail
            ))
            .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })?;
    CompiledSideTableInvocation::from_elaboration(elaboration)?.execute(&[], &[])
}

fn execute_produced(
    produced: &checked_program_to_psi::ProducedTerminalProgram,
    scalar_arguments: &[TerminalScalarValue],
    structural_inputs: &[BuildTimeValue],
) -> Result<BuildTimeValue, Vec<Diagnostic>> {
    let invocation_err = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    };

    let view = produced.view();
    let program =
        TerminalProgram::borrow(view).map_err(|error| invocation_err(error.to_string()))?;
    let layout_target_pair = view
        .module()
        .layouts
        .target_layout_applications
        .first()
        .and_then(|app| app.target_inputs.first())
        .map(|input| {
            let machines = psi_target_layouts::terminal_target_context(view, &input.target);
            let facts = layout_plans::LayoutTargetFacts {
                profile: input.target.clone(),
                pointer_size: input.pointer_size,
                pointer_alignment: input.pointer_alignment,
                case_tag_size: input.case_tag_size,
                case_tag_alignment: input.case_tag_alignment,
                little_endian: input.little_endian,
            };
            let layouts = psi_target_layouts::admit_target_layouts(view, &machines, &facts)
                .map_err(|error| {
                    invocation_err(format!("side-table invocation target layouts: {error:?}"))
                });
            layouts.map(|layouts| (machines, layouts))
        })
        .transpose()?;
    let provider_installation = if !view.module().interfaces.provider_candidates.is_empty()
        && !view.module().interfaces.boundary_machines.is_empty()
    {
        let module = view.module();
        let mut selections = Vec::with_capacity(module.interfaces.provider_candidates.len());
        for candidate in &module.interfaces.provider_candidates {
            let provider_identity = module
                .identities
                .text(candidate.provider_identity)
                .ok_or_else(|| {
                    invocation_err(
                        "side-table invocation provider candidate lost its identity".to_owned(),
                    )
                })?
                .to_owned();
            let provider_declaration = module
                .identities
                .text(candidate.provider_declaration.identity())
                .ok_or_else(|| {
                    invocation_err(
                        "side-table invocation provider candidate lost its declaration".to_owned(),
                    )
                })?
                .to_owned();
            selections.push(psi_provider_selections::ProviderInstallationSelection {
                boundary: candidate.boundary,
                provider_identity,
                provider_declaration,
                candidate: candidate.candidate,
            });
        }
        Some(
            psi_provider_selections::admit_provider_execution_installation(view, &selections)
                .map_err(|error| {
                    invocation_err(format!("side-table invocation providers: {error:?}"))
                })?,
        )
    } else {
        None
    };
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            installation: provider_installation.as_ref(),
            host_imports: &[],
            external_completions: &[],
            target_machines: layout_target_pair.as_ref().map(|(machines, _)| machines),
            target_layouts: layout_target_pair.as_ref().map(|(_, layouts)| layouts),
        })
        .map_err(|error| invocation_err(format!("side-table invocation supplies: {error:?}")))?;
    let entry = program
        .entry_installed(&supplies)
        .map_err(|error| invocation_err(format!("side-table invocation entry: {error:?}")))?;
    // Layout policy entries take an extra trailing target parameter (either
    // opaque or an empty `LayoutTarget` record) that callers omit from
    // `structural_inputs`; we accept that one extra slot and synthesize it below.
    let trailing_empty_or_opaque = entry.structural_parameters.len() == structural_inputs.len() + 1
        && entry.structural_parameters.last().is_some_and(|parameter| {
            program
                .module()
                .structural_type(parameter.structural_type)
                .is_some_and(|decl| match &decl.shape {
                    terminal_psi::StructuralTypeShape::Opaque => true,
                    terminal_psi::StructuralTypeShape::Record { fields, .. } => fields.is_empty(),
                    _ => false,
                })
        });
    if entry.scalar_parameters.len() != scalar_arguments.len()
        || (entry.structural_parameters.len() != structural_inputs.len()
            && !trailing_empty_or_opaque)
    {
        return Err(invocation_err(
            "side-table invocation argument count does not match entry signature".into(),
        ));
    }

    let mut structural_handles = Vec::with_capacity(entry.structural_parameters.len());
    let mut structural_contents = Vec::with_capacity(entry.structural_parameters.len());
    for (position, parameter) in entry.structural_parameters.iter().enumerate() {
        // Minted structural handles require non-zero identities, so we offset
        // the 0-based parameter position by 1.
        let identity = u64::try_from(position)
            .ok()
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| {
                invocation_err("side-table structural input identity exceeds u64".into())
            })?;
        structural_handles.push(TerminalStructuralValue::minted(
            identity,
            parameter.structural_type,
            Vec::new(),
        ));
        if let Some(value) = structural_inputs.get(position) {
            let content = build_time_evaluation::projection::input_contents(
                &program,
                u32::try_from(position).map_err(|_| {
                    invocation_err("side-table structural input position exceeds u32".into())
                })?,
                parameter.structural_type,
                value,
            )
            .map_err(invocation_err)?;
            structural_contents.push(content);
        } else if program
            .module()
            .structural_type(parameter.structural_type)
            .is_some_and(|decl| {
                matches!(
                    &decl.shape,
                    terminal_psi::StructuralTypeShape::Record { fields, .. } if fields.is_empty()
                )
            })
        {
            let empty_struct = BuildTimeValue::Struct {
                type_name: "LayoutTarget".into(),
                fields: Vec::new(),
            };
            let content = build_time_evaluation::projection::input_contents(
                &program,
                u32::try_from(position).map_err(|_| {
                    invocation_err("side-table structural input position exceeds u32".into())
                })?,
                parameter.structural_type,
                &empty_struct,
            )
            .map_err(invocation_err)?;
            structural_contents.push(content);
        }
    }

    let result_structural_type = entry
        .result
        .structural()
        .map(|result| result.structural_type);
    let sponsor = pure_terminal_invocation_account().map_err(invocation_err)?;
    let mut meter = build_model::work::sponsored_meter(sponsor, None)
        .map_err(|error| invocation_err(format!("side-table invocation meter: {error:?}")))?;
    let account = meter.payment().invocation().cloned();
    let request = TerminalInstantiation {
        account: account.as_ref(),
        installation: Some(&supplies),
        scalar_arguments,
        structural_inputs: TerminalStructuralInputs {
            arguments: &structural_handles,
            contents: &structural_contents,
            ..Default::default()
        },
        ..Default::default()
    };

    let mut instance = program.instantiate(request).map_err(|error| match error {
        terminal_interpreter::TerminalArtifactInterpretError::Execution(
            terminal_interpreter::TerminalInterpretError::UnsupportedCapability(
                terminal_interpreter::TerminalUnsupportedCapability::NativeCodeLayout { .. },
            ),
        ) => invocation_err(LATE_CODE_LAYOUT_REASON.to_owned()),
        other => invocation_err(format!("side-table invocation instantiation: {other:?}")),
    })?;
    let status = instance.invoke(&mut meter).map_err(|error| match error {
        terminal_interpreter::TerminalInstanceError::Execution(
            terminal_interpreter::TerminalInterpretError::UnsupportedCapability(
                terminal_interpreter::TerminalUnsupportedCapability::NativeCodeLayout { .. },
            ),
        ) => invocation_err(LATE_CODE_LAYOUT_REASON.to_owned()),
        other => invocation_err(format!("side-table invocation execution: {other:?}")),
    })?;

    match status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => {
            Ok(BuildTimeValue::Unit)
        }
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(value)) => {
            build_time_evaluation::projection::scalar_result(instance.program(), value)
                .map_err(invocation_err)
        }
        TerminalExecutionStatus::Complete(
            TerminalExecutionResult::Structural(_)
            | TerminalExecutionResult::ScalarCase(_)
            | TerminalExecutionResult::ScalarArray(_),
        ) => {
            let structural_type = result_structural_type.ok_or_else(|| {
                invocation_err("side-table invocation lost its structured result type".into())
            })?;
            let opaque_pairs: Vec<(&TerminalStructuralValue, &BuildTimeValue)> = structural_handles
                .iter()
                .zip(structural_inputs.iter())
                .collect();
            build_time_evaluation::projection::result_value(
                &instance,
                structural_type,
                &opaque_pairs,
            )
            .map_err(invocation_err)
        }
        other => Err(invocation_err(format!(
            "side-table invocation did not complete normally: {other:?}"
        ))),
    }
}

/// Lowers, proof-checks, publishes, and executes a provider constant initializer
/// (`const P: Service = ...`), returning each non-erased operation field name paired
/// with the declared `SourceSpan` of the resolved callable machine.
pub(crate) fn evaluate_provider_constant_fields(
    context: &SideTableContext<'_>,
    item: syntax_trees::item::ItemHandle,
) -> Result<Vec<(String, source_text::SourceSpan)>, Vec<Diagnostic>> {
    use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, MachineId};
    use terminal_interpreter::{
        TerminalObservationRoot, TerminalStorageContents, TerminalStorageObservationValue,
    };
    use terminal_psi::StructuralTypeShape;

    let elaboration = lower_invocation(context, None, Some(item))?;
    let machine_spans: Vec<(MachineId, source_text::SourceSpan)> = elaboration
        .module
        .machines
        .iter()
        .filter_map(|machine| {
            let span = elaboration.names.get(machine.id)?.declared?;
            Some((machine.id, span))
        })
        .collect();
    let compiled = CompiledSideTableInvocation::from_elaboration(elaboration)?;
    compiled.require_crash_free()?;

    let invocation_err = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid),
        ]
    };
    let view = compiled.produced.view();
    let program =
        TerminalProgram::borrow(view).map_err(|error| invocation_err(error.to_string()))?;
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            installation: None,
            host_imports: &[],
            external_completions: &[],
            target_machines: None,
            target_layouts: None,
        })
        .map_err(|error| {
            invocation_err(format!("provider constant runtime supplies: {error:?}"))
        })?;
    let entry = program
        .entry_installed(&supplies)
        .map_err(|error| invocation_err(format!("provider constant entry: {error:?}")))?;
    let result_structural_type = entry
        .result
        .structural()
        .map(|result| result.structural_type)
        .ok_or_else(|| {
            invocation_err(
                "provider constant initializer did not return an operation record".into(),
            )
        })?;
    let sponsor = pure_terminal_invocation_account().map_err(invocation_err)?;
    let mut meter = build_model::work::sponsored_meter(sponsor, None)
        .map_err(|error| invocation_err(format!("provider constant meter: {error:?}")))?;
    let account = meter.payment().invocation().cloned();
    let request = TerminalInstantiation {
        account: account.as_ref(),
        installation: Some(&supplies),
        scalar_arguments: &[],
        structural_inputs: TerminalStructuralInputs::default(),
        ..Default::default()
    };
    let mut instance = program
        .instantiate(request)
        .map_err(|error| invocation_err(format!("provider constant instantiation: {error:?}")))?;
    let status = instance
        .invoke(&mut meter)
        .map_err(|error| invocation_err(format!("provider constant execution: {error:?}")))?;
    if !matches!(
        status,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Structural(_))
    ) {
        return Err(invocation_err(format!(
            "provider constant did not complete with an operation record: {status:?}"
        )));
    }
    let module = program.module();
    let decl = module
        .structural_type(result_structural_type)
        .ok_or_else(|| {
            invocation_err("provider constant result lost its structural type".into())
        })?;
    let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
        return Err(invocation_err(
            "provider constant result is not a record of operations".into(),
        ));
    };
    let cursor = instance
        .observation_cursor(TerminalObservationRoot::Result)
        .map_err(|error| invocation_err(format!("provider constant result cursor: {error:?}")))?;
    let mut resolved = Vec::with_capacity(fields.len());
    for field in fields {
        if field.relevance.is_erased() {
            continue;
        }
        let field_name = module
            .identities
            .text(field.identity)
            .ok_or_else(|| invocation_err("provider constant field lost its name".into()))?
            .to_owned();
        let observed = cursor.observe(&[Path::Field(field.id)]).map_err(|error| {
            invocation_err(format!(
                "provider constant field `{field_name}` observation failed: {error:?}"
            ))
        })?;
        let TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
            value:
                TerminalScalarValue::Callable {
                    contract,
                    descriptor,
                },
            ..
        }) = observed
        else {
            return Err(invocation_err(format!(
                "provider constant field `{field_name}` did not evaluate to a callable"
            )));
        };
        let desc = module
            .execution
            .callables
            .descriptor(descriptor)
            .filter(|row| row.contract == contract)
            .ok_or_else(|| {
                invocation_err(format!(
                    "provider constant field `{field_name}` lost its callable descriptor"
                ))
            })?;
        let span = machine_spans
            .iter()
            .find_map(|&(machine_id, span)| (machine_id == desc.machine).then_some(span))
            .ok_or_else(|| {
                invocation_err(format!(
                    "provider constant field `{field_name}` lost its source declaration"
                ))
            })?;
        resolved.push((field_name, span));
    }
    Ok(resolved)
}
