// Admit the selected source-owned Build entry and its original Build value
// against the actual accepted invocation module. Host effects remain bounded
// by structurally emitted compiler-owned Build protocol companions.

use super::BuildMachineExecutionMode;
#[cfg(feature = "legacy-typed-trees")]
use super::BuildMachineFilesystemScope;
use super::build_value::BuildValueAdmission;
#[cfg(feature = "legacy-typed-trees")]
use build_consent::filesystem_authority::FilesystemMetadataLayout;
use build_model::values::BuildTimeValue;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

pub struct SelectedBuildMachine {
    receiver: source_compiler::publication::CheckedBuildReceiver,
    pub symbol: SymbolHandle,
    pub name: String,
    pub normalized_callable_identity: String,
    pub value_admission: BuildValueAdmission,
    pub filesystem_reachable: bool,
    pub execution_mode: BuildMachineExecutionMode,
    pub initial_build: BuildTimeValue,
}

impl SelectedBuildMachine {
    pub fn receiver_for<'module>(
        &self,
        module: &'module terminal_psi::TerminalModule,
    ) -> Result<&'module terminal_psi::StructuralParameterDeclaration, String> {
        self.receiver.parameter_for(module)
    }
}

/// Select the unique admitted Build entry machine from source-free
/// `(source_span, is_selected, id)` candidates without touching `TypedTrees`.
pub fn select_build_machine_from_entries<Id: Copy>(
    candidates: impl IntoIterator<Item = (source_text::SourceSpan, bool, Id)>,
    entry: crate::source_assembly::BuildSourceSelection,
) -> Result<Id, Vec<Diagnostic>> {
    let mut matches = candidates
        .into_iter()
        .filter(|(span, selected, _)| *selected && *span == entry.entry())
        .map(|(_, _, id)| id);
    match (matches.next(), matches.next()) {
        (Some(id), None) => Ok(id),
        _ => Err(vec![
            Diagnostic::error("the selected Build declaration has no unique typed machine")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
                .with_source_span(entry.entry()),
        ]),
    }
}

/// Select the unique admitted Build entry machine from a [`TypedBuildInterval`]
/// without requiring callers to inspect `TypedTrees`.
#[cfg(feature = "legacy-typed-trees")]
pub fn select_build_machine_from_interval(
    interval: &source_compiler::TypedBuildInterval,
    entry: crate::source_assembly::BuildSourceSelection,
) -> Result<SymbolHandle, Vec<Diagnostic>> {
    select_build_machine_from_entries(interval.machine_selection_entries(), entry)
}

/// Select the unique admitted Build entry machine from a zero-`TypedTrees`
/// [`source_compiler::SideTableBuildInterval`].
pub fn select_build_machine_from_side_table_interval(
    interval: &source_compiler::SideTableBuildInterval,
    entry: crate::source_assembly::BuildSourceSelection,
) -> Result<syntax_trees::declarations::ItemHandle, Vec<Diagnostic>> {
    select_build_machine_from_entries(interval.machine_selection_entries(), entry)
}

#[cfg(feature = "legacy-typed-trees")]
pub fn select_build_machine(
    typed: &source_compiler::representations::source_state::TypedTrees,
    entry: crate::source_assembly::BuildSourceSelection,
) -> Result<&source_compiler::representations::source_state::machine::Machine, Vec<Diagnostic>> {
    let mut machines = typed.machines().iter().filter(|machine| {
        typed.symbols.symbol_source_is_selected(machine.symbol)
            && typed.symbols.symbol_source_span(machine.symbol) == Some(entry.entry())
    });
    match (machines.next(), machines.next()) {
        (Some(machine), None) => Ok(machine),
        _ => Err(vec![
            Diagnostic::error("the selected Build declaration has no unique typed machine")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
                .with_source_span(entry.entry()),
        ]),
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub fn admit_build_machine_with_timings(
    invocation: source_compiler::CheckedBuildInvocation,
    machine_symbol: SymbolHandle,
    filesystem_scope: &mut BuildMachineFilesystemScope,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<
    (
        SelectedBuildMachine,
        source_compiler::PreparedBuildInvocation,
    ),
    Vec<Diagnostic>,
> {
    let prepared = invocation.accepted();
    let typed = prepared.source();
    let receiver = prepared.build_receiver(machine_symbol).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
    })?;
    let machine = typed.machine(machine_symbol).ok_or_else(|| {
        vec![
            Diagnostic::error("prepared Build program lost its selected entry")
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
        ]
    })?;
    let machine_name = machine.name.as_str().to_owned();
    let normalized_callable_identity =
        typed
            .machine_callable_identity_text(machine)
            .ok_or_else(|| {
                vec![
                Diagnostic::error(
                    "internal compiler error: selected build machine has no resolved callable ID",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
            ]
            })?;
    let value_admission = BuildValueAdmission::admit(typed)?;

    let publication = invocation.prepare_publication_with_timings(timings)?;
    let filesystem_reachable = publication.uses_build_filesystem();

    let initial_build = value_admission.initial_value();
    let execution_mode = if !filesystem_reachable {
        BuildMachineExecutionMode::Pure
    } else {
        let filesystem = filesystem_scope.establish_filesystem_access()?;
        BuildMachineExecutionMode::Granted {
            filesystem,
            filesystem_metadata_layout: FilesystemMetadataLayout::default(),
        }
    };
    let machine = SelectedBuildMachine {
        receiver,
        symbol: machine_symbol,
        name: machine_name,
        normalized_callable_identity,
        value_admission,
        filesystem_reachable,
        execution_mode,
        initial_build,
    };
    Ok((machine, publication))
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_text::{SourceId, SourceSpan, Span};

    #[test]
    fn select_build_machine_from_entries_requires_unique_selected_match() {
        let entry_span = SourceSpan::new(SourceId(0), Span::new(8, 13));
        let other_span = SourceSpan::new(SourceId(0), Span::new(20, 25));
        let selection = crate::source_assembly::BuildSourceSelection::authored(entry_span);

        // Unique selected match succeeds.
        assert_eq!(
            select_build_machine_from_entries(
                [(other_span, true, 1u32), (entry_span, true, 2u32)],
                selection,
            )
            .unwrap(),
            2u32
        );

        // Unselected match fails closed.
        assert!(select_build_machine_from_entries([(entry_span, false, 2u32)], selection).is_err());

        // Duplicate selected matches fail closed.
        assert!(
            select_build_machine_from_entries(
                [(entry_span, true, 2u32), (entry_span, true, 3u32)],
                selection,
            )
            .is_err()
        );
    }

    #[test]
    fn select_build_machine_from_side_table_interval_selects_and_refuses_without_typed_trees() {
        use source_admission::{SourceOrigin, SourceResolutionStratum};
        use source_compiler::representations::source_inputs::SourceMap;
        use source_compiler::{BuildStageSource, CompileTimings, ParsedStageSources};
        use source_provenance::DependencyScope;
        use std::sync::Arc;

        let source = "machine helper() reaches none {}\nmachine build() reaches none {}\n";
        let mut files = SourceMap::default();
        let source_id = files
            .add_checked_instance(
                "build.omg".into(),
                source,
                ".".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let parsed = ParsedStageSources::parse(Arc::new(files), vec![source_id], Vec::new())
            .expect("parse build.omg");
        let build_offset = source.find("machine build").expect("build") + "machine ".len();
        let entry_span = SourceSpan::new(
            source_id,
            Span::new(build_offset, build_offset + "build".len()),
        );
        let stage = BuildStageSource {
            parsed,
            build_sources: vec![source_id],
            pending_imports: Vec::new(),
            entry: entry_span,
        };
        let mut timings = CompileTimings::default();
        let interval = stage
            .prepare_side_table(&mut timings)
            .expect("prepare SideTableBuildInterval without TypedTrees");

        let selection = crate::source_assembly::BuildSourceSelection::authored(entry_span);
        let item_handle = select_build_machine_from_side_table_interval(&interval, selection)
            .expect("select unique build entry item handle");
        assert!(
            interval
                .machine_selection_entries()
                .iter()
                .any(|(span, selected, handle)| {
                    *selected && *span == entry_span && *handle == item_handle
                })
        );

        let missing_span = SourceSpan::new(source_id, Span::new(0, 1));
        let missing_selection =
            crate::source_assembly::BuildSourceSelection::authored(missing_span);
        assert!(
            select_build_machine_from_side_table_interval(&interval, missing_selection).is_err(),
            "non-matching entry span must fail closed"
        );
    }
}
